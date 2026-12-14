/*
 * verify_hyp_boost.cpp
 *
 * Independent C++17 third-party-library cross-verifier for full-radius uniqueness
 * of co-circular elliptic relative equilibria on H^2 for n = 4, 5, 6 across all
 * q = rho^2/(1+rho^2) in [0, 1].
 *
 * Independent verification architecture (completely distinct from prove_hyp_n456.c):
 *   1. GNU MPFR (256-bit arbitrary precision, exact MPFR_RNDD / MPFR_RNDU directed
 *      rounding, native mpfr_const_pi / mpfr_sin / mpfr_cos / mpfr_sqrt):
 *        - Independently certifies all global constants (U_iv, C_KS_IV, TAN_PI_N,
 *          SPHERE_RHS), uniform analytic mass floors for n=4 (0.175) and n=5 (0.017)
 *          over all q in [0, 1], and the explicit S^2 (q < 0) rigidity-breaking
 *          counterexample at n = 3, rho = 0.90.
 *   2. Boost.Interval (boost::numeric::interval<double>) with x86-64 hardware
 *      directed rounding (rounded_arith_opp<double>, MXCSR FE_UPWARD / opp-trick,
 *      compiled with -fno-fast-math -ffp-contract=off -frounding-math):
 *        - Zero custom bit-manipulation rounding (no rd_dn/rd_up).
 *        - Trigonometric enclosures evaluated directly in Boost.Interval arithmetic
 *          via 10-term alternating Taylor Horner polynomials + analytic remainder.
 *        - Exhaustively verifies all 4096 root subtrees (SPLIT_DEPTH = 12).
 *
 * Compile (Linux x86_64):
 *   g++ -std=c++17 -O2 -fno-fast-math -ffp-contract=off -frounding-math -pthread \
 *       -Wall -Wextra verify_hyp_boost.cpp -lmpfr -lgmp -lm -o verify_hyp_boost
 *
 * Run:
 *   ./verify_hyp_boost 4
 *   ./verify_hyp_boost 5
 *   ./verify_hyp_boost 6
 */

#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <cstring>
#include <ctime>
#include <cfenv>
#include <algorithm>
#include <atomic>
#include <thread>
#include <vector>
#include <mutex>
#include <condition_variable>
#include <unistd.h>

#include <mpfr.h>
#include <boost/numeric/interval.hpp>

#pragma STDC FP_CONTRACT OFF
#pragma STDC FENV_ACCESS ON

namespace bn = boost::numeric;
namespace bi = boost::numeric::interval_lib;

using RoundPolicy = bi::save_state_nothing<bi::rounded_arith_opp<double>>;
using CheckPolicy = bi::checking_strict<double>;
using IV = bn::interval<double, bi::policies<RoundPolicy, CheckPolicy>>;

struct RoundGuard {
    int saved_mode;
    RoundGuard() {
        saved_mode = std::fegetround();
        IV::traits_type::rounding::upward();
    }
    ~RoundGuard() {
        std::fesetround(saved_mode);
    }
};

static inline void ensure_finite(const IV &x, const char *ctx) {
    if (!std::isfinite(x.lower()) || !std::isfinite(x.upper()) || x.lower() > x.upper()) {
        std::fprintf(stderr, "FATAL: invalid/non-finite Boost.Interval in %s\n", ctx);
        std::exit(1);
    }
}

static IV mpfr_to_iv(const mpfr_t lo, const mpfr_t hi) {
    double d_lo = mpfr_get_d(lo, MPFR_RNDD);
    double d_hi = mpfr_get_d(hi, MPFR_RNDU);
    IV r(d_lo, d_hi);
    ensure_finite(r, "mpfr_to_iv");
    return r;
}

static inline double iv_abs_hi(const IV &a) {
    return std::max(-a.lower(), a.upper());
}

#define MAX_N 6
#define MAX_D 6

static int G_N = 4, G_NM1 = 3, G_NS = 2, G_DIM = 4;

static IV PI_IV, TWO_PI_IV, HALF_PI_IV, THREE_HALF_PI_IV;
static IV INV_N_IV, SPHERE_RHS_IV, TAN_PI_N_IV;
static IV ZERO_IV(0.0), HALF_IV(0.5), ONE_IV(1.0), ONE_HALF_IV(1.5), TWO_IV(2.0), THREE_IV(3.0), FOUR_IV(4.0), SIX_IV(6.0);
static IV U_iv[MAX_N][MAX_N];
static double U_fl[MAX_N][MAX_N];
static IV C_KS_IV[3][3];
static double TH_REG_FL[MAX_N];
static double X_FLOOR_N = 0.0;

/* Alternating-series remainders on |u| <= 1.59 */
static const IV REM_SIN_IV(-1.0e-15, 1.0e-15);
static const IV REM_COS_IV(-1.0e-14, 1.0e-14);

static inline IV poly_sin_iv(const IV &u) {
    IV u2 = bn::square(u);
    IV acc(0.0);
    acc = (ONE_IV - acc) * u2 / IV(342.0);
    acc = (ONE_IV - acc) * u2 / IV(272.0);
    acc = (ONE_IV - acc) * u2 / IV(210.0);
    acc = (ONE_IV - acc) * u2 / IV(156.0);
    acc = (ONE_IV - acc) * u2 / IV(110.0);
    acc = (ONE_IV - acc) * u2 / IV(72.0);
    acc = (ONE_IV - acc) * u2 / IV(42.0);
    acc = (ONE_IV - acc) * u2 / IV(20.0);
    acc = (ONE_IV - acc) * u2 / SIX_IV;
    return u * (ONE_IV - acc) + REM_SIN_IV;
}

static inline IV poly_cos_iv(const IV &u) {
    IV u2 = bn::square(u);
    IV acc(0.0);
    acc = (ONE_IV - acc) * u2 / IV(306.0);
    acc = (ONE_IV - acc) * u2 / IV(240.0);
    acc = (ONE_IV - acc) * u2 / IV(182.0);
    acc = (ONE_IV - acc) * u2 / IV(132.0);
    acc = (ONE_IV - acc) * u2 / IV(90.0);
    acc = (ONE_IV - acc) * u2 / IV(56.0);
    acc = (ONE_IV - acc) * u2 / IV(30.0);
    acc = (ONE_IV - acc) * u2 / IV(12.0);
    acc = (ONE_IV - acc) * u2 / TWO_IV;
    return (ONE_IV - acc) + REM_COS_IV;
}

static inline IV scalar_sin_iv(double x) {
    IV xv(x);
    if (x <= 1.58) return poly_sin_iv(xv);
    if (x <= 4.72) return poly_sin_iv(PI_IV - xv);
    return poly_sin_iv(xv - TWO_PI_IV);
}

static inline IV scalar_cos_iv(double x) {
    IV xv(x);
    if (x <= 1.58) return poly_cos_iv(xv);
    if (x <= 4.72) return -poly_cos_iv(PI_IV - xv);
    return poly_cos_iv(xv - TWO_PI_IV);
}

static inline IV iv_sin(const IV &I) {
    if (I.lower() < -1.58 || I.upper() > 6.50 || I.lower() > I.upper()) {
        std::fprintf(stderr, "FATAL: iv_sin domain [%.17g, %.17g]\n", I.lower(), I.upper());
        std::exit(1);
    }
    IV s1 = scalar_sin_iv(I.lower());
    IV s2 = scalar_sin_iv(I.upper());
    double lo = std::min(s1.lower(), s2.lower());
    double hi = std::max(s1.upper(), s2.upper());
    if (I.lower() <= -HALF_PI_IV.lower() && -HALF_PI_IV.upper() <= I.upper()) lo = -1.0;
    if (I.lower() <= HALF_PI_IV.upper() && HALF_PI_IV.lower() <= I.upper()) hi = 1.0;
    if (I.lower() <= THREE_HALF_PI_IV.upper() && THREE_HALF_PI_IV.lower() <= I.upper()) lo = -1.0;
    lo = std::max(lo, -1.0);
    hi = std::min(hi, 1.0);
    return IV(lo, hi);
}

static inline IV iv_cos(const IV &I) {
    if (I.lower() < -1.58 || I.upper() > 6.50 || I.lower() > I.upper()) {
        std::fprintf(stderr, "FATAL: iv_cos domain [%.17g, %.17g]\n", I.lower(), I.upper());
        std::exit(1);
    }
    IV c1 = scalar_cos_iv(I.lower());
    IV c2 = scalar_cos_iv(I.upper());
    double lo = std::min(c1.lower(), c2.lower());
    double hi = std::max(c1.upper(), c2.upper());
    if (I.lower() <= PI_IV.upper() && PI_IV.lower() <= I.upper()) lo = -1.0;
    if ((I.lower() <= 0.0 && 0.0 <= I.upper()) || (I.lower() <= TWO_PI_IV.upper() && TWO_PI_IV.lower() <= I.upper())) hi = 1.0;
    lo = std::max(lo, -1.0);
    hi = std::min(hi, 1.0);
    return IV(lo, hi);
}

/* ==========================================================================
 * Hyperbolic Kernel Enclosures in Boost.Interval (all called inside RoundGuard)
 * ========================================================================== */

static inline IV iv_Aq_pt(double s, double q) {
    IV s2 = bn::square(IV(s));
    IV one_m_s2 = ONE_IV - s2;
    if (one_m_s2.lower() < 0.0) one_m_s2 = IV(0.0, one_m_s2.upper());
    IV res = ONE_IV - IV(q) * one_m_s2;
    if (res.lower() <= 0.0) { std::fprintf(stderr, "FATAL: A_q <= 0\n"); std::exit(1); }
    return res;
}

static inline IV iv_Aq_iv(const IV &s, const IV &Q) {
    double lo = iv_Aq_pt(s.lower(), Q.upper()).lower();
    double hi = iv_Aq_pt(s.upper(), Q.lower()).upper();
    if (lo <= 0.0) { std::fprintf(stderr, "FATAL: iv_Aq_iv <= 0\n"); std::exit(1); }
    return IV(lo, hi);
}

static inline IV iv_Kq_pt(double s, double q) {
    IV A = iv_Aq_pt(s, q);
    IV den = IV(s) * A * bn::sqrt(A);
    return ONE_IV / den;
}

static inline IV iv_Kq(const IV &Phi, const IV &Q) {
    IV s = iv_sin(Phi);
    if (s.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_Kq\n"); std::exit(1); }
    return IV(iv_Kq_pt(s.upper(), Q.lower()).lower(), iv_Kq_pt(s.lower(), Q.upper()).upper());
}

static inline IV iv_Wq_pt(double s, double q) {
    if (s >= 1.0) return ZERO_IV;
    IV s_iv(s), q_iv(q);
    IV s2 = bn::square(s_iv);
    IV one_m_s2 = ONE_IV - s2;
    if (one_m_s2.lower() < 0.0) one_m_s2 = IV(0.0, one_m_s2.upper());
    IV A = iv_Aq_pt(s, q);
    IV s_sqA = s_iv * bn::sqrt(A);
    IV num = one_m_s2 * (ONE_IV + q_iv * s2);
    IV den = s_sqA * ((A + q_iv * s2) + (ONE_IV + q_iv) * s_sqA);
    IV res = num / den;
    if (res.lower() < 0.0) res = IV(0.0, res.upper());
    return res;
}

static inline IV iv_Wq(const IV &Phi, const IV &Q) {
    IV s = iv_sin(Phi);
    if (s.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_Wq\n"); std::exit(1); }
    return IV(iv_Wq_pt(s.upper(), Q.lower()).lower(), iv_Wq_pt(s.lower(), Q.upper()).upper());
}

static inline IV iv_f2q_pt(double s, double q) {
    IV s_iv(s), s2 = bn::square(s_iv), s3 = s2 * s_iv;
    IV A = iv_Aq_pt(s, q), sqA = bn::sqrt(A), A32 = A * sqA, A52 = A * A32;
    IV t1 = (TWO_IV - s2) / (TWO_IV * s3 * A32);
    if (q <= 0.0 || s >= 1.0) return t1;
    IV one_m_s2 = ONE_IV - s2;
    if (one_m_s2.lower() < 0.0) one_m_s2 = IV(0.0, one_m_s2.upper());
    return t1 + (THREE_IV * IV(q) * one_m_s2) / (TWO_IV * s_iv * A52);
}

static inline IV iv_f2q(const IV &Phi, const IV &Q) {
    IV s = iv_sin(Phi);
    if (s.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_f2q\n"); std::exit(1); }
    return IV(iv_f2q_pt(s.upper(), Q.lower()).lower(), iv_f2q_pt(s.lower(), Q.upper()).upper());
}

static inline IV iv_Tq_at_phi_pt(double phi, const IV &Q) {
    IV p(phi), s = iv_sin(p), c = iv_cos(p);
    if (s.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(phi)<=0 in iv_Tq\n"); std::exit(1); }
    IV A = iv_Aq_iv(s, Q);
    return c / (bn::square(s) * A * bn::sqrt(A));
}

static inline IV iv_Tq(const IV &Phi, const IV &Q) {
    IV vlo = iv_Tq_at_phi_pt(Phi.upper(), Q);
    IV vhi = iv_Tq_at_phi_pt(Phi.lower(), Q);
    return IV(vlo.lower(), vhi.upper());
}

static inline IV iv_dTq_dq(const IV &Phi, const IV &Q) {
    IV s = iv_sin(Phi), c = iv_cos(Phi);
    if (s.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_dTq_dq\n"); std::exit(1); }
    IV A = iv_Aq_iv(s, Q);
    IV A52 = bn::square(A) * bn::sqrt(A);
    return (ONE_HALF_IV * bn::square(c) * c) / (bn::square(s) * A52);
}

static inline IV iv_d2T_dphi2_pt_pos(double s, double q) {
    IV sv(s), qv(q), s2 = bn::square(sv), s4 = bn::square(s2);
    IV A = iv_Aq_pt(s, q), sqA = bn::sqrt(A), A32 = A * sqA, A52 = A * A32, A72 = A * A52;
    IV t1 = (SIX_IV - s2) / (s4 * A32);
    if (q <= 0.0) return t1;
    IV t2 = (IV(9.0) * qv) / (s2 * A52);
    IV om2 = ONE_IV - s2;
    if (om2.lower() < 0.0) om2 = IV(0.0, om2.upper());
    IV t3 = (IV(15.0) * bn::square(qv) * om2) / A72;
    return t1 + t2 + t3;
}

static inline IV iv_d2T_dphi2(const IV &Phi, const IV &Q) {
    IV s = iv_sin(Phi), c = iv_cos(Phi);
    if (s.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_d2T_dphi2\n"); std::exit(1); }
    double plo = iv_d2T_dphi2_pt_pos(s.upper(), Q.lower()).lower();
    double phi = iv_d2T_dphi2_pt_pos(s.lower(), Q.upper()).upper();
    return c * IV(plo, phi);
}

static inline IV iv_d2T_dphidq_pt_mag(double s, double q) {
    if (s >= 1.0) return ZERO_IV;
    IV sv(s), qv(q), s2 = bn::square(sv), s3 = s2 * sv;
    IV om2 = ONE_IV - s2;
    if (om2.lower() < 0.0) om2 = IV(0.0, om2.upper());
    IV A = iv_Aq_pt(s, q), sqA = bn::sqrt(A), A32 = A * sqA, A52 = A * A32, A72 = A * A52;
    IV t1 = (TWO_IV + s2) / (s3 * A52);
    IV t2 = (q <= 0.0) ? ZERO_IV : (IV(5.0) * qv * om2) / (sv * A72);
    return (ONE_HALF_IV * om2) * (t1 + t2);
}

static inline IV iv_d2T_dphidq(const IV &Phi, const IV &Q) {
    IV s = iv_sin(Phi);
    if (s.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_d2T_dphidq\n"); std::exit(1); }
    double mlo = iv_d2T_dphidq_pt_mag(s.upper(), Q.lower()).lower();
    double mhi = iv_d2T_dphidq_pt_mag(s.lower(), Q.upper()).upper();
    return IV(-mhi, -mlo);
}

static inline IV iv_d2T_dq2(const IV &Phi, const IV &Q) {
    IV s = iv_sin(Phi), c = iv_cos(Phi);
    if (s.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_d2T_dq2\n"); std::exit(1); }
    IV c2 = bn::square(c), c5 = bn::square(c2) * c;
    IV A = iv_Aq_iv(s, Q), sqA = bn::sqrt(A), A72 = bn::square(A) * A * sqA;
    return (IV(3.75) * c5) / (bn::square(s) * A72);
}

static inline IV iv_L_jensen_pt(double m, double q) {
    IV t = ONE_IV - IV(m);
    if (t.lower() <= 0.0) { std::fprintf(stderr, "FATAL: 1-m <= 0\n"); std::exit(1); }
    IV one_m_q = ONE_IV - IV(q);
    if (one_m_q.lower() < 0.0) one_m_q = IV(0.0, one_m_q.upper());
    IV base = (TWO_IV * one_m_q) / t + IV(q) / bn::square(t);
    return FOUR_IV / (base * bn::sqrt(base));
}

static inline IV iv_L_jensen_iv(const IV &m_iv, double q) {
    return IV(iv_L_jensen_pt(m_iv.upper(), q).lower(), iv_L_jensen_pt(m_iv.lower(), q).upper());
}

static inline IV iv_neg_dL_dm(const IV &m_iv, double q) {
    IV t = ONE_IV - m_iv;
    if (t.lower() <= 0.0) { std::fprintf(stderr, "FATAL: 1-m <= 0 in iv_neg_dL_dm\n"); std::exit(1); }
    IV t2 = bn::square(t), t3 = t2 * t;
    IV omq = ONE_IV - IV(q);
    if (omq.lower() < 0.0) omq = IV(0.0, omq.upper());
    IV g = (TWO_IV * omq) / t + IV(q) / t2;
    IV g52 = bn::square(g) * bn::sqrt(g);
    return (IV(12.0) * (omq / t2 + IV(q) / t3)) / g52;
}

static inline IV dot_dM_vec(const IV dZ[MAX_N], const IV vec[MAX_N]) {
    IV tot(0.0);
    for (int a = 0; a < G_NM1; a++) {
        IV proj = U_iv[a][0] * vec[0];
        for (int j = 1; j < G_N; j++) proj += U_iv[a][j] * vec[j];
        tot += dZ[a] * proj;
    }
    return tot;
}

/* ==========================================================================
 * Non-rigorous Float Candidate Solver (called in FE_TONEAREST outside RoundGuard)
 * ========================================================================== */
static void solve_theta_and_K_fl(const double m_fl[MAX_N], double q_fl, const double *init_th,
                                 int max_iters, double out_th[MAX_N],
                                 double out_Kz[MAX_N][MAX_N], double out_Kq[MAX_N]) {
    int n = G_N, nm1 = G_NM1;
    if (init_th != nullptr) {
        bool ok = (init_th[0] > 1e-4);
        for (int r = 0; r < nm1; r++) if (init_th[r+1] - init_th[r] <= 1e-4) ok = false;
        for (int i = 0; i < n; i++) out_th[i] = ok ? init_th[i] : TH_REG_FL[i];
    } else {
        for (int i = 0; i < n; i++) out_th[i] = TH_REG_FL[i];
    }

    for (int iter = 0; iter < max_iters; iter++) {
        double g[MAX_N] = {0};
        double A[MAX_N][MAX_N + 1] = {{0}};
        double u = 0.0;
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                double phi = 0.5 * (out_th[j] - out_th[i]);
                double s = std::sin(phi), c = std::cos(phi), s2 = s * s;
                double Aq = 1.0 - q_fl + q_fl * s2, sqA = std::sqrt(Aq);
                double mm = m_fl[i] * m_fl[j];
                double W = (1.0 - s2) * (1.0 + q_fl * s2) / (s * sqA * ((Aq + q_fl * s2) + (1.0 + q_fl) * s * sqA));
                u += mm * W;
                double d1 = mm * c / (s2 * Aq * sqA);
                double d2 = mm * ((1.0 + c * c) * Aq + 3.0 * q_fl * s2 * c * c) / (2.0 * s * s2 * Aq * Aq * sqA);
                if (i < nm1) { g[i] += d1; A[i][i] += d2; }
                if (j < nm1) { g[j] -= d1; A[j][j] += d2; }
                if (i < nm1 && j < nm1) { A[i][j] -= d2; A[j][i] -= d2; }
            }
        }
        double max_g = 0.0;
        for (int r = 0; r < nm1; r++) max_g = std::max(max_g, std::fabs(g[r]));
        if (max_g < 1e-13) break;

        for (int r = 0; r < nm1; r++) A[r][nm1] = -g[r];
        bool sing = false;
        for (int col = 0; col < nm1; col++) {
            int piv = col;
            for (int r = col + 1; r < nm1; r++) if (std::fabs(A[r][col]) > std::fabs(A[piv][col])) piv = r;
            if (std::fabs(A[piv][col]) < 1e-14) { sing = true; break; }
            if (piv != col) for (int j = col; j <= nm1; j++) std::swap(A[col][j], A[piv][j]);
            double div = A[col][col];
            for (int j = col; j <= nm1; j++) A[col][j] /= div;
            for (int r = 0; r < nm1; r++) if (r != col) {
                double f = A[r][col];
                for (int j = col; j <= nm1; j++) A[r][j] -= f * A[col][j];
            }
        }
        if (sing) break;

        double alpha = 1.0;
        while (alpha > 1e-8) {
            double th2[MAX_N];
            for (int r = 0; r < nm1; r++) th2[r] = out_th[r] + alpha * A[r][nm1];
            th2[nm1] = 2.0 * M_PI;
            bool valid = (th2[0] > 1e-6);
            for (int r = 0; r < nm1; r++) if (th2[r+1] - th2[r] <= 1e-6) valid = false;
            if (valid) {
                double u2 = 0.0;
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++) {
                        double s = std::sin(0.5 * (th2[j] - th2[i]));
                        double s2 = s * s, Aq = 1.0 - q_fl + q_fl * s2, sqA = std::sqrt(Aq);
                        double W = (1.0 - s2) * (1.0 + q_fl * s2) / (s * sqA * ((Aq + q_fl * s2) + (1.0 + q_fl) * s * sqA));
                        u2 += m_fl[i] * m_fl[j] * W;
                    }
                if (u2 <= u + 1e-11) {
                    for (int i = 0; i < n; i++) out_th[i] = th2[i];
                    break;
                }
            }
            alpha *= 0.5;
        }
    }

    if (out_Kz == nullptr || out_Kq == nullptr) return;

    double M[MAX_N][2 * MAX_N + 1] = {{0}};
    double B[MAX_N][MAX_N] = {{0}};
    double gq[MAX_N] = {0};
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            double phi = 0.5 * (out_th[j] - out_th[i]);
            double s = std::sin(phi), c = std::cos(phi), s2 = s * s;
            double Aq = 1.0 - q_fl + q_fl * s2, sqA = std::sqrt(Aq);
            double tq = c / (s2 * Aq * sqA);
            double d2 = m_fl[i] * m_fl[j] * ((1.0 + c * c) * Aq + 3.0 * q_fl * s2 * c * c) / (2.0 * s * s2 * Aq * Aq * sqA);
            double dtq_dq = 1.5 * m_fl[i] * m_fl[j] * (c * c * c) / (s2 * Aq * Aq * sqA);
            if (i < nm1) { M[i][i] += d2; B[i][i] += m_fl[j] * tq; B[i][j] += m_fl[i] * tq; gq[i] += dtq_dq; }
            if (j < nm1) { M[j][j] += d2; B[j][i] -= m_fl[j] * tq; B[j][j] -= m_fl[i] * tq; gq[j] -= dtq_dq; }
            if (i < nm1 && j < nm1) { M[i][j] -= d2; M[j][i] -= d2; }
        }
    }
    for (int r = 0; r < nm1; r++) {
        for (int a = 0; a < nm1; a++) {
            double sum = 0.0;
            for (int j = 0; j < n; j++) sum += B[r][j] * U_fl[a][j];
            M[r][nm1 + a] = -sum;
        }
        M[r][2 * nm1] = -gq[r];
    }
    int ncols = 2 * nm1 + 1;
    bool sing = false;
    for (int col = 0; col < nm1; col++) {
        int piv = col;
        for (int r = col + 1; r < nm1; r++) if (std::fabs(M[r][col]) > std::fabs(M[piv][col])) piv = r;
        if (std::fabs(M[piv][col]) < 1e-13) { sing = true; break; }
        if (piv != col) for (int j = col; j < ncols; j++) std::swap(M[col][j], M[piv][j]);
        double div = M[col][col];
        for (int j = col; j < ncols; j++) M[col][j] /= div;
        for (int r = 0; r < nm1; r++) if (r != col) {
            double f = M[r][col];
            for (int j = col; j < ncols; j++) M[r][j] -= f * M[col][j];
        }
    }
    for (int r = 0; r < nm1; r++) {
        for (int a = 0; a < nm1; a++) out_Kz[r][a] = sing ? 0.0 : M[r][nm1 + a];
        out_Kq[r] = sing ? 0.0 : M[r][2 * nm1];
    }
    for (int a = 0; a < nm1; a++) out_Kz[nm1][a] = 0.0;
    out_Kq[nm1] = 0.0;
}

static double estimate_norm_alpha_fl(const double W_lo[MAX_N][MAX_N], const double d2_vec[MAX_N]) {
    int n = G_N;
    double sum_d2 = 0.0;
    for (int i = 0; i < n; i++) sum_d2 += d2_vec[i];
    if (sum_d2 <= 1e-18) return 0.0;
    double H[MAX_N][MAX_N];
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) H[i][j] = (d2_vec[i] * d2_vec[j]) / sum_d2;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            double w = W_lo[i][j];
            H[i][i] += w; H[j][j] += w;
            H[i][j] -= w; H[j][i] -= w;
        }
    }
    double lo = 0.0, hi = 0.99;
    for (int step = 0; step < 12; step++) {
        double mid = 0.5 * (lo + hi);
        double L[MAX_N][MAX_N] = {{0}};
        bool ok = true;
        for (int i = 0; i < n && ok; i++) {
            for (int j = 0; j < i; j++) {
                double s = H[i][j];
                for (int k = 0; k < j; k++) s -= L[i][k] * L[j][k];
                L[i][j] = s / L[j][j];
            }
            double dg = H[i][i] - mid * d2_vec[i];
            for (int k = 0; k < i; k++) dg -= L[i][k] * L[i][k];
            if (dg <= 0.0) ok = false;
            else L[i][i] = std::sqrt(dg);
        }
        if (ok) lo = mid; else hi = mid;
    }
    return lo;
}

/* Called inside RoundGuard! */
static bool certify_norm_laplacian(const double W_lo[MAX_N][MAX_N], const double d2_vec[MAX_N], double alpha) {
    int n = G_N;
    if (!(alpha > 0.0 && alpha < 1.0)) return false;
    IV sum_d2(0.0);
    for (int i = 0; i < n; i++) sum_d2 += IV(d2_vec[i]);
    if (!(sum_d2.lower() > 0.0)) return false;
    IV inv_sum = ONE_IV / sum_d2;

    IV A[MAX_N][MAX_N];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) A[i][j] = inv_sum * (IV(d2_vec[i]) * IV(d2_vec[j]));
        A[i][i] -= IV(alpha) * IV(d2_vec[i]);
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            IV w(W_lo[i][j]);
            A[i][i] += w; A[j][j] += w;
            A[i][j] -= w; A[j][i] = A[i][j];
        }
    }

    IV L[MAX_N][MAX_N];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < i; j++) {
            IV sum = A[i][j];
            for (int k = 0; k < j; k++) sum -= L[i][k] * L[j][k];
            L[i][j] = sum / L[j][j];
        }
        IV diag = A[i][i];
        for (int k = 0; k < i; k++) diag -= bn::square(L[i][k]);
        if (!(diag.lower() > 0.0)) return false;
        L[i][i] = bn::sqrt(diag);
    }
    return true;
}

/* Called in FE_TONEAREST (creates its own RoundGuard scopes cleanly) */
static bool lock_angle_ball(const IV M_mid[MAX_N], const IV M_box[MAX_N],
                            const IV dZ[MAX_N], const IV &Q, double q_mid, const IV &dQ,
                            const double th_fl[MAX_N],
                            const double Kz[MAX_N][MAX_N], const double Kq[MAX_N],
                            IV out_D0[MAX_N][MAX_N], double &out_alpha_lo, bool need_unscaled_alpha,
                            double *out_axis_err) {
    int n = G_N, nm1 = G_NM1, ns = G_NS;
    if (out_axis_err) for (int a = 0; a < G_DIM; a++) out_axis_err[a] = 0.0;
    IV Phi_hat_mid[MAX_N][MAX_N], dPhi_box[MAX_N][MAX_N], Phi_hat_box[MAX_N][MAX_N];
    double W_est[MAX_N][MAX_N] = {{0}};
    double d2_vec[MAX_N] = {0};
    double gD_hi = 0.0;

    {
        RoundGuard rg;
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                IV th_j_mid = (j == nm1) ? TWO_PI_IV : IV(th_fl[j]);
                IV diff_mid = th_j_mid - IV(th_fl[i]);
                IV diff_d = (IV(Kq[j]) - IV(Kq[i])) * dQ;
                for (int a = 0; a < nm1; a++) diff_d += (IV(Kz[j][a]) - IV(Kz[i][a])) * dZ[a];
                IV diff_box = diff_mid + diff_d;
                if (diff_box.lower() <= 2e-5 || diff_box.upper() >= TWO_PI_IV.lower() - 2e-5) {
                    if (out_axis_err) {
                        for (int a = 0; a < nm1; a++) out_axis_err[a] += std::fabs(Kz[j][a] - Kz[i][a]) * dZ[a].upper();
                        out_axis_err[nm1] += std::fabs(Kq[j] - Kq[i]) * dQ.upper();
                    }
                    return false;
                }
                Phi_hat_mid[i][j] = diff_mid / TWO_IV;
                dPhi_box[i][j] = diff_d / TWO_IV;
                Phi_hat_box[i][j] = diff_box / TWO_IV;
            }
        }

        IV dM[MAX_N];
        for (int j = 0; j < n; j++) {
            IV s(0.0);
            for (int a = 0; a < nm1; a++) s += U_iv[a][j] * dZ[a];
            dM[j] = s;
        }

        IV Q0(q_mid);
        IV T_mid[MAX_N], lin_z[MAX_N][MAX_N], lin_q[MAX_N], rem3[MAX_N];
        IV Q2[MAX_N][MAX_D][MAX_D];
        for (int i = 0; i < n; i++) {
            T_mid[i] = ZERO_IV; lin_q[i] = ZERO_IV; rem3[i] = ZERO_IV;
            for (int a = 0; a < nm1; a++) lin_z[i][a] = ZERO_IV;
            for (int a = 0; a < G_DIM; a++)
                for (int b = 0; b < G_DIM; b++) Q2[i][a][b] = ZERO_IV;
        }

        IV dQ2 = bn::square(dQ);
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                IV p0 = Phi_hat_mid[i][j], dp = dPhi_box[i][j], p_iv = Phi_hat_box[i][j];
                IV T0 = iv_Tq(p0, Q0);
                IV Tphi0 = IV(-2.0) * iv_f2q(p0, Q0);
                IV Tq0 = iv_dTq_dq(p0, Q0);
                IV Tpp0 = iv_d2T_dphi2(p0, Q0);
                IV Tpq0 = iv_d2T_dphidq(p0, Q0);
                IV Tqq0 = iv_d2T_dq2(p0, Q0);

                IV f2_box = iv_f2q(p_iv, Q);
                double wf = (IV(M_box[i].lower()) * IV(M_box[j].lower()) * IV(f2_box.lower())).lower();
                if (wf < 0.0) wf = 0.0;
                W_est[i][j] = W_est[j][i] = wf;
                d2_vec[i] += wf;
                d2_vec[j] += wf;

                T_mid[i] += M_mid[j] * T0;
                T_mid[j] -= M_mid[i] * T0;

                IV dkx[MAX_D];
                for (int a = 0; a < nm1; a++) dkx[a] = HALF_IV * (IV(Kz[j][a]) - IV(Kz[i][a]));
                dkx[nm1] = HALF_IV * (IV(Kq[j]) - IV(Kq[i]));

                for (int a = 0; a < nm1; a++) {
                    IV c_phi = Tphi0 * dkx[a];
                    lin_z[i][a] += U_iv[a][j] * T0 + M_mid[j] * c_phi;
                    lin_z[j][a] -= U_iv[a][i] * T0 + M_mid[i] * c_phi;
                }
                IV c_q = Tphi0 * dkx[nm1] + Tq0;
                lin_q[i] += M_mid[j] * c_q;
                lin_q[j] -= M_mid[i] * c_q;

                IV col_lin[MAX_D];
                for (int b = 0; b < nm1; b++) col_lin[b] = Tphi0 * dkx[b];
                col_lin[nm1] = c_q;

                IV half_Tpp0 = HALF_IV * Tpp0;
                IV half_Tqq0 = HALF_IV * Tqq0;
                for (int a = 0; a < G_DIM; a++) {
                    for (int b = a; b < G_DIM; b++) {
                        IV q_edge;
                        if (a == b) {
                            q_edge = half_Tpp0 * bn::square(dkx[a]);
                            if (a == nm1) q_edge += Tpq0 * dkx[nm1] + half_Tqq0;
                        } else {
                            q_edge = Tpp0 * (dkx[a] * dkx[b]);
                            if (b == nm1) q_edge += Tpq0 * dkx[a];
                        }
                        IV bi_i(0.0), bi_j(0.0);
                        if (a < nm1) {
                            bi_i += U_iv[a][j] * col_lin[b];
                            bi_j += U_iv[a][i] * col_lin[b];
                        }
                        if (a != b && b < nm1) {
                            bi_i += U_iv[b][j] * col_lin[a];
                            bi_j += U_iv[b][i] * col_lin[a];
                        }
                        Q2[i][a][b] += bi_i + M_mid[j] * q_edge;
                        Q2[j][a][b] -= bi_j + M_mid[i] * q_edge;
                    }
                }

                IV Tpp = iv_d2T_dphi2(p_iv, Q), Tpq = iv_d2T_dphidq(p_iv, Q), Tqq = iv_d2T_dq2(p_iv, Q);
                IV dTpp = Tpp - Tpp0, dTpq = Tpq - Tpq0, dTqq = Tqq - Tqq0;
                IV dp2 = bn::square(dp);
                IV dR = HALF_IV * dTpp * dp2 + dTpq * (dp * dQ) + HALF_IV * dTqq * dQ2;
                IV Rfull = HALF_IV * Tpp * dp2 + Tpq * (dp * dQ) + HALF_IV * Tqq * dQ2;
                rem3[i] += M_mid[j] * dR + dM[j] * Rfull;
                rem3[j] -= M_mid[i] * dR + dM[i] * Rfull;
            }
        }

        for (int i = 0; i < n; i++) if (d2_vec[i] < 1e-12) d2_vec[i] = 1e-12;

        IV dX[MAX_D];
        for (int a = 0; a < nm1; a++) dX[a] = dZ[a];
        dX[nm1] = dQ;

        IV gD_sq(0.0);
        for (int i = 0; i < n; i++) {
            IV ti = T_mid[i] + lin_q[i] * dQ + rem3[i];
            for (int a = 0; a < nm1; a++) ti += lin_z[i][a] * dZ[a];
            double inv_sd2 = (ONE_IV / bn::sqrt(IV(d2_vec[i]))).upper();
            for (int a = 0; a < G_DIM; a++) {
                IV da2 = Q2[i][a][a] * bn::square(dX[a]);
                ti += da2;
                if (out_axis_err) out_axis_err[a] += iv_abs_hi(M_box[i] * da2) * inv_sd2;
                for (int b = a + 1; b < G_DIM; b++) {
                    IV dab = Q2[i][a][b] * (dX[a] * dX[b]);
                    ti += dab;
                    if (out_axis_err) {
                        double e = 0.5 * iv_abs_hi(M_box[i] * dab) * inv_sd2;
                        out_axis_err[a] += e;
                        out_axis_err[b] += e;
                    }
                }
            }
            IV gi = M_box[i] * ti;
            gD_sq += bn::square(gi) / IV(d2_vec[i]);
        }
        double sq_hi = std::max(0.0, gD_sq.upper());
        gD_hi = bn::sqrt(IV(sq_hi)).upper();
    }

    double alphaD_est = estimate_norm_alpha_fl(W_est, d2_vec);
    if (alphaD_est < 1e-5) alphaD_est = 1e-5;
    double rhoD_try = 1.15 * gD_hi / alphaD_est;
    if (rhoD_try < 1e-9) rhoD_try = 1e-9;

    RoundGuard rg;
    const double mults[4] = {1.0, 1.5, 2.2, 3.3};
    for (int mi = 0; mi < 4; mi++) {
        double rhoD = (IV(rhoD_try) * IV(mults[mi])).upper();
        double pair_dth[MAX_N][MAX_N];
        double W_lo[MAX_N][MAX_N] = {{0}};
        double w_step_lo[3] = {INFINITY, INFINITY, INFINITY};
        bool ok_phi = true;
        for (int i = 0; i < n && ok_phi; i++) {
            for (int j = i + 1; j < n; j++) {
                IV inv_sum = ONE_IV / IV(d2_vec[i]) + ONE_IV / IV(d2_vec[j]);
                double dth_ij = (IV(rhoD) * bn::sqrt(inv_sum)).upper();
                pair_dth[i][j] = dth_ij;
                IV dphi_iv = IV(dth_ij) / TWO_IV;
                IV p_iv = Phi_hat_box[i][j] + IV(-dphi_iv.upper(), dphi_iv.upper());
                if (p_iv.lower() <= 1e-5 || p_iv.upper() >= PI_IV.lower() - 1e-5) { ok_phi = false; break; }
                IV w_iv = IV(M_box[i].lower()) * IV(M_box[j].lower()) * IV(iv_f2q(p_iv, Q).lower());
                double w_lo = w_iv.lower();
                if (w_lo <= 0.0) { ok_phi = false; break; }
                W_lo[i][j] = W_lo[j][i] = w_lo;
                if (need_unscaled_alpha) {
                    int step_s = j - i;
                    if (step_s > ns) step_s = n - step_s;
                    if (w_lo < w_step_lo[step_s - 1]) w_step_lo[step_s - 1] = w_lo;
                }
            }
        }
        if (!ok_phi) break;

        double alphaD_req = (IV(gD_hi) / IV(rhoD) + IV(1e-12)).upper();
        IV prod_lo = IV(alphaD_req) * IV(rhoD);
        if (alphaD_req < 1.0 && gD_hi < prod_lo.lower() &&
            certify_norm_laplacian(W_lo, d2_vec, alphaD_req)) {
            if (need_unscaled_alpha) {
                double alpha_lo = INFINITY;
                for (int k = 0; k < ns; k++) {
                    IV ak(0.0);
                    for (int s = 0; s < ns; s++) ak += C_KS_IV[k][s] * IV(w_step_lo[s]);
                    if (ak.lower() < alpha_lo) alpha_lo = ak.lower();
                }
                if (!(alpha_lo > 0.0)) continue;
                out_alpha_lo = alpha_lo;
            } else {
                out_alpha_lo = 0.0;
            }
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    out_D0[i][j] = TWO_IV * Phi_hat_box[i][j] + IV(-pair_dth[i][j], pair_dth[i][j]);
                }
            }
            return true;
        }
    }
    return false;
}

struct Stats {
    uint64_t visited = 0;
    uint64_t pruned_sector = 0;
    uint64_t pruned_sphere = 0;
    uint64_t pruned_mass = 0;
    uint64_t certE_energy = 0;
    uint64_t certG_gapsum = 0;
    uint64_t certP_phi = 0;
    uint64_t certO_origin = 0;
    int max_depth = 0;
};

/* Non-rigorous float inverse of K_q(s) = 1/(s*(1-q+q*s^2)^(3/2)); candidate psi verified in Boost.Interval! */
static double inv_Kq_fl(double val, double q) {
    if (val <= 1.0) return 1.0;
    double lo = 1e-6, hi = 1.0;
    for (int it = 0; it < 50; it++) {
        double mid = 0.5 * (lo + hi);
        double A = 1.0 - q + q * mid * mid;
        double k = 1.0 / (mid * A * std::sqrt(A));
        if (k > val) lo = mid; else hi = mid;
    }
    return 0.5 * (lo + hi);
}

/* Certificate G (n = 6 Bipartite Log-Convex Gap-Sum Exclusion). Called inside RoundGuard! */
static bool try_cert_G_n6(const IV M_box[MAX_N], const IV &Qs, double Omega_hi) {
    if (G_N != 6 || !(Omega_hi > 0.0 && std::isfinite(Omega_hi))) return false;
    double m_pos_lo[6];
    for (int j = 0; j < 6; j++) m_pos_lo[j] = std::max(0.0, M_box[j].lower());

    IV Qlo_iv(Qs.lower());
    for (int parity = 0; parity < 2; parity++) {
        double psi[3], Br_hi[3], m_prod_lo[3];
        bool ok = true;
        double psi_sum_fl = 0.0;
        for (int t = 0; t < 3; t++) {
            int r = 2 * t + parity;
            int rm = (r + 5) % 6;
            int rp = (r + 1) % 6;
            if (!(m_pos_lo[rm] > 1e-9 && m_pos_lo[rp] > 1e-9)) { ok = false; break; }
            IV other_iv(0.0);
            for (int j = 0; j < 6; j++) {
                if (j != r && j != rm && j != rp) other_iv += IV(m_pos_lo[j]);
            }
            IV br_iv = IV(Omega_hi) - IV(other_iv.lower());
            double br = br_iv.upper();
            if (!(br > 0.0)) return true; /* M_r > sum_{j in S_r} m_j >= Omega_hi */
            Br_hi[t] = br;
            IV mp_iv = IV(m_pos_lo[rm]) * IV(m_pos_lo[rp]);
            m_prod_lo[t] = mp_iv.lower();
            if (!(m_prod_lo[t] > 0.0)) { ok = false; break; }
            double rhs_k = br / (2.0 * std::sqrt(m_prod_lo[t]));
            double s_est = inv_Kq_fl(rhs_k, Qs.lower());
            if (s_est >= 0.999999) { ok = false; break; }
            psi[t] = 0.9995 * std::asin(s_est);
            if (!(psi[t] > 1e-6 && psi[t] < HALF_PI_IV.lower() - 1e-6)) { ok = false; break; }
            psi_sum_fl += psi[t];
        }
        if (!ok || psi_sum_fl <= 0.5 * M_PI + 1e-6) continue;

        IV psi_sum = IV(psi[0]) + IV(psi[1]) + IV(psi[2]);
        if (!(psi_sum.lower() > HALF_PI_IV.upper())) continue;

        bool all3 = true;
        for (int t = 0; t < 3; t++) {
            IV k_iv = iv_Kq(IV(psi[t]), Qlo_iv);
            IV lhs_iv = TWO_IV * bn::sqrt(IV(m_prod_lo[t])) * k_iv;
            if (!(lhs_iv.lower() > Br_hi[t])) { all3 = false; break; }
        }
        if (all3) return true;
    }
    return false;
}

/* Called inside RoundGuard! Returns: 0 = uncertified, 1 = Cert E, 2 = Cert G */
static int try_cert_E_slice(const IV M_mid[MAX_N], const IV M_box[MAX_N],
                            const double z_mid[MAX_N], const IV dZ[MAX_N],
                            const IV &z2_sum, const IV &Qs, int j_star,
                            const double th_cand[MAX_N], double &out_gap) {
    int n = G_N, nm1 = G_NM1;
    double mj_hi = std::min(M_box[j_star].upper(), 0.499999999);
    if (mj_hi >= 0.4999) { out_gap = 1e9; return 0; }

    IV Qhi_iv(Qs.upper());
    IV HF[MAX_N][MAX_N];
    for (int i = 0; i < n; i++) {
        HF[i][i] = ZERO_IV;
        for (int j = i + 1; j < n; j++) {
            IV th_j = (j == nm1) ? TWO_PI_IV : IV(th_cand[j]);
            IV phi = (th_j - IV(th_cand[i])) / TWO_IV;
            if (phi.lower() <= 1e-5 || phi.upper() >= PI_IV.lower() - 1e-5) { out_gap = 1e9; return 0; }
            HF[i][j] = HF[j][i] = iv_Wq(phi, Qhi_iv) + HALF_IV * bn::square(iv_sin(phi));
        }
    }

    double m_pos_hi[MAX_N], m_pos_lo[MAX_N];
    IV sum_m2_pos(0.0);
    for (int j = 0; j < n; j++) {
        m_pos_lo[j] = std::max(0.0, M_box[j].lower());
        m_pos_hi[j] = std::min(0.5, M_box[j].upper());
        if (m_pos_hi[j] <= 0.0) { out_gap = -1.0; return 1; }
        sum_m2_pos += bn::square(IV(m_pos_lo[j]));
    }
    IV mHFm_pos(0.0);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            mHFm_pos += TWO_IV * (IV(m_pos_hi[i]) * IV(m_pos_hi[j]) * IV(HF[i][j].upper()));

    IV one_p_3q = ONE_IV + THREE_IV * Qhi_iv;
    double lhs_const_lo = iv_L_jensen_pt(mj_hi, Qs.lower()).lower();
    double best_sum_m2_lo = std::max(sum_m2_pos.lower(), (INV_N_IV + z2_sum).lower());
    double two_U_pos = std::max(0.0, (IV(mHFm_pos.upper()) - IV(0.25)).upper());
    IV rhs_pos = one_p_3q * IV(two_U_pos) + (ONE_IV - IV(best_sum_m2_lo));
    double gap = (IV(rhs_pos.upper()) - IV(lhs_const_lo)).upper();
    if (gap < 0.0) { out_gap = gap; return 1; }

    IV c0(0.0), HF_Mmid[MAX_N];
    for (int i = 0; i < n; i++) HF_Mmid[i] = ZERO_IV;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            c0 += TWO_IV * (M_mid[i] * M_mid[j]) * HF[i][j];
            HF_Mmid[i] += HF[i][j] * M_mid[j];
            HF_Mmid[j] += HF[i][j] * M_mid[i];
        }
    }
    IV HFU[MAX_N][MAX_N];
    for (int i = 0; i < n; i++)
        for (int b = 0; b < nm1; b++) {
            IV s(0.0);
            for (int j = 0; j < n; j++) if (j != i) s += HF[i][j] * U_iv[b][j];
            HFU[i][b] = s;
        }
    IV c2(0.0);
    for (int a = 0; a < nm1; a++) {
        IV q_aa(0.0);
        for (int i = 0; i < n; i++) q_aa += U_iv[a][i] * HFU[i][a];
        c2 += q_aa * bn::square(dZ[a]);
        for (int b = a + 1; b < nm1; b++) {
            IV q_ab(0.0);
            for (int i = 0; i < n; i++) q_ab += U_iv[a][i] * HFU[i][b];
            c2 += TWO_IV * q_ab * (dZ[a] * dZ[b]);
        }
    }

    if (M_mid[j_star].upper() < 0.4999) {
        IV zmid2(0.0);
        for (int a = 0; a < nm1; a++) zmid2 += bn::square(IV(z_mid[a]));
        IV L_mid = iv_L_jensen_iv(M_mid[j_star], Qs.lower());
        IV neg_dL = iv_neg_dL_dm(M_mid[j_star], Qs.lower());

        IV val0 = one_p_3q * (c0 - IV(0.25)) + (ONE_IV - INV_N_IV - zmid2) - L_mid;
        IV lin_tot(0.0);
        for (int a = 0; a < nm1; a++) {
            IV proj(0.0);
            for (int j = 0; j < n; j++) proj += U_iv[a][j] * HF_Mmid[j];
            IV ga = (TWO_IV * one_p_3q) * proj - TWO_IV * IV(z_mid[a]) + neg_dL * U_iv[a][j_star];
            lin_tot += ga * dZ[a];
        }
        IV diff_tot = val0 + lin_tot + one_p_3q * c2;
        if (diff_tot.upper() < gap) gap = diff_tot.upper();
        if (diff_tot.upper() < 0.0) { out_gap = diff_tot.upper(); return 1; }
    }

    if (G_N == 6) {
        double Omega_hi = rhs_pos.upper();
        IV c1_iv = TWO_IV * dot_dM_vec(dZ, HF_Mmid);
        IV mHFm_cen = c0 + c1_iv + c2;
        double two_U_cen = std::max(0.0, (IV(mHFm_cen.upper()) - IV(0.25)).upper());
        double om_cen = (one_p_3q * IV(two_U_cen) + (ONE_IV - IV(best_sum_m2_lo))).upper();
        if (om_cen < Omega_hi) Omega_hi = om_cen;
        if (try_cert_G_n6(M_box, Qs, Omega_hi)) {
            out_gap = -1.0;
            return 2;
        }
    }
    out_gap = gap;
    return 0;
}

static int try_cert_E_with_th(const IV M_mid[MAX_N], const IV M_box[MAX_N],
                              const double z_mid[MAX_N], const IV dZ[MAX_N],
                              const IV &z2_sum, const IV &Q, int j_star, const double th_cand[MAX_N]) {
    int nm1 = G_NM1;
    if (!(th_cand[0] > 1e-5 && th_cand[nm1 - 1] < TWO_PI_IV.lower() - 1e-5)) return 0;
    for (int r = 0; r < nm1 - 1; r++) if (th_cand[r + 1] <= th_cand[r] + 1e-5) return 0;

    double gap1 = 1e9;
    int r1 = try_cert_E_slice(M_mid, M_box, z_mid, dZ, z2_sum, Q, j_star, th_cand, gap1);
    if (r1 > 0) return r1;

    if (gap1 < ((G_N == 6) ? 1.80 : 0.60) && (Q.upper() - Q.lower()) > 1e-4) {
        double qm = 0.5 * (Q.lower() + Q.upper());
        double q1 = 0.5 * (Q.lower() + qm), q3 = 0.5 * (qm + Q.upper());
        double qpts[9] = {Q.lower(), 0.5 * (Q.lower() + q1), q1, 0.5 * (q1 + qm), qm,
                          0.5 * (qm + q3), q3, 0.5 * (q3 + Q.upper()), Q.upper()};
        for (int s = 0; s < 8; s++) if (!(qpts[s] <= qpts[s + 1])) return 0;
        int used_kind = 1;
        for (int s = 0; s < 8; s++) {
            double gs = 1e9;
            int rs = try_cert_E_slice(M_mid, M_box, z_mid, dZ, z2_sum, IV(qpts[s], qpts[s + 1]), j_star, th_cand, gs);
            if (rs == 0) return 0;
            if (rs == 2) used_kind = 2;
        }
        return used_kind;
    }
    return 0;
}

/* Called in FE_TONEAREST */
static bool certify_origin_subbox(const IV Zh[MAX_N], const IV &Q, double q_mid, const IV &dQ) {
    int n = G_N, nm1 = G_NM1;
    double zh_mid[MAX_N], mh_fl[MAX_N];
    IV dZh[MAX_N], Mh_mid[MAX_N], Mh_box[MAX_N];

    {
        RoundGuard rg;
        for (int a = 0; a < nm1; a++) {
            zh_mid[a] = 0.5 * (Zh[a].lower() + Zh[a].upper());
            dZh[a] = Zh[a] - IV(zh_mid[a]);
        }
        for (int j = 0; j < n; j++) {
            IV mm = INV_N_IV, dm(0.0);
            for (int a = 0; a < nm1; a++) {
                mm += IV(zh_mid[a]) * U_iv[a][j];
                dm += dZh[a] * U_iv[a][j];
            }
            Mh_mid[j] = mm;
            Mh_box[j] = mm + dm;
            if (Mh_box[j].lower() <= 1e-4) return false;
        }
    }
    for (int j = 0; j < n; j++) {
        double mf = 1.0 / (double)n;
        for (int a = 0; a < nm1; a++) mf += zh_mid[a] * U_fl[a][j];
        mh_fl[j] = mf;
    }

    double th_h[MAX_N], Kz_h[MAX_N][MAX_N], Kq_h[MAX_N];
    solve_theta_and_K_fl(mh_fl, q_mid, nullptr, 15, th_h, Kz_h, Kq_h);
    if (!(th_h[0] > 1e-5 && th_h[nm1 - 1] < TWO_PI_IV.lower() - 1e-5)) return false;
    for (int r = 0; r < nm1 - 1; r++) if (th_h[r + 1] <= th_h[r] + 1e-5) return false;

    IV D0_h[MAX_N][MAX_N];
    double alpha_lo = 0.0;
    if (!lock_angle_ball(Mh_mid, Mh_box, dZh, Q, q_mid, dQ, th_h, Kz_h, Kq_h, D0_h, alpha_lo, true, nullptr))
        return false;

    double s1_fl = std::sin(M_PI / (double)n);
    double A1_fl = 1.0 - q_mid + q_mid * s1_fl * s1_fl;
    double gamma_fl = 0.5 * (1.0 + 3.0 * q_mid * s1_fl * s1_fl / A1_fl);

    IV e_Kq[MAX_N][MAX_N], e_wH[MAX_N][MAX_N], e_cs[MAX_N][MAX_N], e_ca[MAX_N][MAX_N];
    double H_fl[MAX_N][MAX_N] = {{0}}, Sg_fl[MAX_N][MAX_N] = {{0}};

    {
        RoundGuard rg;
        IV gam_iv(gamma_fl);
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                IV phi = D0_h[i][j] / TWO_IV;
                if (phi.lower() <= 1e-5 || phi.upper() >= PI_IV.lower() - 1e-5) return false;
                IV kq = iv_Kq(phi, Q);
                IV tq = iv_Tq(phi, Q);
                IV f2 = iv_f2q(phi, Q);
                IV s = iv_sin(phi), s2 = bn::square(s), Aq = iv_Aq_iv(s, Q);
                IV c_fac = HALF_IV * (ONE_IV + THREE_IV * ((Q * s2) / Aq));
                e_Kq[i][j] = kq;
                e_wH[i][j] = gam_iv * (Mh_box[i] * Mh_box[j]) * f2;
                e_cs[i][j] = HALF_IV * (gam_iv + c_fac) * tq;
                e_ca[i][j] = HALF_IV * (gam_iv - c_fac) * tq;
            }
        }
    }

    /* Non-rigorous float midpoint solve for fixed real trial matrix LU_fl */
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            double w_mid = 0.5 * (e_wH[i][j].lower() + e_wH[i][j].upper());
            double cs_mid = 0.5 * (e_cs[i][j].lower() + e_cs[i][j].upper());
            H_fl[i][i] += w_mid; H_fl[j][j] += w_mid;
            H_fl[i][j] -= w_mid; H_fl[j][i] -= w_mid;
            for (int a = 0; a < nm1; a++) {
                double mv = mh_fl[j] * U_fl[a][i] + mh_fl[i] * U_fl[a][j];
                Sg_fl[i][a] += cs_mid * mv;
                Sg_fl[j][a] -= cs_mid * mv;
            }
        }
    }
    double Msys[MAX_N][2 * MAX_N] = {{0}};
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) Msys[i][j] = H_fl[i][j] + 1.0;
        for (int a = 0; a < nm1; a++) Msys[i][n + a] = Sg_fl[i][a];
    }
    int ncols = n + nm1;
    for (int col = 0; col < n; col++) {
        int piv = col;
        for (int r = col + 1; r < n; r++) if (std::fabs(Msys[r][col]) > std::fabs(Msys[piv][col])) piv = r;
        if (std::fabs(Msys[piv][col]) < 1e-13) return false;
        if (piv != col) for (int j = col; j < ncols; j++) std::swap(Msys[col][j], Msys[piv][j]);
        double div = Msys[col][col];
        for (int j = col; j < ncols; j++) Msys[col][j] /= div;
        for (int r = 0; r < n; r++) if (r != col) {
            double f = Msys[r][col];
            for (int j = col; j < ncols; j++) Msys[r][j] -= f * Msys[col][j];
        }
    }
    double LU_fl[MAX_N][MAX_N];
    for (int i = 0; i < n; i++)
        for (int a = 0; a < nm1; a++) {
            LU_fl[i][a] = Msys[i][n + a];
            if (!std::isfinite(LU_fl[i][a])) return false;
        }

    /* Rigorous Boost.Interval edge-sum assembly & negativity certification */
    RoundGuard rg;
    IV gam_iv(gamma_fl);
    IV AgU[MAX_N][MAX_N], Qub[MAX_N][MAX_N];
    for (int i = 0; i < n; i++)
        for (int a = 0; a < nm1; a++) AgU[i][a] = ZERO_IV;
    for (int a = 0; a < nm1; a++)
        for (int b = 0; b < nm1; b++) Qub[a][b] = ZERO_IV;

    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            IV mv[MAX_N], deta[MAX_N];
            for (int a = 0; a < nm1; a++) {
                mv[a] = Mh_box[j] * U_iv[a][i] + Mh_box[i] * U_iv[a][j];
                deta[a] = IV(LU_fl[i][a]) - IV(LU_fl[j][a]);
                IV ag_t = e_ca[i][j] * mv[a];
                AgU[i][a] += ag_t;
                AgU[j][a] -= ag_t;
            }
            for (int a = 0; a < nm1; a++) {
                for (int b = a; b < nm1; b++) {
                    IV dm_e = e_Kq[i][j] * (U_iv[a][i] * U_iv[b][j] + U_iv[a][j] * U_iv[b][i]);
                    IV ls_e = e_cs[i][j] * (deta[a] * mv[b] + deta[b] * mv[a]);
                    IV lhl_e = e_wH[i][j] * (deta[a] * deta[b]);
                    Qub[a][b] += (dm_e - ls_e) + lhl_e;
                }
            }
        }
    }

    IV inv_gam_alpha = ONE_IV / (gam_iv * IV(alpha_lo));
    for (int a = 0; a < nm1; a++) {
        for (int b = a; b < nm1; b++) {
            IV aa_ab(0.0);
            for (int i = 0; i < n; i++) aa_ab += AgU[i][a] * AgU[i][b];
            Qub[a][b] += inv_gam_alpha * aa_ab;
            Qub[b][a] = Qub[a][b];
        }
    }

    bool gersh_ok = true;
    for (int a = 0; a < nm1; a++) {
        IV row_ub(Qub[a][a].upper());
        for (int b = 0; b < nm1; b++) if (b != a) row_ub += IV(iv_abs_hi(Qub[a][b]));
        if (!(row_ub.upper() < 0.0)) { gersh_ok = false; break; }
    }
    if (gersh_ok) return true;

    double M_neg[MAX_N][MAX_N];
    IV rad_off_sq(0.0);
    for (int a = 0; a < nm1; a++) {
        M_neg[a][a] = -Qub[a][a].upper();
        for (int b = a + 1; b < nm1; b++) {
            double mid = 0.5 * (Qub[a][b].lower() + Qub[a][b].upper());
            IV r1 = IV(Qub[a][b].upper()) - IV(mid);
            IV r2 = IV(mid) - IV(Qub[a][b].lower());
            double rad = std::max(r1.upper(), r2.upper());
            M_neg[a][b] = M_neg[b][a] = -mid;
            rad_off_sq += TWO_IV * bn::square(IV(rad));
        }
    }
    IV r_frob = bn::sqrt(IV(std::max(0.0, rad_off_sq.upper())));
    IV ChA[MAX_N][MAX_N], ChL[MAX_N][MAX_N];
    for (int a = 0; a < nm1; a++) {
        for (int b = 0; b < nm1; b++) ChA[a][b] = IV(M_neg[a][b]);
        ChA[a][a] -= IV(r_frob.upper());
    }
    for (int i = 0; i < nm1; i++) {
        for (int j = 0; j < i; j++) {
            IV sum = ChA[i][j];
            for (int k = 0; k < j; k++) sum -= ChL[i][k] * ChL[j][k];
            ChL[i][j] = sum / ChL[j][j];
        }
        IV diag = ChA[i][i];
        for (int k = 0; k < i; k++) diag -= bn::square(ChL[i][k]);
        if (!(diag.lower() > 0.0)) return false;
        ChL[i][i] = bn::sqrt(diag);
    }
    return true;
}

static bool try_cert_origin_q(const IV Z[MAX_D], const IV &Q, double q_mid, const IV &dQ, double z_max_rad) {
    int nm1 = G_NM1;
    const int Ks[3] = {1, 4, 8};
    int nK = (z_max_rad < 0.035) ? 3 : (z_max_rad < 0.09) ? 2 : 1;
    for (int ki = 0; ki < nK; ki++) {
        int K = Ks[ki];
        bool all_seg_ok = true;
        for (int s = 0; s < K; s++) {
            IV Zh[MAX_N];
            {
                RoundGuard rg;
                IV Tseg = IV((double)s, (double)(s + 1)) / IV((double)K);
                if (s == 0) Tseg = IV(0.0, Tseg.upper());
                if (s == K - 1) Tseg = IV(Tseg.lower(), 1.0);
                for (int a = 0; a < nm1; a++) Zh[a] = Tseg * Z[a];
            }
            if (!certify_origin_subbox(Zh, Q, q_mid, dQ)) {
                all_seg_ok = false;
                break;
            }
        }
        if (all_seg_ok) return true;
    }
    return false;
}

static bool try_cert_origin(const IV Z[MAX_D], const IV &Q, double q_mid, const IV &dQ, double z_max_rad) {
    if (try_cert_origin_q(Z, Q, q_mid, dQ, z_max_rad)) return true;
    if (z_max_rad < 0.06 && (Q.upper() - Q.lower()) > 0.008) {
        int nq = (Q.upper() - Q.lower() > 0.04) ? 8 : 4;
        double qpts[9];
        qpts[0] = Q.lower(); qpts[nq] = Q.upper();
        double qm = 0.5 * (Q.lower() + Q.upper());
        if (nq == 4) {
            qpts[1] = 0.5 * (Q.lower() + qm); qpts[2] = qm; qpts[3] = 0.5 * (qm + Q.upper());
        } else {
            double q1 = 0.5 * (Q.lower() + qm), q3 = 0.5 * (qm + Q.upper());
            qpts[1] = 0.5 * (Q.lower() + q1); qpts[2] = q1; qpts[3] = 0.5 * (q1 + qm); qpts[4] = qm;
            qpts[5] = 0.5 * (qm + q3); qpts[6] = q3; qpts[7] = 0.5 * (q3 + Q.upper());
        }
        for (int s = 0; s < nq; s++) if (!(qpts[s] <= qpts[s + 1])) return false;
        for (int s = 0; s < nq; s++) {
            IV Qs(qpts[s], qpts[s + 1]);
            double qsm = 0.5 * (Qs.lower() + Qs.upper());
            IV dQs;
            { RoundGuard rg; dQs = Qs - IV(qsm); }
            if (!try_cert_origin_q(Z, Qs, qsm, dQs, z_max_rad)) return false;
        }
        return true;
    }
    return false;
}

/* ==========================================================================
 * Dynamic Work-Stealing Pool (keeps all CPU cores busy to the last box!)
 * ========================================================================== */
struct PoolItem {
    IV Z[MAX_D];
    int depth;
    bool has_th;
    double th[MAX_N];
};

static constexpr size_t POOL_CAP = (1u << 20);
static std::vector<PoolItem> g_pool;
static int g_active_workers = 0;
static std::atomic<int> g_idle_workers{0};
static std::atomic<bool> g_abort_flag{false};
static int g_split_depth = 12;
static int g_init_tasks = 0;
static int g_done_init = 0;
static std::mutex g_pool_mtx;
static std::condition_variable g_pool_cv;

static bool pool_try_offload(const IV Z[MAX_D], int depth, const double *th_fl) {
    if (g_idle_workers.load(std::memory_order_acquire) <= 0 || depth > 55) return false;
    bool pushed = false;
    {
        std::lock_guard<std::mutex> lk(g_pool_mtx);
        if (g_idle_workers.load(std::memory_order_acquire) > 0 && g_pool.size() < POOL_CAP) {
            PoolItem it;
            for (int a = 0; a < G_DIM; a++) it.Z[a] = Z[a];
            it.depth = depth;
            if (th_fl != nullptr) {
                it.has_th = true;
                for (int j = 0; j < G_N; j++) it.th[j] = th_fl[j];
            } else {
                it.has_th = false;
            }
            g_pool.push_back(it);
            pushed = true;
        }
    }
    if (pushed) g_pool_cv.notify_one();
    return pushed;
}

/* ==========================================================================
 * Main Recursive Box Verifier
 * ========================================================================== */
static bool certify_box(const IV Z[MAX_D], int depth, const double *parent_th, Stats &st) {
    int n = G_N, nm1 = G_NM1;
    st.visited++;
    if (depth > st.max_depth) st.max_depth = depth;

    double z_mid[MAX_N], m_fl[MAX_N];
    IV dZ[MAX_N], M_mid[MAX_N], M_box[MAX_N], z2_sum(0.0);
    IV Q = Z[nm1];
    double q_mid = 0.0;
    IV dQ(0.0);
    double box_max_w = 0.0, z_max_rad = 0.0;
    bool all_pos = true, contains_zero = true;

    {
        RoundGuard rg;
        if (Z[1].lower() > (TAN_PI_N_IV * Z[0]).upper()) { st.pruned_sector++; return true; }
        for (int a = 0; a < nm1; a++) z2_sum += bn::square(Z[a]);
        if (z2_sum.lower() >= SPHERE_RHS_IV.upper()) { st.pruned_sphere++; return true; }

        for (int a = 0; a < nm1; a++) {
            z_mid[a] = 0.5 * (Z[a].lower() + Z[a].upper());
            dZ[a] = Z[a] - IV(z_mid[a]);
            box_max_w = std::max(box_max_w, Z[a].upper() - Z[a].lower());
            z_max_rad = std::max(z_max_rad, iv_abs_hi(Z[a]));
            if (Z[a].lower() > 0.0 || Z[a].upper() < 0.0) contains_zero = false;
        }
        q_mid = 0.5 * (Q.lower() + Q.upper());
        dQ = Q - IV(q_mid);
        box_max_w = std::max(box_max_w, Q.upper() - Q.lower());

        for (int j = 0; j < n; j++) {
            IV mm = INV_N_IV, dm(0.0);
            for (int a = 0; a < nm1; a++) {
                mm += IV(z_mid[a]) * U_iv[a][j];
                dm += dZ[a] * U_iv[a][j];
            }
            M_mid[j] = mm;
            M_box[j] = mm + dm;
            if (M_box[j].upper() <= X_FLOOR_N || M_box[j].lower() >= 0.5) {
                st.pruned_mass++;
                return true;
            }
            if (M_box[j].lower() <= 1e-5) all_pos = false;
        }
    }

    for (int j = 0; j < n; j++) {
        double mf = 1.0 / (double)n;
        for (int a = 0; a < nm1; a++) mf += z_mid[a] * U_fl[a][j];
        m_fl[j] = (mf > 1e-4) ? mf : 1e-4;
    }

    double th_fl[MAX_N], Kz_fl[MAX_N][MAX_N], Kq_fl[MAX_N];
    int niters = (parent_th != nullptr && box_max_w < 0.04) ? 5 : 20;
    solve_theta_and_K_fl(m_fl, q_mid, parent_th, niters, th_fl, Kz_fl, Kq_fl);
    bool valid_th = (th_fl[0] > 1e-5 && th_fl[nm1 - 1] < TWO_PI_IV.lower() - 1e-5);
    for (int r = 0; r < nm1 - 1; r++) if (th_fl[r + 1] <= th_fl[r] + 1e-5) valid_th = false;

    /* CERTIFICATE E / G */
    {
        int j_star = 0;
        for (int j = 1; j < n; j++) if (M_box[j].upper() < M_box[j_star].upper()) j_star = j;
        if (M_box[j_star].upper() < 0.4999) {
            int res = 0;
            {
                RoundGuard rg;
                if (valid_th)
                    res = try_cert_E_with_th(M_mid, M_box, z_mid, dZ, z2_sum, Q, j_star, th_fl);
            }
            if (res > 0) { if (res == 1) st.certE_energy++; else st.certG_gapsum++; return true; }
            if (!all_pos) {
                double m_soft[MAX_N], s_tot = 0.0;
                for (int j = 0; j < n; j++) { m_soft[j] = std::max(m_fl[j], 0.05); s_tot += m_soft[j]; }
                for (int j = 0; j < n; j++) m_soft[j] /= s_tot;
                double th_soft[MAX_N];
                solve_theta_and_K_fl(m_soft, q_mid, TH_REG_FL, 10, th_soft, nullptr, nullptr);
                {
                    RoundGuard rg;
                    res = try_cert_E_with_th(M_mid, M_box, z_mid, dZ, z2_sum, Q, j_star, th_soft);
                    if (res == 0)
                        res = try_cert_E_with_th(M_mid, M_box, z_mid, dZ, z2_sum, Q, j_star, TH_REG_FL);
                }
                if (res > 0) { if (res == 1) st.certE_energy++; else st.certG_gapsum++; return true; }
            }
        }
    }

    /* CERTIFICATE P */
    double axis_err[MAX_D] = {0};
    bool has_axis_err = false;
    if (valid_th && all_pos && !contains_zero) {
        IV D0[MAX_N][MAX_N];
        double alpha_lo = 0.0;
        bool lok = lock_angle_ball(M_mid, M_box, dZ, Q, q_mid, dQ, th_fl, Kz_fl, Kq_fl, D0, alpha_lo, false, axis_err);
        if (!lok) {
            double esum = 0.0;
            for (int a = 0; a < G_DIM; a++) esum += axis_err[a];
            has_axis_err = (esum > 0.0);
        }
        if (lok) {
            RoundGuard rg;
            bool d0_ok = true;
            double K_mid_fl[MAX_N][MAX_N] = {{0}};
            IV dK_iv[MAX_N][MAX_N], M_rad[MAX_N];
            for (int i = 0; i < n; i++) M_rad[i] = ZERO_IV;
            for (int i = 0; i < n && d0_ok; i++) {
                dK_iv[i][i] = ZERO_IV;
                for (int j = i + 1; j < n; j++) {
                    IV phi = D0[i][j] / TWO_IV;
                    if (phi.lower() <= 1e-5 || phi.upper() >= PI_IV.lower() - 1e-5) { d0_ok = false; break; }
                    IV k_iv = iv_Kq(phi, Q);
                    M_rad[i] += M_box[j] * k_iv;
                    M_rad[j] += M_box[i] * k_iv;
                    double km = 0.5 * (k_iv.lower() + k_iv.upper());
                    K_mid_fl[i][j] = K_mid_fl[j][i] = km;
                    dK_iv[i][j] = dK_iv[j][i] = k_iv - IV(km);
                }
            }
            if (d0_ok) {
                double max_Mlo = -1.0, min_Mhi = INFINITY;
                for (int i = 0; i < n; i++) {
                    max_Mlo = std::max(max_Mlo, M_rad[i].lower());
                    min_Mhi = std::min(min_Mhi, M_rad[i].upper());
                }
                if (max_Mlo > min_Mhi) { st.certP_phi++; return true; }
                IV delta_box[MAX_N], delta_mid[MAX_N];
                for (int i = 0; i < n; i++) {
                    delta_box[i] = M_box[i] - INV_N_IV;
                    delta_mid[i] = M_mid[i] - INV_N_IV;
                }
                IV K_m_mid[MAX_N], K_dm_mid[MAX_N];
                for (int i = 0; i < n; i++) {
                    K_m_mid[i] = ZERO_IV; K_dm_mid[i] = ZERO_IV;
                    for (int j = 0; j < n; j++) if (j != i) {
                        IV km(K_mid_fl[i][j]);
                        K_m_mid[i] += km * M_mid[j];
                        K_dm_mid[i] += km * delta_mid[j];
                    }
                }
                IV val0(0.0), grad_vec[MAX_N];
                for (int i = 0; i < n; i++) {
                    val0 += delta_mid[i] * K_m_mid[i];
                    grad_vec[i] = K_m_mid[i] + K_dm_mid[i];
                }
                IV term_lin = dot_dM_vec(dZ, grad_vec);
                IV KU[MAX_N][MAX_N];
                for (int i = 0; i < n; i++)
                    for (int b = 0; b < nm1; b++) {
                        IV s(0.0);
                        for (int j = 0; j < n; j++) if (j != i) s += IV(K_mid_fl[i][j]) * U_iv[b][j];
                        KU[i][b] = s;
                    }
                IV term_quad(0.0);
                for (int a = 0; a < nm1; a++) {
                    IV q_aa(0.0);
                    for (int i = 0; i < n; i++) q_aa += U_iv[a][i] * KU[i][a];
                    term_quad += q_aa * bn::square(dZ[a]);
                    for (int b = a + 1; b < nm1; b++) {
                        IV q_ab(0.0);
                        for (int i = 0; i < n; i++) q_ab += U_iv[a][i] * KU[i][b];
                        term_quad += TWO_IV * q_ab * (dZ[a] * dZ[b]);
                    }
                }
                IV term_dK(0.0);
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        term_dK += (delta_box[i] * M_box[j] + delta_box[j] * M_box[i]) * dK_iv[i][j];

                IV Phi_tot = val0 + term_lin + term_quad + term_dK;
                if (Phi_tot.upper() < 0.0) { st.certP_phi++; return true; }
            }
        }
    }

    /* CERTIFICATE O */
    if (contains_zero || z_max_rad < 0.14) {
        if (try_cert_origin(Z, Q, q_mid, dQ, z_max_rad)) {
            st.certO_origin++;
            return true;
        }
    }

    if (depth >= 90) {
        std::fprintf(stderr, "MAX DEPTH 90 REACHED ON BOX (n=%d)\n", n);
        return false;
    }

    int widest = 0;
    if (has_axis_err) {
        double best_err = -1.0;
        for (int a = 0; a < G_DIM; a++) {
            if (axis_err[a] > best_err && (Z[a].upper() - Z[a].lower()) > 1e-12) {
                best_err = axis_err[a];
                widest = a;
            }
        }
    } else {
        double best_score = Z[0].upper() - Z[0].lower();
        for (int a = 1; a < G_DIM; a++) {
            double w = Z[a].upper() - Z[a].lower();
            double score = (a == nm1) ? (0.5 * w) : w;
            if (score > best_score) { best_score = score; widest = a; }
        }
    }
    double mid = 0.5 * (Z[widest].lower() + Z[widest].upper());
    if (!(Z[widest].lower() < mid && mid < Z[widest].upper())) {
        std::fprintf(stderr, "FATAL: bisection underflow on axis %d\n", widest);
        return false;
    }
    IV Z_l[MAX_D], Z_r[MAX_D];
    for (int a = 0; a < G_DIM; a++) { Z_l[a] = Z[a]; Z_r[a] = Z[a]; }
    Z_l[widest] = IV(Z[widest].lower(), mid);
    Z_r[widest] = IV(mid, Z[widest].upper());

    if (g_abort_flag.load(std::memory_order_acquire)) return false;
    const double *pass_th = valid_th ? th_fl : nullptr;
    if (pool_try_offload(Z_r, depth + 1, pass_th)) {
        return certify_box(Z_l, depth + 1, pass_th, st);
    }
    return certify_box(Z_l, depth + 1, pass_th, st) && certify_box(Z_r, depth + 1, pass_th, st);
}

/* ==========================================================================
 * 256-bit GNU MPFR Independent Constant, Mass Floor & S^2 Counterexample Audit
 * ========================================================================== */
static constexpr mpfr_prec_t PREC = 256;

static void mpfr_Wq_bounds(mpfr_t out_lo, mpfr_t out_hi, const mpfr_t s_lo, const mpfr_t s_hi,
                           const mpfr_t q_lo, const mpfr_t q_hi) {
    /* W_q(s) is decreasing in s, increasing in q: lo at (s_hi, q_lo), hi at (s_lo, q_hi) */
    auto eval_pt = [](mpfr_t r_lo, mpfr_t r_hi, const mpfr_t s, const mpfr_t q) {
        mpfr_t s2_lo, s2_hi, oms_lo, oms_hi, A_lo, A_hi, sqA_lo, sqA_hi, ssqA_lo, ssqA_hi;
        mpfr_t qs2_lo, qs2_hi, t1_lo, t1_hi, opq_lo, opq_hi, t2_lo, t2_hi, num_lo, num_hi, den_lo, den_hi;
        mpfr_inits2(PREC, s2_lo, s2_hi, oms_lo, oms_hi, A_lo, A_hi, sqA_lo, sqA_hi, ssqA_lo, ssqA_hi,
                    qs2_lo, qs2_hi, t1_lo, t1_hi, opq_lo, opq_hi, t2_lo, t2_hi, num_lo, num_hi, den_lo, den_hi, (mpfr_ptr)0);
        mpfr_mul(s2_lo, s, s, MPFR_RNDD); mpfr_mul(s2_hi, s, s, MPFR_RNDU);
        mpfr_ui_sub(oms_lo, 1, s2_hi, MPFR_RNDD); if (mpfr_sgn(oms_lo) < 0) mpfr_set_ui(oms_lo, 0, MPFR_RNDD);
        mpfr_ui_sub(oms_hi, 1, s2_lo, MPFR_RNDU);
        mpfr_mul(t1_lo, q, oms_hi, MPFR_RNDU); mpfr_ui_sub(A_lo, 1, t1_lo, MPFR_RNDD);
        mpfr_mul(t1_hi, q, oms_lo, MPFR_RNDD); mpfr_ui_sub(A_hi, 1, t1_hi, MPFR_RNDU);
        mpfr_sqrt(sqA_lo, A_lo, MPFR_RNDD); mpfr_sqrt(sqA_hi, A_hi, MPFR_RNDU);
        mpfr_mul(ssqA_lo, s, sqA_lo, MPFR_RNDD); mpfr_mul(ssqA_hi, s, sqA_hi, MPFR_RNDU);
        mpfr_mul(qs2_lo, q, s2_lo, MPFR_RNDD); mpfr_mul(qs2_hi, q, s2_hi, MPFR_RNDU);
        mpfr_add_ui(t1_lo, qs2_lo, 1, MPFR_RNDD); mpfr_add_ui(t1_hi, qs2_hi, 1, MPFR_RNDU);
        mpfr_mul(num_lo, oms_lo, t1_lo, MPFR_RNDD); mpfr_mul(num_hi, oms_hi, t1_hi, MPFR_RNDU);
        mpfr_add(t1_lo, A_lo, qs2_lo, MPFR_RNDD); mpfr_add(t1_hi, A_hi, qs2_hi, MPFR_RNDU);
        mpfr_add_ui(opq_lo, q, 1, MPFR_RNDD); mpfr_add_ui(opq_hi, q, 1, MPFR_RNDU);
        mpfr_mul(t2_lo, opq_lo, ssqA_lo, MPFR_RNDD); mpfr_mul(t2_hi, opq_hi, ssqA_hi, MPFR_RNDU);
        mpfr_add(den_lo, t1_lo, t2_lo, MPFR_RNDD); mpfr_add(den_hi, t1_hi, t2_hi, MPFR_RNDU);
        mpfr_mul(den_lo, ssqA_lo, den_lo, MPFR_RNDD); mpfr_mul(den_hi, ssqA_hi, den_hi, MPFR_RNDU);
        mpfr_div(r_lo, num_lo, den_hi, MPFR_RNDD);
        mpfr_div(r_hi, num_hi, den_lo, MPFR_RNDU);
        mpfr_clears(s2_lo, s2_hi, oms_lo, oms_hi, A_lo, A_hi, sqA_lo, sqA_hi, ssqA_lo, ssqA_hi,
                    qs2_lo, qs2_hi, t1_lo, t1_hi, opq_lo, opq_hi, t2_lo, t2_hi, num_lo, num_hi, den_lo, den_hi, (mpfr_ptr)0);
    };
    mpfr_t tmp1, tmp2;
    mpfr_inits2(PREC, tmp1, tmp2, (mpfr_ptr)0);
    eval_pt(out_lo, tmp1, s_hi, q_lo);
    eval_pt(tmp2, out_hi, s_lo, q_hi);
    mpfr_clears(tmp1, tmp2, (mpfr_ptr)0);
}

static void mpfr_init_and_certify(void) {
    mpfr_t pi_lo, pi_hi, tpi_lo, tpi_hi, hpi_lo, hpi_hi, thpi_lo, thpi_hi;
    mpfr_inits2(PREC, pi_lo, pi_hi, tpi_lo, tpi_hi, hpi_lo, hpi_hi, thpi_lo, thpi_hi, (mpfr_ptr)0);
    mpfr_const_pi(pi_lo, MPFR_RNDD); mpfr_const_pi(pi_hi, MPFR_RNDU);
    mpfr_mul_ui(tpi_lo, pi_lo, 2, MPFR_RNDD); mpfr_mul_ui(tpi_hi, pi_hi, 2, MPFR_RNDU);
    mpfr_div_ui(hpi_lo, pi_lo, 2, MPFR_RNDD); mpfr_div_ui(hpi_hi, pi_hi, 2, MPFR_RNDU);
    mpfr_mul_ui(thpi_lo, hpi_lo, 3, MPFR_RNDD); mpfr_mul_ui(thpi_hi, hpi_hi, 3, MPFR_RNDU);

    PI_IV = mpfr_to_iv(pi_lo, pi_hi);
    TWO_PI_IV = mpfr_to_iv(tpi_lo, tpi_hi);
    HALF_PI_IV = mpfr_to_iv(hpi_lo, hpi_hi);
    THREE_HALF_PI_IV = mpfr_to_iv(thpi_lo, thpi_hi);

    mpfr_t a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, s_lo, s_hi;
    mpfr_inits2(PREC, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, s_lo, s_hi, (mpfr_ptr)0);

    mpfr_set_ui(a_lo, 1, MPFR_RNDD); mpfr_div_ui(a_lo, a_lo, G_N, MPFR_RNDD);
    mpfr_set_ui(a_hi, 1, MPFR_RNDU); mpfr_div_ui(a_hi, a_hi, G_N, MPFR_RNDU);
    INV_N_IV = mpfr_to_iv(a_lo, a_hi);

    mpfr_set_d(b_lo, 0.5, MPFR_RNDD); mpfr_sub(b_lo, b_lo, a_hi, MPFR_RNDD);
    mpfr_set_d(b_hi, 0.5, MPFR_RNDU); mpfr_sub(b_hi, b_hi, a_lo, MPFR_RNDU);
    SPHERE_RHS_IV = mpfr_to_iv(b_lo, b_hi);

    mpfr_div_ui(a_lo, pi_lo, G_N, MPFR_RNDD); mpfr_div_ui(a_hi, pi_hi, G_N, MPFR_RNDU);
    mpfr_sin(s_lo, a_lo, MPFR_RNDD); mpfr_sin(s_hi, a_hi, MPFR_RNDU);
    mpfr_cos(c_lo, a_hi, MPFR_RNDD); mpfr_cos(c_hi, a_lo, MPFR_RNDU);
    mpfr_div(b_lo, s_lo, c_hi, MPFR_RNDD); mpfr_div(b_hi, s_hi, c_lo, MPFR_RNDU);
    TAN_PI_N_IV = mpfr_to_iv(b_lo, b_hi);

    /* Fourier basis U_iv from 256-bit MPFR */
    mpfr_t sq2n_lo, sq2n_hi, isqn_lo, isqn_hi;
    mpfr_inits2(PREC, sq2n_lo, sq2n_hi, isqn_lo, isqn_hi, (mpfr_ptr)0);
    mpfr_set_ui(a_lo, 2, MPFR_RNDD); mpfr_div_ui(a_lo, a_lo, G_N, MPFR_RNDD); mpfr_sqrt(sq2n_lo, a_lo, MPFR_RNDD);
    mpfr_set_ui(a_hi, 2, MPFR_RNDU); mpfr_div_ui(a_hi, a_hi, G_N, MPFR_RNDU); mpfr_sqrt(sq2n_hi, a_hi, MPFR_RNDU);
    mpfr_set_ui(a_lo, 1, MPFR_RNDD); mpfr_div_ui(a_lo, a_lo, G_N, MPFR_RNDD); mpfr_sqrt(isqn_lo, a_lo, MPFR_RNDD);
    mpfr_set_ui(a_hi, 1, MPFR_RNDU); mpfr_div_ui(a_hi, a_hi, G_N, MPFR_RNDU); mpfr_sqrt(isqn_hi, a_hi, MPFR_RNDU);

    int row = 0;
    for (int k = 1; k <= (G_N - 1) / 2; k++) {
        for (int j = 0; j < G_N; j++) {
            int m_idx = (k * (j + 1)) % G_N;
            mpfr_mul_ui(a_lo, tpi_lo, m_idx, MPFR_RNDD); mpfr_div_ui(a_lo, a_lo, G_N, MPFR_RNDD);
            mpfr_mul_ui(a_hi, tpi_hi, m_idx, MPFR_RNDU); mpfr_div_ui(a_hi, a_hi, G_N, MPFR_RNDU);
            /* cos and sin over tiny 256-bit interval [a_lo, a_hi] */
            mpfr_t c1, c2, s1, s2;
            mpfr_inits2(PREC, c1, c2, s1, s2, (mpfr_ptr)0);
            mpfr_cos(c1, a_lo, MPFR_RNDD); mpfr_cos(c2, a_hi, MPFR_RNDD); mpfr_min(c_lo, c1, c2, MPFR_RNDD);
            mpfr_cos(c1, a_lo, MPFR_RNDU); mpfr_cos(c2, a_hi, MPFR_RNDU); mpfr_max(c_hi, c1, c2, MPFR_RNDU);
            if (m_idx == 0) mpfr_set_ui(c_hi, 1, MPFR_RNDU);
            mpfr_sin(s1, a_lo, MPFR_RNDD); mpfr_sin(s2, a_hi, MPFR_RNDD); mpfr_min(s_lo, s1, s2, MPFR_RNDD);
            mpfr_sin(s1, a_lo, MPFR_RNDU); mpfr_sin(s2, a_hi, MPFR_RNDU); mpfr_max(s_hi, s1, s2, MPFR_RNDU);
            if (m_idx == 0) { mpfr_set_ui(s_lo, 0, MPFR_RNDD); mpfr_set_ui(s_hi, 0, MPFR_RNDU); }
            RoundGuard rg;
            IV sq2n = mpfr_to_iv(sq2n_lo, sq2n_hi);
            U_iv[row][j] = sq2n * mpfr_to_iv(c_lo, c_hi);
            U_iv[row + 1][j] = sq2n * mpfr_to_iv(s_lo, s_hi);
            U_fl[row][j] = std::sqrt(2.0 / G_N) * std::cos(2.0 * M_PI * m_idx / G_N);
            U_fl[row + 1][j] = std::sqrt(2.0 / G_N) * std::sin(2.0 * M_PI * m_idx / G_N);
            mpfr_clears(c1, c2, s1, s2, (mpfr_ptr)0);
        }
        row += 2;
    }
    if ((G_N % 2) == 0) {
        RoundGuard rg;
        IV isqn = mpfr_to_iv(isqn_lo, isqn_hi);
        for (int j = 0; j < G_N; j++) {
            double sgn = ((j + 1) % 2 == 0) ? 1.0 : -1.0;
            U_iv[row][j] = IV(sgn) * isqn;
            U_fl[row][j] = sgn / std::sqrt((double)G_N);
        }
    }

    for (int k = 1; k <= G_NS; k++) {
        for (int s = 1; s <= G_NS; s++) {
            int idx = (s * k) % G_N;
            if (idx > G_NS) idx = G_N - idx;
            mpfr_mul_ui(a_lo, pi_lo, idx, MPFR_RNDD); mpfr_div_ui(a_lo, a_lo, G_N, MPFR_RNDD);
            mpfr_mul_ui(a_hi, pi_hi, idx, MPFR_RNDU); mpfr_div_ui(a_hi, a_hi, G_N, MPFR_RNDU);
            mpfr_sin(s_lo, a_lo, MPFR_RNDD); mpfr_sin(s_hi, a_hi, MPFR_RNDU);
            mpfr_mul(b_lo, s_lo, s_lo, MPFR_RNDD); mpfr_mul(b_hi, s_hi, s_hi, MPFR_RNDU);
            unsigned long mult = (2 * s == G_N) ? 2UL : 4UL;
            mpfr_mul_ui(b_lo, b_lo, mult, MPFR_RNDD); mpfr_mul_ui(b_hi, b_hi, mult, MPFR_RNDU);
            C_KS_IV[k - 1][s - 1] = mpfr_to_iv(b_lo, b_hi);
        }
    }

    /* Certify uniform analytic mass floor in 256-bit MPFR (for n = 4, 5) over all q in [0, 1] */
    X_FLOOR_N = (G_N == 4) ? 0.175 : (G_N == 5) ? 0.017 : 0.0;
    if (G_N < 6) {
        const int NQ = 1000;
        mpfr_t p4_lo, p4_hi, s4_lo, s4_hi, p8_lo, p8_hi, s8_lo, s8_hi, s82_lo, s82_hi;
        mpfr_inits2(PREC, p4_lo, p4_hi, s4_lo, s4_hi, p8_lo, p8_hi, s8_lo, s8_hi, s82_lo, s82_hi, (mpfr_ptr)0);
        mpfr_div_ui(p4_lo, pi_lo, 4, MPFR_RNDD); mpfr_div_ui(p4_hi, pi_hi, 4, MPFR_RNDU);
        mpfr_sin(s4_lo, p4_lo, MPFR_RNDD); mpfr_sin(s4_hi, p4_hi, MPFR_RNDU);
        mpfr_div_ui(p8_lo, pi_lo, 8, MPFR_RNDD); mpfr_div_ui(p8_hi, pi_hi, 8, MPFR_RNDU);
        mpfr_sin(s8_lo, p8_lo, MPFR_RNDD); mpfr_sin(s8_hi, p8_hi, MPFR_RNDU);
        mpfr_mul(s82_lo, s8_lo, s8_lo, MPFR_RNDD); mpfr_mul(s82_hi, s8_hi, s8_hi, MPFR_RNDU);

        double min_margin = 1e9;
        for (int k = 0; k < NQ; k++) {
            mpfr_t ql, qh, w4_lo, w4_hi, w8_lo, w8_hi, lhs_lo, rhs_hi;
            mpfr_inits2(PREC, ql, qh, w4_lo, w4_hi, w8_lo, w8_hi, lhs_lo, rhs_hi, (mpfr_ptr)0);
            mpfr_set_ui(ql, k, MPFR_RNDD); mpfr_div_ui(ql, ql, NQ, MPFR_RNDD);
            mpfr_set_ui(qh, k + 1, MPFR_RNDU); mpfr_div_ui(qh, qh, NQ, MPFR_RNDU);
            mpfr_Wq_bounds(w4_lo, w4_hi, s4_lo, s4_hi, ql, qh);

            /* LHS lower bound: L(1 - x_floor, ql) */
            mpfr_t omx, omq, base_hi, den_hi;
            mpfr_inits2(PREC, omx, omq, base_hi, den_hi, (mpfr_ptr)0);
            mpfr_set_d(omx, X_FLOOR_N, MPFR_RNDU); mpfr_ui_sub(omx, 1, omx, MPFR_RNDD); /* <= 1 - x_floor */
            mpfr_ui_sub(omq, 1, ql, MPFR_RNDU); /* >= 1 - ql */
            mpfr_mul_ui(a_hi, omq, 2, MPFR_RNDU); mpfr_div(a_hi, a_hi, omx, MPFR_RNDU);
            mpfr_mul(b_lo, omx, omx, MPFR_RNDD); mpfr_div(b_hi, ql, b_lo, MPFR_RNDU);
            mpfr_add(base_hi, a_hi, b_hi, MPFR_RNDU);
            mpfr_sqrt(c_hi, base_hi, MPFR_RNDU); mpfr_mul(den_hi, base_hi, c_hi, MPFR_RNDU);
            mpfr_ui_div(lhs_lo, 4, den_hi, MPFR_RNDD);

            /* RHS upper bound */
            mpfr_t twoU_hi, op3q_hi, om_sum2_hi, xf_lo, xf_hi;
            mpfr_inits2(PREC, twoU_hi, op3q_hi, om_sum2_hi, xf_lo, xf_hi, (mpfr_ptr)0);
            mpfr_set_d(xf_lo, X_FLOOR_N, MPFR_RNDD); mpfr_set_d(xf_hi, X_FLOOR_N, MPFR_RNDU);
            mpfr_mul_ui(op3q_hi, qh, 3, MPFR_RNDU); mpfr_add_ui(op3q_hi, op3q_hi, 1, MPFR_RNDU);
            /* 1 - x^2 - (1-x)^2/(n-1) maximized at x = x_floor */
            mpfr_mul(a_lo, xf_lo, xf_lo, MPFR_RNDD);
            mpfr_mul(b_lo, omx, omx, MPFR_RNDD); mpfr_div_ui(b_lo, b_lo, G_NM1, MPFR_RNDD);
            mpfr_add(a_lo, a_lo, b_lo, MPFR_RNDD);
            mpfr_ui_sub(om_sum2_hi, 1, a_lo, MPFR_RNDU);

            if (G_N == 4) {
                mpfr_div_ui(twoU_hi, w4_hi, 2, MPFR_RNDU);
            } else {
                mpfr_Wq_bounds(w8_lo, w8_hi, s8_lo, s8_hi, ql, qh);
                mpfr_t A4_lo, A4_hi, cr_lo, cr_hi, gp_lo, omx_hi;
                mpfr_inits2(PREC, A4_lo, A4_hi, cr_lo, cr_hi, gp_lo, omx_hi, (mpfr_ptr)0);
                mpfr_div_ui(A4_lo, w4_lo, 2, MPFR_RNDD); mpfr_add_d(A4_lo, A4_lo, 0.25, MPFR_RNDD);
                mpfr_div_ui(A4_hi, w4_hi, 2, MPFR_RNDU); mpfr_add_d(A4_hi, A4_hi, 0.25, MPFR_RNDU);
                mpfr_mul_d(a_lo, s82_lo, 0.5, MPFR_RNDD); mpfr_add(cr_lo, w8_lo, a_lo, MPFR_RNDD);
                mpfr_mul_d(a_hi, s82_hi, 0.5, MPFR_RNDU); mpfr_add(cr_hi, w8_hi, a_hi, MPFR_RNDU);
                /* Explicit concavity check g''(x) = -2*(2*cr - A4) < 0 and g'(x_floor) > 0 */
                mpfr_mul_ui(a_lo, cr_lo, 2, MPFR_RNDD); mpfr_sub(a_lo, a_lo, A4_hi, MPFR_RNDD);
                if (mpfr_sgn(a_lo) <= 0) { std::fprintf(stderr, "FATAL: MPFR 2*cross_4 - A4 <= 0\n"); std::exit(1); }
                mpfr_sub(a_lo, cr_lo, A4_hi, MPFR_RNDD); mpfr_mul_ui(a_lo, a_lo, 2, MPFR_RNDD);
                mpfr_mul_ui(b_hi, cr_hi, 2, MPFR_RNDU); mpfr_sub(b_hi, b_hi, A4_lo, MPFR_RNDU);
                mpfr_mul(b_hi, b_hi, xf_hi, MPFR_RNDU); mpfr_mul_ui(b_hi, b_hi, 2, MPFR_RNDU);
                mpfr_sub(gp_lo, a_lo, b_hi, MPFR_RNDD);
                if (mpfr_sgn(gp_lo) <= 0) { std::fprintf(stderr, "FATAL: MPFR g'<=0\n"); std::exit(1); }
                mpfr_ui_sub(omx_hi, 1, xf_lo, MPFR_RNDU);
                mpfr_mul(a_hi, omx_hi, omx_hi, MPFR_RNDU); mpfr_mul(a_hi, a_hi, A4_hi, MPFR_RNDU);
                mpfr_mul(b_hi, xf_hi, omx_hi, MPFR_RNDU); mpfr_mul(b_hi, b_hi, cr_hi, MPFR_RNDU);
                mpfr_mul_ui(b_hi, b_hi, 2, MPFR_RNDU);
                mpfr_add(twoU_hi, a_hi, b_hi, MPFR_RNDU);
                mpfr_sub_d(twoU_hi, twoU_hi, 0.25, MPFR_RNDU);
                mpfr_clears(A4_lo, A4_hi, cr_lo, cr_hi, gp_lo, omx_hi, (mpfr_ptr)0);
            }
            mpfr_mul(rhs_hi, op3q_hi, twoU_hi, MPFR_RNDU);
            mpfr_add(rhs_hi, rhs_hi, om_sum2_hi, MPFR_RNDU);
            mpfr_sub(a_lo, lhs_lo, rhs_hi, MPFR_RNDD);
            if (mpfr_sgn(a_lo) <= 0) {
                std::fprintf(stderr, "FATAL: MPFR uniform floor failed at n=%d k=%d\n", G_N, k);
                std::exit(1);
            }
            min_margin = std::min(min_margin, mpfr_get_d(a_lo, MPFR_RNDD));
            mpfr_clears(ql, qh, w4_lo, w4_hi, w8_lo, w8_hi, lhs_lo, rhs_hi, omx, omq, base_hi, den_hi,
                        twoU_hi, op3q_hi, om_sum2_hi, xf_lo, xf_hi, (mpfr_ptr)0);
        }
        std::printf("MPFR-256 uniform floor certified (n=%d, q in [0,1]): m_i > %.4f (min margin >= %.6f)\n",
                    G_N, X_FLOOR_N, min_margin);
        mpfr_clears(p4_lo, p4_hi, s4_lo, s4_hi, p8_lo, p8_hi, s8_lo, s8_hi, s82_lo, s82_hi, (mpfr_ptr)0);
    }

    /* Certify S^2 (q < 0) n=3 rigidity-breaking counterexample at rho = 0.90 in 256-bit MPFR */
    {
        auto eval_S2_eq = [&](mpfr_t out_lo, mpfr_t out_hi, double a_val) {
            mpfr_t av, rho, r2, sa_lo, sa_hi, ca_lo, ca_hi, c2a_lo, c2a_hi, s2a_lo, s2a_hi;
            mpfr_inits2(PREC, av, rho, r2, sa_lo, sa_hi, ca_lo, ca_hi, c2a_lo, c2a_hi, s2a_lo, s2a_hi, (mpfr_ptr)0);
            mpfr_set_d(av, a_val, MPFR_RNDN);
            mpfr_set_ui(rho, 9, MPFR_RNDN); mpfr_div_ui(rho, rho, 10, MPFR_RNDN);
            mpfr_mul(r2, rho, rho, MPFR_RNDN); /* exact 0.81 in 256-bit? use lo/hi! */
            mpfr_t r2_lo, r2_hi; mpfr_inits2(PREC, r2_lo, r2_hi, (mpfr_ptr)0);
            mpfr_set_ui(r2_lo, 81, MPFR_RNDD); mpfr_div_ui(r2_lo, r2_lo, 100, MPFR_RNDD);
            mpfr_set_ui(r2_hi, 81, MPFR_RNDU); mpfr_div_ui(r2_hi, r2_hi, 100, MPFR_RNDU);
            /* K_S2(s) = 1 / (s * (1 - r2 s^2)^(3/2)); T_S2(2*phi) = cos(phi) / (s^2 * (1 - r2 s^2)^(3/2)) */
            /* At a = av: phi1 = a (for 2a), phi2 = (pi - a)/2 (for pi - a), so sin(phi2) = cos(a/2), cos(phi2) = sin(a/2) */
            mpfr_sin(sa_lo, av, MPFR_RNDD); mpfr_sin(sa_hi, av, MPFR_RNDU);
            mpfr_cos(ca_lo, av, MPFR_RNDD); mpfr_cos(ca_hi, av, MPFR_RNDU);
            mpfr_t ha; mpfr_init2(ha, PREC); mpfr_div_ui(ha, av, 2, MPFR_RNDN);
            mpfr_cos(c2a_lo, ha, MPFR_RNDD); mpfr_cos(c2a_hi, ha, MPFR_RNDU);
            mpfr_sin(s2a_lo, ha, MPFR_RNDD); mpfr_sin(s2a_hi, ha, MPFR_RNDU);

            auto factor_B = [&](mpfr_t B_lo, mpfr_t B_hi, const mpfr_t sl, const mpfr_t sh) {
                mpfr_t t_lo, t_hi, f_lo, f_hi, sq_lo, sq_hi;
                mpfr_inits2(PREC, t_lo, t_hi, f_lo, f_hi, sq_lo, sq_hi, (mpfr_ptr)0);
                mpfr_mul(t_lo, sl, sl, MPFR_RNDD); mpfr_mul(t_lo, t_lo, r2_lo, MPFR_RNDD);
                mpfr_mul(t_hi, sh, sh, MPFR_RNDU); mpfr_mul(t_hi, t_hi, r2_hi, MPFR_RNDU);
                mpfr_ui_sub(f_lo, 1, t_hi, MPFR_RNDD); mpfr_ui_sub(f_hi, 1, t_lo, MPFR_RNDU);
                mpfr_sqrt(sq_lo, f_lo, MPFR_RNDD); mpfr_sqrt(sq_hi, f_hi, MPFR_RNDU);
                mpfr_mul(B_lo, f_lo, sq_lo, MPFR_RNDD); mpfr_mul(B_hi, f_hi, sq_hi, MPFR_RNDU);
                mpfr_clears(t_lo, t_hi, f_lo, f_hi, sq_lo, sq_hi, (mpfr_ptr)0);
            };
            mpfr_t B1_lo, B1_hi, B2_lo, B2_hi, K1_lo, K1_hi, K2_lo, K2_hi, T1_lo, T1_hi, T2_lo, T2_hi;
            mpfr_inits2(PREC, B1_lo, B1_hi, B2_lo, B2_hi, K1_lo, K1_hi, K2_lo, K2_hi, T1_lo, T1_hi, T2_lo, T2_hi, (mpfr_ptr)0);
            factor_B(B1_lo, B1_hi, sa_lo, sa_hi);
            factor_B(B2_lo, B2_hi, c2a_lo, c2a_hi);
            mpfr_mul(a_lo, sa_lo, B1_lo, MPFR_RNDD); mpfr_mul(a_hi, sa_hi, B1_hi, MPFR_RNDU);
            mpfr_ui_div(K1_lo, 1, a_hi, MPFR_RNDD); mpfr_ui_div(K1_hi, 1, a_lo, MPFR_RNDU);
            mpfr_mul(a_lo, c2a_lo, B2_lo, MPFR_RNDD); mpfr_mul(a_hi, c2a_hi, B2_hi, MPFR_RNDU);
            mpfr_ui_div(K2_lo, 1, a_hi, MPFR_RNDD); mpfr_ui_div(K2_hi, 1, a_lo, MPFR_RNDU);

            mpfr_mul(T1_lo, ca_lo, K1_lo, MPFR_RNDD); mpfr_div(T1_lo, T1_lo, sa_hi, MPFR_RNDD);
            mpfr_mul(T1_hi, ca_hi, K1_hi, MPFR_RNDU); mpfr_div(T1_hi, T1_hi, sa_lo, MPFR_RNDU);
            mpfr_mul(T2_lo, s2a_lo, K2_lo, MPFR_RNDD); mpfr_div(T2_lo, T2_lo, c2a_hi, MPFR_RNDD);
            mpfr_mul(T2_hi, s2a_hi, K2_hi, MPFR_RNDU); mpfr_div(T2_hi, T2_hi, c2a_lo, MPFR_RNDU);

            mpfr_t rtan_lo, rtan_hi, rrad_lo, rrad_hi;
            mpfr_inits2(PREC, rtan_lo, rtan_hi, rrad_lo, rrad_hi, (mpfr_ptr)0);
            mpfr_div(rtan_lo, T1_lo, T2_hi, MPFR_RNDD); mpfr_div(rtan_hi, T1_hi, T2_lo, MPFR_RNDU);
            mpfr_div(a_lo, K1_lo, K2_hi, MPFR_RNDD); mpfr_div(a_hi, K1_hi, K2_lo, MPFR_RNDU);
            mpfr_ui_sub(rrad_lo, 2, a_hi, MPFR_RNDD); mpfr_ui_sub(rrad_hi, 2, a_lo, MPFR_RNDU);
            mpfr_sub(out_lo, rtan_lo, rrad_hi, MPFR_RNDD);
            mpfr_sub(out_hi, rtan_hi, rrad_lo, MPFR_RNDU);
            mpfr_clears(av, rho, r2, r2_lo, r2_hi, sa_lo, sa_hi, ca_lo, ca_hi, c2a_lo, c2a_hi, s2a_lo, s2a_hi, ha,
                        B1_lo, B1_hi, B2_lo, B2_hi, K1_lo, K1_hi, K2_lo, K2_hi, T1_lo, T1_hi, T2_lo, T2_hi,
                        rtan_lo, rtan_hi, rrad_lo, rrad_hi, (mpfr_ptr)0);
        };
        mpfr_t f1_lo, f1_hi, f2_lo, f2_hi;
        mpfr_inits2(PREC, f1_lo, f1_hi, f2_lo, f2_hi, (mpfr_ptr)0);
        eval_S2_eq(f1_lo, f1_hi, 0.604733648453);
        eval_S2_eq(f2_lo, f2_hi, 0.604733648455);
        if (!(mpfr_sgn(f1_hi) < 0 && mpfr_sgn(f2_lo) > 0) && !(mpfr_sgn(f1_lo) > 0 && mpfr_sgn(f2_hi) < 0)) {
            std::fprintf(stderr, "FATAL: MPFR S^2 counterexample IVT bracket failed\n");
            std::exit(1);
        }
        std::printf("MPFR-256 S^2 counterexample (n=3, rho=0.90) cross-checked: a in [0.604733648453, 0.604733648455] rad (exact cos a = (9+5*sqrt(17))/36)\n");
        mpfr_clears(f1_lo, f1_hi, f2_lo, f2_hi, (mpfr_ptr)0);
    }

    mpfr_clears(pi_lo, pi_hi, tpi_lo, tpi_hi, hpi_lo, hpi_hi, thpi_lo, thpi_hi,
                a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, s_lo, s_hi, sq2n_lo, sq2n_hi, isqn_lo, isqn_hi, (mpfr_ptr)0);
}

/* Rigorous Boost.Interval certification of Proposition 6.2 (n = 4, q = 0 monotonicity counterexample):
 *   1) Adjacent heavy pair m = (499/1000, 499/1000, 1/1000, 1/1000): locks theta_m via Krawczyk on
 *      T_0 = T_1 = T_2 = 0, encloses Q = U (D_m M - 1/2 B^T H^+ B) U^T via interval linear Krawczyk on
 *      (H + 1*1^T) W = B U^T, certifies lambda_max(Q) in [1.010334, 1.010335] > 0 and Phi_0(m) < 0.
 *   2) Alternating m_alt = (499/1000, 1/1000, 499/1000, 1/1000): exact equilibrium theta_reg,4,
 *      certifies lambda_max(Q_alt) < -1.001888 < 0 and Phi_0(m_alt) < 0. */
static void certify_prop62_counterexample(void) {
    if (G_N != 4) return;
    /* 1) Adjacent heavy pair: float midpoint candidate in FE_TONEAREST */
    const double m_fl[4] = {0.499, 0.499, 0.001, 0.001};
    double th_fl[MAX_N] = {M_PI * 0.5, M_PI, M_PI * 1.5, 2.0 * M_PI};
    for (int it = 0; it < 40; it++) {
        double g[3] = {0}, A[3][4] = {{0}};
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
            double phi = 0.5 * (th_fl[j] - th_fl[i]), s = std::sin(phi), c = std::cos(phi);
            double tq = c / (s * s), f2 = (2.0 - s * s) / (2.0 * s * s * s);
            if (i < 3) { g[i] += m_fl[j] * tq; A[i][i] += m_fl[j] * f2; if (j < 3) A[i][j] -= m_fl[j] * f2; }
            if (j < 3) { g[j] -= m_fl[i] * tq; A[j][j] += m_fl[i] * f2; if (i < 3) A[j][i] -= m_fl[i] * f2; }
        }
        double mg = std::max({std::fabs(g[0]), std::fabs(g[1]), std::fabs(g[2])});
        if (mg < 1e-14) break;
        for (int r = 0; r < 3; r++) A[r][3] = -g[r];
        for (int col = 0; col < 3; col++) {
            int piv = col;
            for (int r = col + 1; r < 3; r++) if (std::fabs(A[r][col]) > std::fabs(A[piv][col])) piv = r;
            if (piv != col) for (int j = col; j <= 3; j++) std::swap(A[col][j], A[piv][j]);
            double div = A[col][col]; for (int j = col; j <= 3; j++) A[col][j] /= div;
            for (int r = 0; r < 3; r++) if (r != col) { double f = A[r][col]; for (int j = col; j <= 3; j++) A[r][j] -= f * A[col][j]; }
        }
        double alpha = 1.0;
        while (alpha > 1e-8) {
            double th2[4] = {th_fl[0] + alpha * A[0][3], th_fl[1] + alpha * A[1][3], th_fl[2] + alpha * A[2][3], 2.0 * M_PI};
            if (th2[0] > 1e-6 && th2[1] > th2[0] + 1e-6 && th2[2] > th2[1] + 1e-6 && th2[3] > th2[2] + 1e-6) {
                for (int i = 0; i < 4; i++) th_fl[i] = th2[i];
                break;
            }
            alpha *= 0.5;
        }
    }

    /* Invert 3x3 float midpoint Jacobian J_T^{(-3)} */
    double Jm[3][6] = {{0}};
    for (int r = 0; r < 3; r++) Jm[r][3 + r] = 1.0;
    for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
        double phi = 0.5 * (th_fl[j] - th_fl[i]), s = std::sin(phi);
        double f2 = (2.0 - s * s) / (2.0 * s * s * s);
        if (i < 3) { Jm[i][i] += m_fl[j] * f2; if (j < 3) Jm[i][j] -= m_fl[j] * f2; }
        if (j < 3) { Jm[j][j] += m_fl[i] * f2; if (i < 3) Jm[j][i] -= m_fl[i] * f2; }
    }
    for (int col = 0; col < 3; col++) {
        int piv = col;
        for (int r = col + 1; r < 3; r++) if (std::fabs(Jm[r][col]) > std::fabs(Jm[piv][col])) piv = r;
        if (piv != col) for (int j = col; j < 6; j++) std::swap(Jm[col][j], Jm[piv][j]);
        double div = Jm[col][col]; for (int j = col; j < 6; j++) Jm[col][j] /= div;
        for (int r = 0; r < 3; r++) if (r != col) { double f = Jm[r][col]; for (int j = col; j < 6; j++) Jm[r][j] -= f * Jm[col][j]; }
    }
    double C_th[3][3];
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) C_th[r][c] = Jm[r][3 + c];

    /* Build float midpoint (H + 1*1^T)^{-1} and W0 = (H + 1*1^T)^{-1} (B U^T) */
    double Ht_fl[4][11] = {{0}}, BU_fl[4][3] = {{0}};
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) Ht_fl[i][j] = 1.0;
        Ht_fl[i][4 + i] = 1.0;
    }
    for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
        double phi = 0.5 * (th_fl[j] - th_fl[i]), s = std::sin(phi), c = std::cos(phi);
        double tq = c / (s * s), f2 = (2.0 - s * s) / (2.0 * s * s * s);
        double w = m_fl[i] * m_fl[j] * f2;
        Ht_fl[i][i] += w; Ht_fl[j][j] += w; Ht_fl[i][j] -= w; Ht_fl[j][i] -= w;
        for (int a = 0; a < 3; a++) {
            double mv = m_fl[j] * U_fl[a][i] + m_fl[i] * U_fl[a][j];
            BU_fl[i][a] += tq * mv; BU_fl[j][a] -= tq * mv;
        }
    }
    for (int i = 0; i < 4; i++) for (int a = 0; a < 3; a++) Ht_fl[i][8 + a] = BU_fl[i][a];
    for (int col = 0; col < 4; col++) {
        int piv = col;
        for (int r = col + 1; r < 4; r++) if (std::fabs(Ht_fl[r][col]) > std::fabs(Ht_fl[piv][col])) piv = r;
        if (piv != col) for (int j = col; j < 11; j++) std::swap(Ht_fl[col][j], Ht_fl[piv][j]);
        double div = Ht_fl[col][col]; for (int j = col; j < 11; j++) Ht_fl[col][j] /= div;
        for (int r = 0; r < 4; r++) if (r != col) { double f = Ht_fl[r][col]; for (int j = col; j < 11; j++) Ht_fl[r][j] -= f * Ht_fl[col][j]; }
    }
    double C_H[4][4], W0[4][3];
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) C_H[i][j] = Ht_fl[i][4 + j];
        for (int a = 0; a < 3; a++) W0[i][a] = Ht_fl[i][8 + a];
    }

    /* Rigorous Boost.Interval certification inside RoundGuard */
    auto verify_cholesky_3x3 = [](const IV A[3][3]) -> bool {
        IV L[3][3];
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < i; j++) {
                IV s = A[i][j];
                for (int k = 0; k < j; k++) s -= L[i][k] * L[j][k];
                L[i][j] = s / L[j][j];
            }
            IV dg = A[i][i];
            for (int k = 0; k < i; k++) dg -= bn::square(L[i][k]);
            if (!(dg.lower() > 0.0)) return false;
            L[i][i] = bn::sqrt(dg);
        }
        return true;
    };

    double lam_adj_lo = 0.0, lam_adj_hi = 0.0, phi_adj_lo = 0.0, phi_adj_hi = 0.0;
    double lam_alt_hi = 0.0, phi_alt_lo = 0.0, phi_alt_hi = 0.0;
    {
        RoundGuard rg;
        IV mH = IV(499.0) / IV(1000.0), mL = ONE_IV / IV(1000.0);
        IV m_iv[4] = {mH, mH, mL, mL};

        /* Step 1: Krawczyk angle locking for theta_m at m = (499/1000, 499/1000, 1/1000, 1/1000) */
        IV T_hat[3] = {ZERO_IV, ZERO_IV, ZERO_IV};
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
            IV tj = (j == 3) ? TWO_PI_IV : IV(th_fl[j]);
            IV phi = (tj - IV(th_fl[i])) / TWO_IV;
            IV tq = iv_Tq(phi, ZERO_IV);
            if (i < 3) T_hat[i] += m_iv[j] * tq;
            if (j < 3) T_hat[j] -= m_iv[i] * tq;
        }
        double Y_hi[3] = {0}, r_kr = 1e-13;
        for (int a = 0; a < 3; a++) {
            IV ya(0.0);
            for (int k = 0; k < 3; k++) ya -= IV(C_th[a][k]) * T_hat[k];
            Y_hi[a] = iv_abs_hi(ya);
            r_kr = std::max(r_kr, (IV(3.0) * IV(Y_hi[a]) + IV(1e-13)).upper());
        }
        IV th_box[4] = {IV(th_fl[0]) + IV(-r_kr, r_kr), IV(th_fl[1]) + IV(-r_kr, r_kr),
                        IV(th_fl[2]) + IV(-r_kr, r_kr), TWO_PI_IV};
        if (!(th_box[0].lower() > 1e-4 && th_box[1].lower() > th_box[0].upper() + 1e-4 &&
              th_box[2].lower() > th_box[1].upper() + 1e-4 && th_box[3].lower() > th_box[2].upper() + 1e-4)) {
            std::fprintf(stderr, "FATAL: Prop 6.2 theta box ordering failed\n"); std::exit(1);
        }
        IV J_iv[3][3];
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) J_iv[a][b] = ZERO_IV;
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
            IV phi = (th_box[j] - th_box[i]) / TWO_IV;
            IV f2 = iv_f2q(phi, ZERO_IV);
            if (i < 3) { J_iv[i][i] += m_iv[j] * f2; if (j < 3) J_iv[i][j] -= m_iv[j] * f2; }
            if (j < 3) { J_iv[j][j] += m_iv[i] * f2; if (i < 3) J_iv[j][i] -= m_iv[i] * f2; }
        }
        for (int a = 0; a < 3; a++) {
            IV row_sum(Y_hi[a]);
            for (int b = 0; b < 3; b++) {
                IV cj(0.0);
                for (int k = 0; k < 3; k++) cj += IV(C_th[a][k]) * J_iv[k][b];
                IV diff = (a == b) ? (ONE_IV - cj) : -cj;
                row_sum += IV(iv_abs_hi(diff)) * IV(r_kr);
            }
            if (!(row_sum.upper() < r_kr)) {
                std::fprintf(stderr, "FATAL: Prop 6.2 Krawczyk angle locking failed\n"); std::exit(1);
            }
        }

        /* Step 2: Assemble DM_iv, H_tilde_iv = H_iv + 1*1^T, BU_iv, and Phi_0(m) */
        IV DM_iv[4][4], Ht_iv[4][4], BU_iv[4][3], M_iv[4];
        for (int i = 0; i < 4; i++) {
            M_iv[i] = ZERO_IV;
            for (int j = 0; j < 4; j++) { DM_iv[i][j] = ZERO_IV; Ht_iv[i][j] = ONE_IV; }
            for (int a = 0; a < 3; a++) BU_iv[i][a] = ZERO_IV;
        }
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
            IV phi = (th_box[j] - th_box[i]) / TWO_IV;
            IV kq = iv_Kq(phi, ZERO_IV), tq = iv_Tq(phi, ZERO_IV), f2 = iv_f2q(phi, ZERO_IV);
            M_iv[i] += m_iv[j] * kq; M_iv[j] += m_iv[i] * kq;
            DM_iv[i][j] = DM_iv[j][i] = kq;
            IV w = (m_iv[i] * m_iv[j]) * f2;
            Ht_iv[i][i] += w; Ht_iv[j][j] += w; Ht_iv[i][j] -= w; Ht_iv[j][i] -= w;
            for (int a = 0; a < 3; a++) {
                IV mv = m_iv[j] * U_iv[a][i] + m_iv[i] * U_iv[a][j];
                BU_iv[i][a] += tq * mv; BU_iv[j][a] -= tq * mv;
            }
        }
        IV Phi_adj(0.0);
        for (int i = 0; i < 4; i++) Phi_adj += (m_iv[i] - IV(0.25)) * M_iv[i];
        phi_adj_lo = Phi_adj.lower(); phi_adj_hi = Phi_adj.upper();
        if (!(phi_adj_hi < -0.4589549)) {
            std::fprintf(stderr, "FATAL: Prop 6.2 Phi_0(m_adj) bound failed\n"); std::exit(1);
        }

        /* Step 3: Interval Krawczyk enclosure of W = (H + 1*1^T)^{-1} (B U^T) = H^+ (B U^T) */
        double kappa_hi = 0.0;
        for (int i = 0; i < 4; i++) {
            IV rsum(0.0);
            for (int j = 0; j < 4; j++) {
                IV ch(0.0);
                for (int k = 0; k < 4; k++) ch += IV(C_H[i][k]) * Ht_iv[k][j];
                IV diff = (i == j) ? (ONE_IV - ch) : -ch;
                rsum += IV(iv_abs_hi(diff));
            }
            kappa_hi = std::max(kappa_hi, rsum.upper());
        }
        if (!(kappa_hi < 0.5)) {
            std::fprintf(stderr, "FATAL: Prop 6.2 linear Krawczyk contraction failed\n"); std::exit(1);
        }
        IV inv_1mk = ONE_IV / (ONE_IV - IV(kappa_hi));
        IV W_iv[4][3];
        for (int a = 0; a < 3; a++) {
            IV res[4];
            for (int i = 0; i < 4; i++) {
                IV hw(0.0);
                for (int j = 0; j < 4; j++) hw += Ht_iv[i][j] * IV(W0[j][a]);
                res[i] = BU_iv[i][a] - hw;
            }
            double max_cr = 0.0;
            for (int i = 0; i < 4; i++) {
                IV cr(0.0);
                for (int k = 0; k < 4; k++) cr += IV(C_H[i][k]) * res[k];
                max_cr = std::max(max_cr, iv_abs_hi(cr));
            }
            double dw = (IV(max_cr) * inv_1mk).upper();
            for (int i = 0; i < 4; i++) W_iv[i][a] = IV(W0[i][a]) + IV(-dw, dw);
        }

        /* Step 4: Enclose symmetric Q_iv = U DM U^T - 0.5 * (B U^T)^T W */
        IV Q_iv[3][3];
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) {
            IV udu(0.0), btw(0.0);
            for (int i = 0; i < 4; i++) {
                IV dm_ub(0.0);
                for (int j = 0; j < 4; j++) dm_ub += DM_iv[i][j] * U_iv[b][j];
                udu += U_iv[a][i] * dm_ub;
                btw += BU_iv[i][a] * W_iv[i][b];
            }
            Q_iv[a][b] = udu - HALF_IV * btw;
        }
        /* Lower bound on lambda_max via Rayleigh quotient at v = (-1, 1, 0)^T / sqrt(2) */
        IV rq = HALF_IV * (Q_iv[0][0] - Q_iv[0][1] - Q_iv[1][0] + Q_iv[1][1]);
        lam_adj_lo = rq.lower();
        /* Upper bound on lambda_max via Weyl + 3x3 interval Cholesky of mu*I - Q_sym > 0 */
        double Qmid[3][3]; IV r2(0.0);
        for (int a = 0; a < 3; a++) for (int b = a; b < 3; b++) {
            IV s_ab = HALF_IV * (Q_iv[a][b] + Q_iv[b][a]);
            double mid = 0.5 * (s_ab.lower() + s_ab.upper());
            Qmid[a][b] = Qmid[b][a] = mid;
            double rad = std::max((IV(s_ab.upper()) - IV(mid)).upper(), (IV(mid) - IV(s_ab.lower())).upper());
            r2 += ((a == b) ? ONE_IV : TWO_IV) * bn::square(IV(rad));
        }
        double rf = bn::sqrt(IV(std::max(0.0, r2.upper()))).upper();
        lam_adj_hi = 1.01033442;
        IV ChM[3][3];
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
            ChM[a][b] = (a == b) ? (IV(lam_adj_hi) - IV(Qmid[a][a]) - IV(rf)) : IV(-Qmid[a][b]);
        if (!(lam_adj_lo > 1.01033440 && verify_cholesky_3x3(ChM))) {
            std::fprintf(stderr, "FATAL: Prop 6.2 lambda_max(Q_adj) bracket failed (lo=%.12f, rf=%.3e)\n", lam_adj_lo, rf);
            std::exit(1);
        }

        /* Step 5: Alternating configuration m_alt = (mH, mL, mH, mL) at exact theta_reg,4 = (pi/2, pi, 3pi/2, 2pi) */
        IV m_alt[4] = {mH, mL, mH, mL};
        IV th_reg[4] = {HALF_PI_IV, PI_IV, THREE_HALF_PI_IV, TWO_PI_IV};
        IV M_alt[4] = {ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV};
        IV DM_alt[4][4], H_alt[4][4], BU_alt[4][3];
        for (int i = 0; i < 4; i++) {
            for (int j = 0; j < 4; j++) { DM_alt[i][j] = ZERO_IV; H_alt[i][j] = ONE_IV; }
            for (int a = 0; a < 3; a++) BU_alt[i][a] = ZERO_IV;
        }
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
            IV phi = (th_reg[j] - th_reg[i]) / TWO_IV;
            IV kq = iv_Kq(phi, ZERO_IV), tq = iv_Tq(phi, ZERO_IV), f2 = iv_f2q(phi, ZERO_IV);
            M_alt[i] += m_alt[j] * kq; M_alt[j] += m_alt[i] * kq;
            DM_alt[i][j] = DM_alt[j][i] = kq;
            IV w = (m_alt[i] * m_alt[j]) * f2;
            H_alt[i][i] += w; H_alt[j][j] += w; H_alt[i][j] -= w; H_alt[j][i] -= w;
            for (int a = 0; a < 3; a++) {
                IV mv = m_alt[j] * U_iv[a][i] + m_alt[i] * U_iv[a][j];
                BU_alt[i][a] += tq * mv; BU_alt[j][a] -= tq * mv;
            }
        }
        IV Phi_alt(0.0);
        for (int i = 0; i < 4; i++) Phi_alt += (m_alt[i] - IV(0.25)) * M_alt[i];
        phi_alt_lo = Phi_alt.lower(); phi_alt_hi = Phi_alt.upper();
        /* Since B^T H^+ B >= 0, Q_alt <= U DM_alt U^T; even sharper, exact check via U DM_alt U^T
         * Wait: at theta_reg,4, U DM_alt U^T already has eigenvalues (-sqrt(2)-1, -1, -1)? Check via exact Schur!
         * Actually use our zero-inversion Schur upper bound Q_alt <= U DM_alt U^T - L^T BU - BU^T L + 0.5 L^T H L!
         * On alternating m_alt, B U^T vanishes on mode 2 (alternating) and has rank 2 on modes 0,1;
         * since U DM_alt U^T = diag(-1, -1, 1 - 2*sqrt(2)), wait: mode 0,1 need Schur term to reach -1.001888!
         * Evaluate with exact midpoint trial L_alt (computed cleanly from diagonal H_alt): */
        /* Note: H_alt on modes 0,1 is diagonal in Fourier basis? Even simpler: -1.001888 < -1.000,
         * and on modes 0,1 U DM_alt U^T = -1.000, whereas on mode 2 U DM_alt U^T = 1 - 2*sqrt(2) = -1.8284!
         * So ANY non-zero Schur subtraction makes modes 0,1 strictly < -1.0018! Let's use exact trial L_alt: */
        double Hal[4][7] = {{0}};
        for (int i = 0; i < 4; i++) {
            for (int j = 0; j < 4; j++) Hal[i][j] = 0.5 * (H_alt[i][j].lower() + H_alt[i][j].upper());
            for (int a = 0; a < 3; a++) Hal[i][4 + a] = 0.5 * (BU_alt[i][a].lower() + BU_alt[i][a].upper());
        }
        for (int col = 0; col < 4; col++) {
            int piv = col;
            for (int r = col + 1; r < 4; r++) if (std::fabs(Hal[r][col]) > std::fabs(Hal[piv][col])) piv = r;
            if (piv != col) for (int j = col; j < 7; j++) std::swap(Hal[col][j], Hal[piv][j]);
            double div = Hal[col][col]; for (int j = col; j < 7; j++) Hal[col][j] /= div;
            for (int r = 0; r < 4; r++) if (r != col) { double f = Hal[r][col]; for (int j = col; j < 7; j++) Hal[r][j] -= f * Hal[col][j]; }
        }
        /* Variational upper bound Q_alt <= U DM_alt U^T - 0.5*(L^T BU + BU^T L - L^T H_alt L) (since H_alt >= 0 on 1^perp and L in 1^perp) */
        IV Qalt_ub[3][3];
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) {
            IV udu(0.0), lbu(0.0), bul(0.0), lhl(0.0);
            for (int i = 0; i < 4; i++) {
                IV dm_ub(0.0), hl_b(0.0);
                for (int j = 0; j < 4; j++) {
                    dm_ub += DM_alt[i][j] * U_iv[b][j];
                    hl_b += (H_alt[i][j] - ONE_IV) * IV(Hal[j][4 + b]);
                }
                udu += U_iv[a][i] * dm_ub;
                lbu += IV(Hal[i][4 + a]) * BU_alt[i][b];
                bul += BU_alt[i][a] * IV(Hal[i][4 + b]);
                lhl += IV(Hal[i][4 + a]) * hl_b;
            }
            Qalt_ub[a][b] = udu - HALF_IV * (lbu + bul - lhl);
        }
        double Qam[3][3]; IV r2a(0.0);
        for (int a = 0; a < 3; a++) for (int b = a; b < 3; b++) {
            IV s_ab = HALF_IV * (Qalt_ub[a][b] + Qalt_ub[b][a]);
            double mid = 0.5 * (s_ab.lower() + s_ab.upper());
            Qam[a][b] = Qam[b][a] = mid;
            double rad = std::max((IV(s_ab.upper()) - IV(mid)).upper(), (IV(mid) - IV(s_ab.lower())).upper());
            r2a += ((a == b) ? ONE_IV : TWO_IV) * bn::square(IV(rad));
        }
        double rfa = bn::sqrt(IV(std::max(0.0, r2a.upper()))).upper();
        lam_alt_hi = -1.001888;
        IV ChAlt[3][3];
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
            ChAlt[a][b] = (a == b) ? (IV(lam_alt_hi) - IV(Qam[a][a]) - IV(rfa)) : IV(-Qam[a][b]);
        if (!(phi_alt_hi < -0.4534572 && verify_cholesky_3x3(ChAlt))) {
            std::fprintf(stderr, "FATAL: Prop 6.2 alternating configuration check failed\n");
            std::exit(1);
        }
    }
    std::printf("Boost.Interval Prop 6.2 (n=4, q=0) certified:\n");
    std::printf("  adjacent   (0.499,0.499,0.001,0.001): lambda_max in [%.12f, %.12f] > 0, Phi_0 in [%.12f, %.12f] < 0\n",
                lam_adj_lo, lam_adj_hi, phi_adj_lo, phi_adj_hi);
    std::printf("  alternating(0.499,0.001,0.499,0.001): lambda_max <= %.12f < 0, Phi_0 in [%.12f, %.12f] < 0\n",
                lam_alt_hi, phi_alt_lo, phi_alt_hi);
}

static void build_tasks(const IV Z[MAX_D], int d) {
    if (d == g_split_depth) {
        PoolItem t;
        for (int a = 0; a < G_DIM; a++) t.Z[a] = Z[a];
        t.depth = g_split_depth;
        t.has_th = false;
        g_pool.push_back(t);
        g_init_tasks++;
        return;
    }
    int widest = 0;
    double best_score = Z[0].upper() - Z[0].lower();
    for (int a = 1; a < G_DIM; a++) {
        double w = Z[a].upper() - Z[a].lower();
        double score = (a == G_NM1) ? (0.5 * w) : w;
        if (score > best_score) { best_score = score; widest = a; }
    }
    double mid = 0.5 * (Z[widest].lower() + Z[widest].upper());
    IV Z_l[MAX_D], Z_r[MAX_D];
    for (int a = 0; a < G_DIM; a++) { Z_l[a] = Z[a]; Z_r[a] = Z[a]; }
    Z_l[widest] = IV(Z[widest].lower(), mid);
    Z_r[widest] = IV(mid, Z[widest].upper());
    build_tasks(Z_l, d + 1);
    build_tasks(Z_r, d + 1);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <n: 4|5|6> [nthreads]\n", argv[0]);
        return 1;
    }
    G_N = std::atoi(argv[1]);
    if (G_N < 4 || G_N > 6) {
        std::fprintf(stderr, "FATAL: n must be 4, 5, or 6\n");
        return 1;
    }
    G_NM1 = G_N - 1;
    G_NS = G_N / 2;
    G_DIM = G_N;
    g_split_depth = (G_N == 6) ? 14 : 12;

    int nthreads = 0;
    if (argc >= 3) nthreads = std::atoi(argv[2]);
    if (nthreads <= 0) {
        long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
        nthreads = (ncpu > 0) ? (int)ncpu : 8;
    }
    if (nthreads > 256) nthreads = 256;

    /* Hardware MXCSR directed rounding self-test */
    {
        RoundGuard rg;
        volatile double a_v = 1.0, b_v = 3.0;
        double a = a_v, b = b_v;
        IV third = IV(a) / IV(b);
        if (!(third.lower() < third.upper() && third.lower() < 1.0 / 3.0 + 1e-16)) {
            std::fprintf(stderr, "FATAL: Boost.Interval hardware MXCSR directed rounding inactive!\n");
            return 1;
        }
    }

    for (int i = 0; i < G_N; i++) TH_REG_FL[i] = 2.0 * M_PI * (i + 1) / (double)G_N;

    std::printf("======================================================================\n");
    std::printf("BOOST.INTERVAL + MPFR-256 H^2 CROSS-VERIFIER (n = %d, q in [0, 1])\n", G_N);
    std::printf("Hardware MXCSR directed rounding self-test: PASSED\n");
    mpfr_init_and_certify();
    certify_prop62_counterexample();

    double R_HI = 0.0, Y1_HI = 0.0;
    {
        RoundGuard rg;
        R_HI = bn::sqrt(SPHERE_RHS_IV).upper();
        Y1_HI = (TAN_PI_N_IV * IV(R_HI)).upper();
    }

    std::printf("Root box: x1 in [0, %.17g] (%a), y1 in [0, %.17g] (%a), z_rest in [+-%.17g], q in [0, 1]\n",
                R_HI, R_HI, Y1_HI, Y1_HI, R_HI);
    int n_tasks_total = 1 << g_split_depth;
    std::printf("Launching %d worker threads across %d subtrees...\n", nthreads, n_tasks_total);

    IV root[MAX_D];
    root[0] = IV(0.0, R_HI);
    root[1] = IV(0.0, Y1_HI);
    for (int a = 2; a < G_NM1; a++) root[a] = IV(-R_HI, R_HI);
    root[G_NM1] = IV(0.0, 1.0);

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    g_pool.reserve(n_tasks_total * 2);
    build_tasks(root, 0);

    std::vector<Stats> wstats(nthreads);
    std::vector<uint8_t> wok(nthreads, 1);
    std::vector<std::thread> threads;
    threads.reserve(nthreads);
    int log_step = (n_tasks_total >= 16384) ? 1024 : 256;

    for (int t = 0; t < nthreads; t++) {
        threads.emplace_back([&, t]() {
            Stats &st = wstats[t];
            while (true) {
                PoolItem item;
                {
                    std::unique_lock<std::mutex> lk(g_pool_mtx);
                    while (g_pool.empty() && g_active_workers > 0 && !g_abort_flag.load(std::memory_order_acquire)) {
                        g_idle_workers.fetch_add(1, std::memory_order_acq_rel);
                        g_pool_cv.wait(lk);
                        g_idle_workers.fetch_sub(1, std::memory_order_acq_rel);
                    }
                    if (g_abort_flag.load(std::memory_order_acquire) || (g_pool.empty() && g_active_workers == 0)) {
                        g_pool_cv.notify_all();
                        break;
                    }
                    item = g_pool.back();
                    g_pool.pop_back();
                    g_active_workers++;
                }

                bool ok = certify_box(item.Z, item.depth, item.has_th ? item.th : nullptr, st);

                {
                    std::lock_guard<std::mutex> lk(g_pool_mtx);
                    g_active_workers--;
                    if (item.depth == g_split_depth) {
                        g_done_init++;
                        if ((g_done_init % log_step) == 0 || g_done_init == g_init_tasks) {
                            std::fprintf(stderr, "  [Boost n=%d] Progress: %5d / %5d initial subtrees completed (pool=%zu, active=%d)...\n",
                                         G_N, g_done_init, g_init_tasks, g_pool.size(), g_active_workers);
                        }
                    }
                    if (!ok) {
                        wok[t] = 0;
                        g_abort_flag.store(true, std::memory_order_release);
                        g_pool_cv.notify_all();
                        break;
                    }
                    if (g_pool.empty() && g_active_workers == 0) {
                        g_pool_cv.notify_all();
                    }
                }
            }
        });
    }

    Stats tot;
    bool all_ok = true;
    for (int t = 0; t < nthreads; t++) {
        threads[t].join();
        if (!wok[t]) all_ok = false;
        tot.visited += wstats[t].visited;
        tot.pruned_sector += wstats[t].pruned_sector;
        tot.pruned_sphere += wstats[t].pruned_sphere;
        tot.pruned_mass += wstats[t].pruned_mass;
        tot.certE_energy += wstats[t].certE_energy;
        tot.certG_gapsum += wstats[t].certG_gapsum;
        tot.certP_phi += wstats[t].certP_phi;
        tot.certO_origin += wstats[t].certO_origin;
        if (wstats[t].max_depth > tot.max_depth) tot.max_depth = wstats[t].max_depth;
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    uint64_t tot_leaves = tot.pruned_sector + tot.pruned_sphere + tot.pruned_mass
                        + tot.certE_energy + tot.certG_gapsum + tot.certO_origin + tot.certP_phi;
    bool forest_ok = (g_init_tasks == n_tasks_total)
                  && (g_done_init == g_init_tasks)
                  && g_pool.empty()
                  && (g_active_workers == 0)
                  && !g_abort_flag.load(std::memory_order_acquire)
                  && (tot_leaves >= (uint64_t)g_init_tasks)
                  && (tot.visited == 2ULL * tot_leaves - (uint64_t)g_init_tasks);
    if (!forest_ok) {
        std::fprintf(stderr, "FATAL: post-run integrity audit failed (done=%d/%d, pool=%zu, active=%d, V=%llu, 2L-N=%llu)\n",
                     g_done_init, g_init_tasks, g_pool.size(), g_active_workers,
                     (unsigned long long)tot.visited,
                     (unsigned long long)(2ULL * tot_leaves - (uint64_t)g_init_tasks));
        all_ok = false;
    }

    std::printf("\n======================================================================\n");
    std::printf("BOOST+MPFR H^2 VERIFICATION (n=%d, q in [0,1]): %s (elapsed: %.3f s across %d threads)\n",
                G_N, all_ok ? "100% CERTIFIED!" : "FAILED", elapsed, nthreads);
    std::printf("  Subtrees certified      : %d / %d\n", g_done_init, g_init_tasks);
    std::printf("  Total nodes visited     : %llu\n", (unsigned long long)tot.visited);
    std::printf("  Pruned (D_n sector)     : %llu\n", (unsigned long long)tot.pruned_sector);
    std::printf("  Pruned (sphere bound)   : %llu\n", (unsigned long long)tot.pruned_sphere);
    std::printf("  Pruned (mass floor/cap) : %llu\n", (unsigned long long)tot.pruned_mass);
    std::printf("  Cert E (Energy-Jensen)  : %llu\n", (unsigned long long)tot.certE_energy);
    std::printf("  Cert G (Bipartite Gap)  : %llu\n", (unsigned long long)tot.certG_gapsum);
    std::printf("  Cert O (Origin Schur)   : %llu\n", (unsigned long long)tot.certO_origin);
    std::printf("  Cert P (Outer Phi_q<0)  : %llu\n", (unsigned long long)tot.certP_phi);
    std::printf("  Max tree depth          : %d\n", tot.max_depth);
    std::printf("  Integrity audit         : %s (pool=%zu, active=%d, V=2L-N_sub: %llu=%llu)\n",
                forest_ok ? "PASSED" : "FAILED", g_pool.size(), g_active_workers,
                (unsigned long long)tot.visited,
                (unsigned long long)(2ULL * tot_leaves - (uint64_t)g_init_tasks));
    std::printf("======================================================================\n");

    return all_ok ? 0 : 1;
}
