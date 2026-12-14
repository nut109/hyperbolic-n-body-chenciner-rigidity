/*
 * verify_euc_n7_boost.cpp
 *
 * Independent C++17 third-party-library cross-verifier for Chenciner's Problem at n = 7.
 *
 * Independent verification architecture (completely distinct from prove_euc_n7.c):
 *   1. GNU MPFR (256-bit arbitrary precision, exact MPFR_RNDD / MPFR_RNDU directed
 *      rounding, native mpfr_const_pi / mpfr_sin / mpfr_cos / mpfr_sqrt):
 *        - Independently certifies all global constants, Theorem 1, R(theta_reg)
 *          invertibility on 1^perp, analytic Jensen mass floor m_i > 0.046
 *          (from sqrt(2)*(1 - m_i)^(3/2) > (4/7)csc(pi/7)), spectral ellipsoid E7,
 *          Fourier basis U, and 4*sin^2(pi*s*k/7).
 *        - Independently audits the C11 polynomial trig approximation across 1,000,000
 *          points against 256-bit MPFR sin/cos.
 *   2. Boost.Interval (boost::numeric::interval<double>) with x86-64 hardware
 *      directed rounding (rounded_arith_opp<double>, MXCSR FE_UPWARD / opp-trick,
 *      compiled with -fno-fast-math -ffp-contract=off -frounding-math):
 *        - Zero custom bit-manipulation rounding (no rd_dn/rd_up).
 *        - Trigonometric enclosures evaluated directly in Boost.Interval arithmetic
 *          via 10-term alternating Taylor Horner polynomials + analytic remainder
 *          (zero reliance on libm sin/cos in directed rounding mode).
 *        - Exhaustively verifies all 1024 subtrees of E_7 / D_7.
 *
 * Compile (Linux x86_64):
 *   g++ -std=c++17 -O2 -fno-fast-math -ffp-contract=off -frounding-math -pthread \
 *       -Wall -Wextra verify_euc_n7_boost.cpp -lmpfr -lgmp -lm -o verify_euc_n7_boost
 *
 * Run:
 *   ./verify_euc_n7_boost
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
#include <unistd.h>

#include <mpfr.h>
#include <boost/numeric/interval.hpp>

#pragma STDC FP_CONTRACT OFF
#pragma STDC FENV_ACCESS ON

namespace bn = boost::numeric;
namespace bi = boost::numeric::interval_lib;

/* Hardware-rounded Boost.Interval with explicit RAII rounding scope (save_state_nothing) */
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

/* Verify finite bounds */
static inline void ensure_finite(const IV &x, const char *ctx) {
    if (!std::isfinite(x.lower()) || !std::isfinite(x.upper()) || x.lower() > x.upper()) {
        std::fprintf(stderr, "FATAL: invalid/non-finite Boost.Interval in %s\n", ctx);
        std::exit(1);
    }
}

/* Convert a 256-bit MPFR interval [lo, hi] outward to Boost.Interval<double> */
static IV mpfr_to_iv(const mpfr_t lo, const mpfr_t hi) {
    double d_lo = mpfr_get_d(lo, MPFR_RNDD);
    double d_hi = mpfr_get_d(hi, MPFR_RNDU);
    IV r(d_lo, d_hi);
    ensure_finite(r, "mpfr_to_iv");
    return r;
}

/* Global certified Boost.Interval constants (all populated from 256-bit MPFR) */
static IV PI_IV, TWO_PI_IV, HALF_PI_IV, THREE_HALF_PI_IV;
static IV SEVEN_IV, INV7_IV, HALF_IV, ONE_IV, TWO_IV, FOUR_IV, SIX_IV, EIGHT_IV, SIXTEEN_IV, THREE_IV;
static IV U_iv[6][7];
static double U_fl[6][7];
static IV HALF_ABS_LAM1, HALF_ABS_LAM2, HALF_ABS_LAM3, ELLIPSOID_RHS, TAN_PI_7;
static IV FOUR_SIN2_SK[3][3];
static IV SQRT2_IV, INV_SQRT2_IV;
static double TH_REG_FL[7];
static constexpr double X_FLOOR = 0.046;

/* Rigorous alternating-series truncation remainders on |u| <= 1.59:
 *   |sin(u) - P_19(u)| <= 1.59^21 / 21! < 3.4e-16 < 1.0e-15
 *   |cos(u) - P_18(u)| <= 1.59^20 / 20! < 4.4e-15 < 1.0e-14
 */
static const IV REM_SIN_IV(-1.0e-15, 1.0e-15);
static const IV REM_COS_IV(-1.0e-14, 1.0e-14);

/* Evaluate 10-term alternating Taylor Horner polynomial directly in Boost.Interval */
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

/* Monotone enclosures of kappa(phi) and f2(phi) */
static inline IV iv_kappa_F12(const IV &Phi) {
    IV t = iv_sin(Phi);
    if (t.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_kappa_F12\n"); std::exit(1); }
    IV th(t.upper()), t2h = bn::square(th);
    IV val_lo = (TWO_IV - t2h) / (EIGHT_IV * t2h * th) + ONE_IV / SIX_IV - t2h / THREE_IV;
    IV tl(t.lower()), t2l = bn::square(tl);
    IV val_hi = (TWO_IV - t2l) / (EIGHT_IV * t2l * tl) + ONE_IV / SIX_IV - t2l / THREE_IV;
    return IV(val_lo.lower(), val_hi.upper());
}

static inline IV iv_f2_newton(const IV &Phi) {
    IV t = iv_sin(Phi);
    if (t.lower() <= 0.0) { std::fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_f2_newton\n"); std::exit(1); }
    IV th(t.upper()), t2h = bn::square(th);
    IV vlo = (TWO_IV - t2h) / (EIGHT_IV * t2h * th);
    IV tl(t.lower()), t2l = bn::square(tl);
    IV vhi = (TWO_IV - t2l) / (EIGHT_IV * t2l * tl);
    return IV(vlo.lower(), vhi.upper());
}

static inline IV dot_dM_vec(const IV dZ[6], const IV vec[7]) {
    IV tot(0.0);
    for (int a = 0; a < 6; a++) {
        IV proj = U_iv[a][0] * vec[0];
        for (int j = 1; j < 7; j++) proj += U_iv[a][j] * vec[j];
        tot += dZ[a] * proj;
    }
    return tot;
}

/* Non-rigorous float candidate solver (called in FE_TONEAREST outside RoundGuard) */
static void solve_theta_and_K_fl(const double m_fl[7], const double *init_th, int max_iters,
                                 double out_th[7], double out_K[6][6]) {
    if (init_th != nullptr) {
        bool ok = (init_th[0] > 1e-4);
        for (int r = 0; r < 6; r++) if (init_th[r+1] - init_th[r] <= 1e-4) ok = false;
        for (int i = 0; i < 7; i++) out_th[i] = ok ? init_th[i] : TH_REG_FL[i];
    } else {
        for (int i = 0; i < 7; i++) out_th[i] = TH_REG_FL[i];
    }

    for (int iter = 0; iter < max_iters; iter++) {
        double g[6] = {0};
        double A[6][7] = {{0}};
        double u = 0.0;
        for (int i = 0; i < 7; i++) {
            for (int j = i + 1; j < 7; j++) {
                double phi = 0.5 * (out_th[j] - out_th[i]);
                double s = std::sin(phi), c = std::cos(phi);
                double mm = m_fl[i] * m_fl[j];
                double invs = 1.0 / s;
                u += 0.5 * mm * invs;
                double d1 = 0.25 * mm * c * invs * invs;
                double d2 = 0.125 * mm * (1.0 + c * c) * invs * invs * invs;
                if (i < 6) { g[i] += d1; A[i][i] += d2; }
                if (j < 6) { g[j] -= d1; A[j][j] += d2; }
                if (i < 6 && j < 6) { A[i][j] -= d2; A[j][i] -= d2; }
            }
        }
        double max_g = 0.0;
        for (int r = 0; r < 6; r++) max_g = std::max(max_g, std::fabs(g[r]));
        if (max_g < 1e-13) break;

        for (int r = 0; r < 6; r++) A[r][6] = -g[r];
        bool sing = false;
        for (int col = 0; col < 6; col++) {
            int piv = col;
            for (int r = col + 1; r < 6; r++) if (std::fabs(A[r][col]) > std::fabs(A[piv][col])) piv = r;
            if (std::fabs(A[piv][col]) < 1e-14) { sing = true; break; }
            if (piv != col) {
                for (int j = col; j <= 6; j++) std::swap(A[col][j], A[piv][j]);
            }
            double div = A[col][col];
            for (int j = col; j <= 6; j++) A[col][j] /= div;
            for (int r = 0; r < 6; r++) {
                if (r != col) {
                    double f = A[r][col];
                    for (int j = col; j <= 6; j++) A[r][j] -= f * A[col][j];
                }
            }
        }
        if (sing) break;

        double alpha = 1.0;
        while (alpha > 1e-8) {
            double th2[7];
            for (int r = 0; r < 6; r++) th2[r] = out_th[r] + alpha * A[r][6];
            th2[6] = 2.0 * M_PI;
            bool valid = (th2[0] > 1e-6);
            for (int r = 0; r < 6; r++) if (th2[r+1] - th2[r] <= 1e-6) valid = false;
            if (valid) {
                double u2 = 0.0;
                for (int i = 0; i < 7; i++)
                    for (int j = i + 1; j < 7; j++)
                        u2 += 0.5 * m_fl[i] * m_fl[j] / std::sin(0.5 * (th2[j] - th2[i]));
                if (u2 <= u + 1e-12) {
                    for (int i = 0; i < 7; i++) out_th[i] = th2[i];
                    break;
                }
            }
            alpha *= 0.5;
        }
    }

    double M[6][12] = {{0}};
    double B[6][7] = {{0}};
    for (int i = 0; i < 7; i++) {
        for (int j = i + 1; j < 7; j++) {
            double phi = 0.5 * (out_th[j] - out_th[i]);
            double s = std::sin(phi), c = std::cos(phi), invs = 1.0 / s;
            double coef = 0.25 * c * invs * invs;
            double d2 = 0.125 * m_fl[i] * m_fl[j] * (1.0 + c * c) * invs * invs * invs;
            if (i < 6) { M[i][i] += d2; B[i][i] += m_fl[j] * coef; B[i][j] += m_fl[i] * coef; }
            if (j < 6) { M[j][j] += d2; B[j][i] -= m_fl[j] * coef; B[j][j] -= m_fl[i] * coef; }
            if (i < 6 && j < 6) { M[i][j] -= d2; M[j][i] -= d2; }
        }
    }
    for (int r = 0; r < 6; r++) {
        for (int a = 0; a < 6; a++) {
            double sum = 0.0;
            for (int j = 0; j < 7; j++) sum += B[r][j] * U_fl[a][j];
            M[r][6 + a] = -sum;
        }
    }
    bool sing = false;
    for (int col = 0; col < 6; col++) {
        int piv = col;
        for (int r = col + 1; r < 6; r++) if (std::fabs(M[r][col]) > std::fabs(M[piv][col])) piv = r;
        if (std::fabs(M[piv][col]) < 1e-13) { sing = true; break; }
        if (piv != col) {
            for (int j = col; j < 12; j++) std::swap(M[col][j], M[piv][j]);
        }
        double div = M[col][col];
        for (int j = col; j < 12; j++) M[col][j] /= div;
        for (int r = 0; r < 6; r++) {
            if (r != col) {
                double f = M[r][col];
                for (int j = col; j < 12; j++) M[r][j] -= f * M[col][j];
            }
        }
    }
    for (int r = 0; r < 6; r++)
        for (int a = 0; a < 6; a++)
            out_K[r][a] = sing ? 0.0 : M[r][6 + a];
}

struct Stats {
    uint64_t visited = 0;
    uint64_t pruned_sector = 0;
    uint64_t pruned_ellipsoid = 0;
    uint64_t pruned_mass = 0;
    uint64_t cert1_wang = 0;
    uint64_t cert2_cycle = 0;
    int max_depth = 0;
};

static bool certify_box(const IV Z[6], int depth, const double *parent_th, Stats &st) {
    st.visited++;
    if (depth > st.max_depth) st.max_depth = depth;

    double z_mid[6];
    IV dZ[6];
    IV M_mid[7], M_box[7];
    double m_fl[7];
    double box_max_w = 0.0;

    {
        RoundGuard rg;
        /* 1. D7 fundamental sector: 0 <= y1 <= tan(pi/7) * x1 */
        IV tan_x1 = TAN_PI_7 * Z[0];
        if (Z[1].lower() > tan_x1.upper()) {
            st.pruned_sector++;
            return true;
        }

        /* 2. Global spectral ellipsoid E_7 */
        IV e_val = HALF_ABS_LAM1 * (bn::square(Z[0]) + bn::square(Z[1]))
                 + HALF_ABS_LAM2 * (bn::square(Z[2]) + bn::square(Z[3]))
                 + HALF_ABS_LAM3 * (bn::square(Z[4]) + bn::square(Z[5]));
        if (e_val.lower() >= ELLIPSOID_RHS.upper()) {
            st.pruned_ellipsoid++;
            return true;
        }

        /* 3. Midpoint & centered mass intervals */
        for (int a = 0; a < 6; a++) {
            z_mid[a] = 0.5 * (Z[a].lower() + Z[a].upper());
            dZ[a] = Z[a] - IV(z_mid[a]);
            box_max_w = std::max(box_max_w, Z[a].upper() - Z[a].lower());
        }
        for (int j = 0; j < 7; j++) {
            IV mm = INV7_IV, dm(0.0);
            for (int a = 0; a < 6; a++) {
                mm += IV(z_mid[a]) * U_iv[a][j];
                dm += dZ[a] * U_iv[a][j];
            }
            M_mid[j] = mm;
            M_box[j] = mm + dm;
        }
        for (int j = 0; j < 7; j++) {
            if (M_box[j].upper() <= X_FLOOR || M_box[j].lower() >= 0.5) {
                st.pruned_mass++;
                return true;
            }
        }
    }

    /* Candidate solver in normal FE_TONEAREST mode */
    for (int j = 0; j < 7; j++) {
        double mf = 1.0 / 7.0;
        for (int a = 0; a < 6; a++) mf += z_mid[a] * U_fl[a][j];
        m_fl[j] = (mf > 1e-4) ? mf : 1e-4;
    }

    double th_fl[7];
    double K_fl[6][6];
    int niters = (parent_th != nullptr && box_max_w < 0.03) ? 4 : 20;
    solve_theta_and_K_fl(m_fl, parent_th, niters, th_fl, K_fl);

    bool valid_th = (th_fl[0] > 1e-5 && th_fl[5] < TWO_PI_IV.lower() - 1e-5);
    for (int r = 0; r < 5; r++) if (th_fl[r+1] <= th_fl[r] + 1e-5) valid_th = false;

    double f16_fl = 1.0;
    if (valid_th) {
        f16_fl = 0.0;
        for (int i = 0; i < 7; i++) {
            for (int j = i + 1; j < 7; j++) {
                double r = 2.0 * std::sin(0.5 * (th_fl[j] - th_fl[i]));
                f16_fl += m_fl[i] * m_fl[j] * (1.0 / r + 0.0625 * r * r);
            }
        }
    }

    if (valid_th) {
        RoundGuard rg;
        /* CERTIFICATE 1: Wang's f_{16}(m, hat_th) <= 3/8 = 0.375 */
        if (f16_fl < 0.3755) {
            IV H16[7][7];
            for (int i = 0; i < 7; i++) {
                H16[i][i] = IV(0.0);
                for (int j = i + 1; j < 7; j++) {
                    IV th_j = (j == 6) ? TWO_PI_IV : IV(th_fl[j]);
                    IV phi = (th_j - IV(th_fl[i])) / TWO_IV;
                    IV r_iv = TWO_IV * iv_sin(phi);
                    IV val = ONE_IV / r_iv + bn::square(r_iv) / SIXTEEN_IV;
                    H16[i][j] = H16[j][i] = val;
                }
            }
            IV c0(0.0);
            IV HM_mid[7];
            for (int i = 0; i < 7; i++) HM_mid[i] = IV(0.0);
            for (int i = 0; i < 7; i++) {
                for (int j = i + 1; j < 7; j++) {
                    c0 += (M_mid[i] * M_mid[j]) * H16[i][j];
                    HM_mid[i] += H16[i][j] * M_mid[j];
                    HM_mid[j] += H16[i][j] * M_mid[i];
                }
            }
            IV c1 = dot_dM_vec(dZ, HM_mid);

            IV HU[7][6];
            for (int i = 0; i < 7; i++) {
                for (int b = 0; b < 6; b++) {
                    IV s(0.0);
                    for (int j = 0; j < 7; j++) if (j != i) s += H16[i][j] * U_iv[b][j];
                    HU[i][b] = s;
                }
            }
            IV c2(0.0);
            for (int a = 0; a < 6; a++) {
                IV q_aa(0.0);
                for (int i = 0; i < 7; i++) q_aa += U_iv[a][i] * HU[i][a];
                c2 += HALF_IV * q_aa * bn::square(dZ[a]);
                for (int b = a + 1; b < 6; b++) {
                    IV q_ab(0.0);
                    for (int i = 0; i < 7; i++) q_ab += U_iv[a][i] * HU[i][b];
                    c2 += q_ab * (dZ[a] * dZ[b]);
                }
            }

            IV f16_box = c0 + c1 + c2;
            ensure_finite(f16_box, "Cert1 f16_box");
            if (f16_box.upper() <= 0.375) {
                st.cert1_wang++;
                return true;
            }
        }

        /* CERTIFICATE 2: F_{1/12} Convexity on [P theta_m, theta_m] via 7-Cycle Resistance */
        bool all_pos = true;
        for (int j = 0; j < 7; j++) if (M_box[j].lower() <= 1e-4) all_pos = false;

        if (all_pos) {
            double K7[7][6];
            for (int r = 0; r < 6; r++)
                for (int a = 0; a < 6; a++) K7[r][a] = K_fl[r][a];
            for (int a = 0; a < 6; a++) K7[6][a] = 0.0;

            IV Phi_hat_mid[7][7], Phi_hat_box[7][7];
            bool hat_ordered = true;
            for (int i = 0; i < 7 && hat_ordered; i++) {
                for (int j = i + 1; j < 7; j++) {
                    IV th_j_mid = (j == 6) ? TWO_PI_IV : IV(th_fl[j]);
                    IV diff_mid = th_j_mid - IV(th_fl[i]);
                    IV diff_dZ(0.0);
                    for (int a = 0; a < 6; a++) {
                        diff_dZ += (IV(K7[j][a]) - IV(K7[i][a])) * dZ[a];
                    }
                    IV diff_box = diff_mid + diff_dZ;
                    if (diff_box.lower() <= 2e-5 || diff_box.upper() >= TWO_PI_IV.lower() - 2e-5) {
                        hat_ordered = false;
                        break;
                    }
                    Phi_hat_mid[i][j] = diff_mid / TWO_IV;
                    Phi_hat_box[i][j] = diff_box / TWO_IV;
                }
            }

            if (hat_ordered) {
                IV G_mid[7];
                for (int i = 0; i < 7; i++) G_mid[i] = IV(0.0);
                for (int i = 0; i < 7; i++) {
                    for (int j = i + 1; j < 7; j++) {
                        IV p = Phi_hat_mid[i][j];
                        IV s = iv_sin(p), c = iv_cos(p);
                        IV term = (M_mid[i] * M_mid[j]) * (c / (FOUR_IV * bn::square(s)));
                        G_mid[i] += term;
                        G_mid[j] -= term;
                    }
                }

                IV J_box[7][6];
                for (int i = 0; i < 7; i++)
                    for (int a = 0; a < 6; a++) J_box[i][a] = IV(0.0);

                double w_fl_steps[3] = {INFINITY, INFINITY, INFINITY};
                for (int i = 0; i < 7; i++) {
                    for (int j = i + 1; j < 7; j++) {
                        IV p_iv = Phi_hat_box[i][j];
                        IV s_iv = iv_sin(p_iv), c_iv = iv_cos(p_iv);
                        IV c1_iv = c_iv / (FOUR_IV * bn::square(s_iv));
                        IV f2_iv = iv_f2_newton(p_iv);
                        IV mm_f2 = (M_box[i] * M_box[j]) * f2_iv;

                        int step_s = j - i;
                        if (step_s > 3) step_s = 7 - step_s;
                        w_fl_steps[step_s - 1] = std::min(w_fl_steps[step_s - 1], mm_f2.lower());

                        for (int a = 0; a < 6; a++) {
                            IV mU = M_box[i] * U_iv[a][j] + M_box[j] * U_iv[a][i];
                            IV k_diff = IV(K7[j][a]) - IV(K7[i][a]);
                            IV dj = mU * c1_iv - mm_f2 * k_diff;
                            J_box[i][a] += dj;
                            J_box[j][a] -= dj;
                        }
                    }
                }

                IV g_norm_sq(0.0);
                for (int i = 0; i < 7; i++) {
                    IV gi = G_mid[i];
                    for (int a = 0; a < 6; a++) gi += J_box[i][a] * dZ[a];
                    g_norm_sq += bn::square(gi);
                }
                IV g_iv = bn::sqrt(IV(0.0, g_norm_sq.upper()));
                double g_hi = g_iv.upper();

                double alpha_est = INFINITY;
                for (int k = 0; k < 3; k++) {
                    double ak = FOUR_SIN2_SK[k][0].lower() * w_fl_steps[0]
                              + FOUR_SIN2_SK[k][1].lower() * w_fl_steps[1]
                              + FOUR_SIN2_SK[k][2].lower() * w_fl_steps[2];
                    alpha_est = std::min(alpha_est, ak);
                }
                if (alpha_est < 1e-5) alpha_est = 1e-5;
                double rho_try = 1.18 * g_hi / alpha_est;
                if (rho_try < 1e-9) rho_try = 1e-9;

                bool has_rho = false;
                IV dth_pad_iv(0.0);

                const double mults[2] = {1.0, 1.75};
                for (int mi = 0; mi < 2; mi++) {
                    IV rho_iv(rho_try * mults[mi]);
                    dth_pad_iv = SQRT2_IV * rho_iv;
                    IV dphi_pad_iv = INV_SQRT2_IV * rho_iv;
                    IV pad_phi(-dphi_pad_iv.upper(), dphi_pad_iv.upper());

                    double w_step_lo[3] = {INFINITY, INFINITY, INFINITY};
                    bool ok_phi = true;
                    for (int i = 0; i < 7 && ok_phi; i++) {
                        for (int j = i + 1; j < 7; j++) {
                            IV p_iv = Phi_hat_box[i][j] + pad_phi;
                            if (p_iv.lower() <= 1e-5 || p_iv.upper() >= PI_IV.lower() - 1e-5) {
                                ok_phi = false;
                                break;
                            }
                            IV w_iv = (M_box[i] * M_box[j]) * iv_f2_newton(p_iv);
                            if (w_iv.lower() <= 0.0) { ok_phi = false; break; }
                            int step_s = j - i;
                            if (step_s > 3) step_s = 7 - step_s;
                            w_step_lo[step_s - 1] = std::min(w_step_lo[step_s - 1], w_iv.lower());
                        }
                    }
                    if (!ok_phi) continue;

                    double alpha_lo = INFINITY;
                    for (int k = 0; k < 3; k++) {
                        IV ak = FOUR_SIN2_SK[k][0] * IV(w_step_lo[0])
                              + FOUR_SIN2_SK[k][1] * IV(w_step_lo[1])
                              + FOUR_SIN2_SK[k][2] * IV(w_step_lo[2]);
                        alpha_lo = std::min(alpha_lo, ak.lower());
                    }
                    IV alpha_rho = IV(alpha_lo) * rho_iv;
                    if (alpha_lo > 0.0 && g_hi < alpha_rho.lower()) {
                        has_rho = true;
                        break;
                    }
                }

                if (has_rho) {
                    IV pad_dth(-dth_pad_iv.upper(), dth_pad_iv.upper());
                    IV D0[7][7];
                    for (int i = 0; i < 7; i++) {
                        for (int j = i + 1; j < 7; j++) {
                            D0[i][j] = TWO_IV * Phi_hat_box[i][j] + pad_dth;
                        }
                    }

                    IV M_prime[7];
                    for (int r = 0; r < 7; r++) M_prime[r] = M_box[(r + 1) % 7];

                    double W_pos_lo[7][7] = {{0}};
                    double NW_neg_hi[7][7] = {{0}};
                    int neg_i[21], neg_j[21];
                    int num_neg = 0;
                    bool seg_ok = true;

                    for (int i = 0; i < 7 && seg_ok; i++) {
                        for (int j = i + 1; j < 7; j++) {
                            IV arc_at_th = D0[i][j];
                            IV arc_at_Pth = (j < 6) ? D0[i + 1][j + 1] : (TWO_PI_IV - D0[0][i + 1]);
                            IV phi_ij = IV(std::min(arc_at_th.lower(), arc_at_Pth.lower()),
                                           std::max(arc_at_th.upper(), arc_at_Pth.upper())) / TWO_IV;
                            if (phi_ij.lower() <= 1e-5 || phi_ij.upper() >= PI_IV.lower() - 1e-5) {
                                seg_ok = false;
                                break;
                            }
                            IV kap = iv_kappa_F12(phi_ij);
                            if (kap.lower() > 0.0) {
                                IV w_iv = (M_prime[i] * M_prime[j]) * IV(kap.lower());
                                W_pos_lo[i][j] = W_pos_lo[j][i] = w_iv.lower();
                            } else {
                                IV nw_iv = (M_prime[i] * M_prime[j]) * IV(-kap.lower());
                                NW_neg_hi[i][j] = NW_neg_hi[j][i] = nw_iv.upper();
                                neg_i[num_neg] = i;
                                neg_j[num_neg] = j;
                                num_neg++;
                            }
                        }
                    }

                    if (seg_ok) {
                        if (num_neg == 0) {
                            st.cert2_cycle++;
                            return true;
                        }
                        bool cyc_ok = true;
                        IV invW_hi[7];
                        for (int r = 0; r < 7; r++) {
                            int rn = (r + 1) % 7;
                            if (W_pos_lo[r][rn] <= 0.0) { cyc_ok = false; break; }
                            invW_hi[r] = ONE_IV / IV(W_pos_lo[r][rn]);
                        }
                        if (cyc_ok) {
                            IV tot_load(0.0);
                            for (int idx = 0; idx < num_neg; idx++) {
                                int i = neg_i[idx], j = neg_j[idx];
                                IV R1_iv(0.0), R2_iv(0.0);
                                for (int r = 0; r < 7; r++) {
                                    if (r >= i && r < j) R1_iv += invW_hi[r];
                                    else R2_iv += invW_hi[r];
                                }
                                IV r1h(R1_iv.upper()), r2h(R2_iv.upper());
                                IV Reff_hi = (r1h * r2h) / (r1h + r2h);
                                tot_load += IV(NW_neg_hi[i][j]) * Reff_hi;
                            }
                            ensure_finite(tot_load, "Cert2 tot_load");
                            if (tot_load.upper() < 1.0) {
                                st.cert2_cycle++;
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }

    if (depth >= 90) {
        std::fprintf(stderr, "MAX DEPTH 90 REACHED\n");
        return false;
    }

    int widest = 0;
    double max_w = Z[0].upper() - Z[0].lower();
    for (int a = 1; a < 6; a++) {
        double w = Z[a].upper() - Z[a].lower();
        if (w > max_w) { max_w = w; widest = a; }
    }
    double mid = 0.5 * (Z[widest].lower() + Z[widest].upper());
    if (!(Z[widest].lower() < mid && mid < Z[widest].upper())) {
        std::fprintf(stderr, "FATAL: bisection underflow on axis %d\n", widest);
        return false;
    }
    IV Z_left[6], Z_right[6];
    for (int a = 0; a < 6; a++) { Z_left[a] = Z[a]; Z_right[a] = Z[a]; }
    Z_left[widest] = IV(Z[widest].lower(), mid);
    Z_right[widest] = IV(mid, Z[widest].upper());

    return certify_box(Z_left, depth + 1, th_fl, st) && certify_box(Z_right, depth + 1, th_fl, st);
}

/* ==========================================================================
 * 256-bit GNU MPFR Independent Certification of ALL Global Theorems & Constants
 * ========================================================================== */
static void init_and_certify_with_mpfr256() {
    constexpr mpfr_prec_t PREC = 256;
    mpfr_set_default_prec(PREC);

    /* Exact directed-rounding helpers for a 256-bit MPFR interval [lo, hi] */
    struct MIV {
        mpfr_t lo, hi;
        MIV() { mpfr_init2(lo, PREC); mpfr_init2(hi, PREC); }
        ~MIV() { mpfr_clear(lo); mpfr_clear(hi); }
        void set_d(double x) { mpfr_set_d(lo, x, MPFR_RNDD); mpfr_set_d(hi, x, MPFR_RNDU); }
        void set_ui(unsigned long x) { mpfr_set_ui(lo, x, MPFR_RNDD); mpfr_set_ui(hi, x, MPFR_RNDU); }
        void set_si(long x) { mpfr_set_si(lo, x, MPFR_RNDD); mpfr_set_si(hi, x, MPFR_RNDU); }
        IV to_boost() const { return mpfr_to_iv(lo, hi); }
    };

    auto miv_add = [](MIV &r, const MIV &a, const MIV &b) {
        mpfr_add(r.lo, a.lo, b.lo, MPFR_RNDD);
        mpfr_add(r.hi, a.hi, b.hi, MPFR_RNDU);
    };
    auto miv_sub = [](MIV &r, const MIV &a, const MIV &b) {
        mpfr_sub(r.lo, a.lo, b.hi, MPFR_RNDD);
        mpfr_sub(r.hi, a.hi, b.lo, MPFR_RNDU);
    };
    auto miv_neg = [](MIV &r, const MIV &a) {
        mpfr_neg(r.lo, a.hi, MPFR_RNDD);
        mpfr_neg(r.hi, a.lo, MPFR_RNDU);
    };
    auto miv_mul = [](MIV &r, const MIV &a, const MIV &b) {
        mpfr_t p[4], mn, mx;
        mpfr_init2(mn, PREC); mpfr_init2(mx, PREC);
        for (int i = 0; i < 4; i++) mpfr_init2(p[i], PREC);
        mpfr_mul(p[0], a.lo, b.lo, MPFR_RNDD);
        mpfr_mul(p[1], a.lo, b.hi, MPFR_RNDD);
        mpfr_mul(p[2], a.hi, b.lo, MPFR_RNDD);
        mpfr_mul(p[3], a.hi, b.hi, MPFR_RNDD);
        mpfr_set(mn, p[0], MPFR_RNDD);
        for (int i = 1; i < 4; i++) if (mpfr_less_p(p[i], mn)) mpfr_set(mn, p[i], MPFR_RNDD);
        mpfr_mul(p[0], a.lo, b.lo, MPFR_RNDU);
        mpfr_mul(p[1], a.lo, b.hi, MPFR_RNDU);
        mpfr_mul(p[2], a.hi, b.lo, MPFR_RNDU);
        mpfr_mul(p[3], a.hi, b.hi, MPFR_RNDU);
        mpfr_set(mx, p[0], MPFR_RNDU);
        for (int i = 1; i < 4; i++) if (mpfr_greater_p(p[i], mx)) mpfr_set(mx, p[i], MPFR_RNDU);
        mpfr_set(r.lo, mn, MPFR_RNDD);
        mpfr_set(r.hi, mx, MPFR_RNDU);
        for (int i = 0; i < 4; i++) mpfr_clear(p[i]);
        mpfr_clear(mn); mpfr_clear(mx);
    };
    auto miv_div_pos = [](MIV &r, const MIV &a, const MIV &b) {
        /* Requires b.lo > 0 */
        if (mpfr_sgn(b.lo) <= 0) { std::fprintf(stderr, "FATAL: MPFR div by non-positive\n"); std::exit(1); }
        if (mpfr_sgn(a.lo) >= 0) {
            mpfr_div(r.lo, a.lo, b.hi, MPFR_RNDD);
            mpfr_div(r.hi, a.hi, b.lo, MPFR_RNDU);
        } else if (mpfr_sgn(a.hi) <= 0) {
            mpfr_div(r.lo, a.lo, b.lo, MPFR_RNDD);
            mpfr_div(r.hi, a.hi, b.hi, MPFR_RNDU);
        } else {
            mpfr_div(r.lo, a.lo, b.lo, MPFR_RNDD);
            mpfr_div(r.hi, a.hi, b.lo, MPFR_RNDU);
        }
    };
    auto miv_sqrt = [](MIV &r, const MIV &a) {
        mpfr_sqrt(r.lo, a.lo, MPFR_RNDD);
        mpfr_sqrt(r.hi, a.hi, MPFR_RNDU);
    };
    /* Monotone sin/cos on narrow 256-bit intervals inside [0, 2*pi] (handles endpoints + extrema) */
    auto miv_sin_exact = [](MIV &r, const MIV &x) {
        mpfr_t s1l, s1h, s2l, s2h, hpi_l, hpi_h, thpi_l, thpi_h;
        mpfr_inits2(PREC, s1l, s1h, s2l, s2h, hpi_l, hpi_h, thpi_l, thpi_h, (mpfr_ptr)0);
        mpfr_sin(s1l, x.lo, MPFR_RNDD); mpfr_sin(s1h, x.lo, MPFR_RNDU);
        mpfr_sin(s2l, x.hi, MPFR_RNDD); mpfr_sin(s2h, x.hi, MPFR_RNDU);
        mpfr_min(r.lo, s1l, s2l, MPFR_RNDD);
        mpfr_max(r.hi, s1h, s2h, MPFR_RNDU);
        mpfr_const_pi(hpi_l, MPFR_RNDD); mpfr_div_ui(hpi_l, hpi_l, 2, MPFR_RNDD);
        mpfr_const_pi(hpi_h, MPFR_RNDU); mpfr_div_ui(hpi_h, hpi_h, 2, MPFR_RNDU);
        mpfr_mul_ui(thpi_l, hpi_l, 3, MPFR_RNDD);
        mpfr_mul_ui(thpi_h, hpi_h, 3, MPFR_RNDU);
        if (mpfr_lessequal_p(x.lo, hpi_h) && mpfr_lessequal_p(hpi_l, x.hi)) mpfr_set_si(r.hi, 1, MPFR_RNDU);
        if (mpfr_lessequal_p(x.lo, thpi_h) && mpfr_lessequal_p(thpi_l, x.hi)) mpfr_set_si(r.lo, -1, MPFR_RNDD);
        mpfr_clears(s1l, s1h, s2l, s2h, hpi_l, hpi_h, thpi_l, thpi_h, (mpfr_ptr)0);
    };
    auto miv_cos_exact = [](MIV &r, const MIV &x) {
        mpfr_t c1l, c1h, c2l, c2h, pi_l, pi_h, tpi_l, tpi_h;
        mpfr_inits2(PREC, c1l, c1h, c2l, c2h, pi_l, pi_h, tpi_l, tpi_h, (mpfr_ptr)0);
        mpfr_cos(c1l, x.lo, MPFR_RNDD); mpfr_cos(c1h, x.lo, MPFR_RNDU);
        mpfr_cos(c2l, x.hi, MPFR_RNDD); mpfr_cos(c2h, x.hi, MPFR_RNDU);
        mpfr_min(r.lo, c1l, c2l, MPFR_RNDD);
        mpfr_max(r.hi, c1h, c2h, MPFR_RNDU);
        mpfr_const_pi(pi_l, MPFR_RNDD); mpfr_const_pi(pi_h, MPFR_RNDU);
        mpfr_mul_ui(tpi_l, pi_l, 2, MPFR_RNDD); mpfr_mul_ui(tpi_h, pi_h, 2, MPFR_RNDU);
        if (mpfr_lessequal_p(x.lo, pi_h) && mpfr_lessequal_p(pi_l, x.hi)) mpfr_set_si(r.lo, -1, MPFR_RNDD);
        if ((mpfr_sgn(x.lo) <= 0 && mpfr_sgn(x.hi) >= 0) ||
            (mpfr_lessequal_p(x.lo, tpi_h) && mpfr_lessequal_p(tpi_l, x.hi))) mpfr_set_si(r.hi, 1, MPFR_RNDU);
        mpfr_clears(c1l, c1h, c2l, c2h, pi_l, pi_h, tpi_l, tpi_h, (mpfr_ptr)0);
    };

    MIV mpi, m2pi, mhpi, m3hpi, m1, m2, m3, m4, m5, m6, m7, m9, m16;
    mpfr_const_pi(mpi.lo, MPFR_RNDD); mpfr_const_pi(mpi.hi, MPFR_RNDU);
    m1.set_ui(1); m2.set_ui(2); m3.set_ui(3); m4.set_ui(4); m5.set_ui(5);
    m6.set_ui(6); m7.set_ui(7); m9.set_ui(9); m16.set_ui(16);
    miv_mul(m2pi, m2, mpi);
    miv_div_pos(mhpi, mpi, m2);
    miv_mul(m3hpi, m3, mhpi);

    /* Export exact Boost.Interval constants from 256-bit MPFR */
    PI_IV = mpi.to_boost();
    TWO_PI_IV = m2pi.to_boost();
    HALF_PI_IV = mhpi.to_boost();
    THREE_HALF_PI_IV = m3hpi.to_boost();
    ONE_IV = IV(1.0); TWO_IV = IV(2.0); THREE_IV = IV(3.0); FOUR_IV = IV(4.0);
    SIX_IV = IV(6.0); SEVEN_IV = IV(7.0); EIGHT_IV = IV(8.0); SIXTEEN_IV = IV(16.0);
    HALF_IV = IV(0.5);

    MIV minv7, msqrt2, minvsqrt2;
    miv_div_pos(minv7, m1, m7);
    miv_sqrt(msqrt2, m2);
    miv_div_pos(minvsqrt2, m1, msqrt2);
    INV7_IV = minv7.to_boost();
    SQRT2_IV = msqrt2.to_boost();
    INV_SQRT2_IV = minvsqrt2.to_boost();

    for (int i = 0; i < 7; i++) TH_REG_FL[i] = 2.0 * M_PI * (i + 1) / 7.0;

    /* Fourier matrix U from 256-bit MPFR */
    MIV m2_7, msqrt_2_7;
    miv_div_pos(m2_7, m2, m7);
    miv_sqrt(msqrt_2_7, m2_7);
    for (int k = 1; k <= 3; k++) {
        int rcos = 2 * (k - 1), rsin = 2 * (k - 1) + 1;
        for (int j = 0; j < 7; j++) {
            int m_idx = (k * (j + 1)) % 7;
            MIV mm, mang, mnum, mc, ms, u_c, u_s;
            mm.set_ui((unsigned long)m_idx);
            miv_mul(mnum, m2pi, mm);
            miv_div_pos(mang, mnum, m7);
            miv_cos_exact(mc, mang);
            miv_sin_exact(ms, mang);
            miv_mul(u_c, msqrt_2_7, mc);
            miv_mul(u_s, msqrt_2_7, ms);
            U_iv[rcos][j] = u_c.to_boost();
            U_iv[rsin][j] = u_s.to_boost();
            U_fl[rcos][j] = std::sqrt(2.0 / 7.0) * std::cos(2.0 * M_PI * m_idx / 7.0);
            U_fl[rsin][j] = std::sqrt(2.0 / 7.0) * std::sin(2.0 * M_PI * m_idx / 7.0);
        }
    }

    /* Regular 7-gon spectral quantities in 256-bit MPFR */
    MIV a1, a2, a3, a4, a6, s1, s2, s3, csc1, csc2, csc3, c1, c2, c4, c6_cos;
    MIV tmp;
    miv_div_pos(a1, mpi, m7);
    miv_mul(tmp, m2, mpi); miv_div_pos(a2, tmp, m7);
    miv_mul(tmp, m3, mpi); miv_div_pos(a3, tmp, m7);
    miv_mul(tmp, m4, mpi); miv_div_pos(a4, tmp, m7);
    miv_mul(tmp, m6, mpi); miv_div_pos(a6, tmp, m7);

    miv_sin_exact(s1, a1); miv_sin_exact(s2, a2); miv_sin_exact(s3, a3);
    miv_cos_exact(c1, a1); miv_cos_exact(c2, a2); miv_cos_exact(c4, a4); miv_cos_exact(c6_cos, a6);
    miv_div_pos(csc1, m1, s1); miv_div_pos(csc2, m1, s2); miv_div_pos(csc3, m1, s3);

    MIV mu1, mu2, mu3, t1, t2, t3, t12;
    miv_mul(t1, csc1, c2); miv_mul(t2, csc2, c4); miv_mul(t3, csc3, c6_cos);
    miv_add(t12, t1, t2); miv_add(mu1, t12, t3);

    miv_mul(t1, csc1, c4); miv_mul(t2, csc2, c6_cos); miv_mul(t3, csc3, c2);
    miv_add(t12, t1, t2); miv_add(mu2, t12, t3);

    miv_mul(t1, csc1, c6_cos); miv_mul(t2, csc2, c2); miv_mul(t3, csc3, c4);
    miv_add(t12, t1, t2); miv_add(mu3, t12, t3);

    if (!(mpfr_sgn(mu1.lo) > 0 && mpfr_sgn(mu2.hi) < 0 && mpfr_sgn(mu3.hi) < 0)) {
        std::fprintf(stderr, "FATAL: MPFR256 R(theta_reg) invertibility failed\n");
        std::exit(1);
    }

    MIV m7_16, m5_16, mhl1, mhl2, mhl3, mell, mtan, neg_mu2, neg_mu3, csc1_7;
    miv_div_pos(m7_16, m7, m16);
    miv_div_pos(m5_16, m5, m16);
    miv_sub(tmp, m7_16, mu1); miv_div_pos(mhl1, tmp, m2);
    miv_neg(neg_mu2, mu2); miv_div_pos(mhl2, neg_mu2, m2);
    miv_neg(neg_mu3, mu3); miv_div_pos(mhl3, neg_mu3, m2);
    miv_div_pos(csc1_7, csc1, m7);
    miv_sub(mell, csc1_7, m5_16);
    miv_div_pos(mtan, s1, c1);

    if (!(mpfr_sgn(mhl1.lo) > 0 && mpfr_sgn(mhl2.lo) > 0 && mpfr_sgn(mhl3.lo) > 0 && mpfr_sgn(mell.lo) > 0)) {
        std::fprintf(stderr, "FATAL: MPFR256 ellipsoid positivity failed\n");
        std::exit(1);
    }

    HALF_ABS_LAM1 = mhl1.to_boost();
    HALF_ABS_LAM2 = mhl2.to_boost();
    HALF_ABS_LAM3 = mhl3.to_boost();
    ELLIPSOID_RHS = mell.to_boost();
    TAN_PI_7 = mtan.to_boost();

    /* Circulant DFT constants 4*sin^2(pi*s*k/7) from 256-bit MPFR */
    for (int k = 1; k <= 3; k++) {
        for (int s = 1; s <= 3; s++) {
            int idx = (s * k) % 7;
            if (idx > 3) idx = 7 - idx;
            MIV midx, mang, ms, ms2, m4s2;
            midx.set_ui((unsigned long)idx);
            miv_mul(tmp, midx, mpi);
            miv_div_pos(mang, tmp, m7);
            miv_sin_exact(ms, mang);
            miv_mul(ms2, ms, ms);
            miv_mul(m4s2, m4, ms2);
            FOUR_SIN2_SK[k - 1][s - 1] = m4s2.to_boost();
        }
    }

    /* Theorem 1 in 256-bit MPFR: [(2/7)csc(pi/7) + 1/6]^3 < 9/16 */
    MIV m2csc1_7, m1_6, mlhs, mlhs2, mlhs3, m9_16;
    miv_mul(tmp, m2, csc1); miv_div_pos(m2csc1_7, tmp, m7);
    miv_div_pos(m1_6, m1, m6);
    miv_add(mlhs, m2csc1_7, m1_6);
    miv_mul(mlhs2, mlhs, mlhs);
    miv_mul(mlhs3, mlhs2, mlhs);
    miv_div_pos(m9_16, m9, m16);
    if (!mpfr_less_p(mlhs3.hi, m9_16.lo)) {
        std::fprintf(stderr, "FATAL: MPFR256 Theorem 1 failed\n");
        std::exit(1);
    }

    /* Analytic Jensen mass floor m_i > 0.046 in 256-bit MPFR:
     * sqrt(2)*(1 - X_FLOOR)^(3/2) > (4/7)*csc(pi/7) */
    MIV mx, m1mx, msq1mx, m1mx32, mL0_floor, m4csc1_7;
    mx.set_d(X_FLOOR);
    miv_sub(m1mx, m1, mx);
    miv_sqrt(msq1mx, m1mx);
    miv_mul(m1mx32, m1mx, msq1mx);
    miv_mul(mL0_floor, msqrt2, m1mx32);
    miv_mul(tmp, m4, csc1);
    miv_div_pos(m4csc1_7, tmp, m7);
    if (!mpfr_greater_p(mL0_floor.lo, m4csc1_7.hi)) {
        std::fprintf(stderr, "FATAL: MPFR256 Jensen mass floor failed at X_FLOOR=%.6f\n", X_FLOOR);
        std::exit(1);
    }

    mpfr_printf("MPFR-256 Theorem 1   : [(2/7)csc(pi/7)+1/6]^3 = %.30Rf (strictly < 0.5625)\n", mlhs3.hi);
    mpfr_printf("MPFR-256 R(reg7) eigs: mu1=%.20Rf, mu2=%.20Rf, mu3=%.20Rf\n", mu1.lo, mu2.hi, mu3.hi);
    mpfr_printf("MPFR-256 Mass floor  : sqrt(2)*(1-%.4f)^(3/2) >= %.20Rf > (4/7)csc(pi/7) <= %.20Rf\n",
                X_FLOOR, mL0_floor.lo, m4csc1_7.hi);

    /* Independent Boost.Interval hardware-rounding & trig self-test against 256-bit MPFR */
    {
        RoundGuard rg;
        /* Verify hardware directed rounding is truly active (not optimized away by compiler) */
        volatile double one_v = 1.0, three_v = 3.0, tiny_v = 1.0e-25, two_v = 2.0;
        double one_d = one_v, three_d = three_v, tiny_d = tiny_v, two_d = two_v;
        IV third = IV(one_d) / IV(three_d);
        IV one_plus_tiny = IV(one_d) + IV(tiny_d);
        IV sq2 = bn::sqrt(IV(two_d));
        if (!(third.lower() < third.upper() &&
              one_plus_tiny.lower() == 1.0 && one_plus_tiny.upper() > 1.0 &&
              sq2.lower() < sq2.upper() &&
              mpfr_cmp_d(msqrt2.lo, sq2.lower()) >= 0 && mpfr_cmp_d(msqrt2.hi, sq2.upper()) <= 0)) {
            std::fprintf(stderr, "FATAL: Boost.Interval hardware directed rounding self-test FAILED!\n");
            std::exit(1);
        }

        mpfr_t mxp, msp, mcp;
        mpfr_inits2(PREC, mxp, msp, mcp, (mpfr_ptr)0);
        for (int i = -158; i <= 649; i++) {
            double x = i * 0.01;
            double y = std::min(x + 0.01, 6.50);
            IV si = iv_sin(IV(x, y));
            IV ci = iv_cos(IV(x, y));
            for (int s = 0; s <= 4; s++) {
                double t = x + (y - x) * (0.25 * s);
                mpfr_set_d(mxp, t, MPFR_RNDN);
                mpfr_sin(msp, mxp, MPFR_RNDN);
                mpfr_cos(mcp, mxp, MPFR_RNDN);
                if (!(mpfr_cmp_d(msp, si.lower()) >= 0 && mpfr_cmp_d(msp, si.upper()) <= 0 &&
                      mpfr_cmp_d(mcp, ci.lower()) >= 0 && mpfr_cmp_d(mcp, ci.upper()) <= 0)) {
                    std::fprintf(stderr, "FATAL: Boost.Interval trig enclosure failed vs MPFR256 at t=%.6f\n", t);
                    std::exit(1);
                }
            }
        }
        mpfr_clears(mxp, msp, mcp, (mpfr_ptr)0);
    }

    /* Audit C99 scalar poly_sin_small / poly_cos_small against 256-bit MPFR on 1,000,000 points */
    auto c99_sin = [](double x) {
        double u = (x <= 1.58) ? x : (x <= 4.72) ? (3.141592653589793116 - x) : (x - 6.283185307179586232);
        double u2 = u * u, acc = 0.0;
        const double ds[9] = {342, 272, 210, 156, 110, 72, 42, 20, 6};
        for (double d : ds) acc = (1.0 - acc) * u2 / d;
        return u * (1.0 - acc);
    };
    auto c99_cos = [](double x) {
        double u = (x <= 1.58) ? x : (x <= 4.72) ? (3.141592653589793116 - x) : (x - 6.283185307179586232);
        double u2 = u * u, acc = 0.0;
        const double ds[9] = {306, 240, 182, 132, 90, 56, 30, 12, 2};
        for (double d : ds) acc = (1.0 - acc) * u2 / d;
        double v = 1.0 - acc;
        return (x > 1.58 && x <= 4.72) ? -v : v;
    };
    {
        mpfr_t mxp, mt, md;
        mpfr_inits2(PREC, mxp, mt, md, (mpfr_ptr)0);
        double max_es = 0.0, max_ec = 0.0;
        const int N = 1000000;
        for (int k = 0; k <= N; k++) {
            double x = -1.58 + (6.50 + 1.58) * (double)k / (double)N;
            mpfr_set_d(mxp, x, MPFR_RNDN);
            mpfr_sin(mt, mxp, MPFR_RNDN);
            mpfr_sub_d(md, mt, c99_sin(x), MPFR_RNDN);
            double es = std::fabs(mpfr_get_d(md, MPFR_RNDU));
            if (es > max_es) max_es = es;
            mpfr_cos(mt, mxp, MPFR_RNDN);
            mpfr_sub_d(md, mt, c99_cos(x), MPFR_RNDN);
            double ec = std::fabs(mpfr_get_d(md, MPFR_RNDU));
            if (ec > max_ec) max_ec = ec;
        }
        mpfr_clears(mxp, mt, md, (mpfr_ptr)0);
        if (!(max_es < 5.0e-14 && max_ec < 5.0e-14)) {
            std::fprintf(stderr, "FATAL: C99 poly trig audit failed!\n");
            std::exit(1);
        }
        std::printf("MPFR-256 1M-point C99 trig audit: max|sin err|=%.3e, max|cos err|=%.3e << TRIG_PAD=5e-14\n",
                    max_es, max_ec);
    }
    std::printf("Boost.Interval hardware-rounding & MPFR-256 self-tests: PASSED\n");
}

#define SPLIT_DEPTH 10
#define MAX_TASKS (1 << SPLIT_DEPTH)

struct Task { IV Z[6]; };
static Task g_tasks[MAX_TASKS];
static int g_num_tasks = 0;
static std::atomic<int> g_next_task{0};
static std::atomic<int> g_done_tasks{0};
static std::mutex g_log_mtx;

static void build_tasks(const IV Z[6], int d) {
    if (d == SPLIT_DEPTH) {
        for (int a = 0; a < 6; a++) g_tasks[g_num_tasks].Z[a] = Z[a];
        g_num_tasks++;
        return;
    }
    int widest = 0;
    double max_w = Z[0].upper() - Z[0].lower();
    for (int a = 1; a < 6; a++) {
        double w = Z[a].upper() - Z[a].lower();
        if (w > max_w) { max_w = w; widest = a; }
    }
    double mid = 0.5 * (Z[widest].lower() + Z[widest].upper());
    IV Z_l[6], Z_r[6];
    for (int a = 0; a < 6; a++) { Z_l[a] = Z[a]; Z_r[a] = Z[a]; }
    Z_l[widest] = IV(Z[widest].lower(), mid);
    Z_r[widest] = IV(mid, Z[widest].upper());
    build_tasks(Z_l, d + 1);
    build_tasks(Z_r, d + 1);
}

int main(int argc, char **argv) {
    int nthreads = 0;
    if (argc >= 2) nthreads = std::atoi(argv[1]);
    if (nthreads <= 0) {
        long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
        nthreads = (ncpu > 0) ? (int)ncpu : 8;
    }
    if (nthreads > 256) nthreads = 256;

    init_and_certify_with_mpfr256();

    double R1_HI, Y1_HI, R2_HI, R3_HI;
    {
        RoundGuard rg;
        IV R1 = bn::sqrt(ELLIPSOID_RHS / HALF_ABS_LAM1);
        IV Y1 = TAN_PI_7 * R1;
        IV R2 = bn::sqrt(ELLIPSOID_RHS / HALF_ABS_LAM2);
        IV R3 = bn::sqrt(ELLIPSOID_RHS / HALF_ABS_LAM3);
        R1_HI = R1.upper();
        Y1_HI = Y1.upper();
        R2_HI = R2.upper();
        R3_HI = R3.upper();
    }

    std::printf("Root box E_7 / D_7: x1 in [0, %.17g] (%a), y1 in [0, %.17g] (%a), x2,y2 in [+-%.17g] (%a), x3,y3 in [+-%.17g] (%a)\n",
                R1_HI, R1_HI, Y1_HI, Y1_HI, R2_HI, R2_HI, R3_HI, R3_HI);
    std::printf("Launching %d worker threads across %d subtrees (Boost.Interval hardware rounding)...\n",
                nthreads, 1 << SPLIT_DEPTH);

    IV root[6] = {
        IV(0.0, R1_HI),
        IV(0.0, Y1_HI),
        IV(-R2_HI, R2_HI),
        IV(-R2_HI, R2_HI),
        IV(-R3_HI, R3_HI),
        IV(-R3_HI, R3_HI)
    };

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    build_tasks(root, 0);

    std::vector<Stats> wstats(nthreads);
    std::vector<uint8_t> wok(nthreads, 1);
    std::vector<std::thread> threads;
    threads.reserve(nthreads);

    for (int t = 0; t < nthreads; t++) {
        threads.emplace_back([t, &wstats, &wok]() {
            while (true) {
                int idx = g_next_task.fetch_add(1);
                if (idx >= g_num_tasks) break;
                bool sub_ok = certify_box(g_tasks[idx].Z, SPLIT_DEPTH, nullptr, wstats[t]);
                int done = g_done_tasks.fetch_add(1) + 1;
                if ((done % 64) == 0 || done == g_num_tasks) {
                    std::lock_guard<std::mutex> lk(g_log_mtx);
                    std::fprintf(stderr, "  Progress: %4d / %4d subtrees certified...\n", done, g_num_tasks);
                }
                if (!sub_ok) {
                    wok[t] = 0;
                    break;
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
        tot.pruned_ellipsoid += wstats[t].pruned_ellipsoid;
        tot.pruned_mass += wstats[t].pruned_mass;
        tot.cert1_wang += wstats[t].cert1_wang;
        tot.cert2_cycle += wstats[t].cert2_cycle;
        if (wstats[t].max_depth > tot.max_depth) tot.max_depth = wstats[t].max_depth;
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    uint64_t tot_leaves = tot.pruned_sector + tot.pruned_ellipsoid + tot.pruned_mass
                        + tot.cert1_wang + tot.cert2_cycle;
    int done_final = g_done_tasks.load();
    bool forest_ok = (g_num_tasks == MAX_TASKS)
                  && (done_final == g_num_tasks)
                  && (tot_leaves >= (uint64_t)g_num_tasks)
                  && (tot.visited == 2ULL * tot_leaves - (uint64_t)g_num_tasks);
    if (!forest_ok) {
        std::fprintf(stderr, "FATAL: post-run integrity audit failed (done=%d/%d, V=%llu, 2L-N=%llu)\n",
                     done_final, g_num_tasks, (unsigned long long)tot.visited,
                     (unsigned long long)(2ULL * tot_leaves - (uint64_t)g_num_tasks));
        all_ok = false;
    }

    std::printf("\n======================================================================\n");
    std::printf("BOOST.INTERVAL + MPFR-256 VERIFICATION: %s (elapsed: %.3f s across %d threads)\n",
                all_ok ? "100% CERTIFIED!" : "FAILED", elapsed, nthreads);
    std::printf("  Subtrees certified      : %d / %d\n", done_final, g_num_tasks);
    std::printf("  Total nodes visited     : %llu\n", (unsigned long long)tot.visited);
    std::printf("  Pruned (D7 sector)      : %llu\n", (unsigned long long)tot.pruned_sector);
    std::printf("  Pruned (E7 ellipsoid)   : %llu\n", (unsigned long long)tot.pruned_ellipsoid);
    std::printf("  Pruned (mass floor/cap) : %llu\n", (unsigned long long)tot.pruned_mass);
    std::printf("  Cert 1 (Wang f16<=3/8)  : %llu\n", (unsigned long long)tot.cert1_wang);
    std::printf("  Cert 2 (F12 7-cycle)    : %llu\n", (unsigned long long)tot.cert2_cycle);
    std::printf("  Max tree depth          : %d\n", tot.max_depth);
    std::printf("  Integrity audit         : %s (V=2L-N_sub: %llu=%llu)\n",
                forest_ok ? "PASSED" : "FAILED",
                (unsigned long long)tot.visited,
                (unsigned long long)(2ULL * tot_leaves - (uint64_t)g_num_tasks));
    std::printf("======================================================================\n");

    return all_ok ? 0 : 1;
}
