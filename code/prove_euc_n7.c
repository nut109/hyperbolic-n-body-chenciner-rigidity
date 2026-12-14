#define _POSIX_C_SOURCE 200809L
/*
 * prove_euc_n7.c
 *
 * Minimal, self-contained, zero-dependency C11 outward-rounded IEEE-754
 * interval-arithmetic verifier for Chenciner's Problem at n = 7
 * (Newtonian centered co-circular central configurations).
 *
 * Certified certificates used:
 *   - Global reductions: D7 fundamental sector, spectral ellipsoid E7,
 *     mass cap m_i < 0.5, and analytic Jensen mass floor m_i > 0.046
 *     (from 4*lambda >= sqrt(2)*(1 - m_i)^(3/2) and lambda < (1/7)csc(pi/7)).
 *   - Cert 1 (Wang's functional): f_{16}(m, hat_theta) <= 3/8 via exact
 *     6x6 Fourier-projected centered quadratic form Q^(16) = U H^(16) U^T.
 *   - Cert 2 (F_{1/12} convexity via 7-cycle resistance): O(h^2) affine angle
 *     predictor + interval mean-value Jacobian + 3-step circulant DFT strong
 *     convexity ball locking ||tilde_theta_m - hat_theta(z)||_2 < rho, then
 *     7-cycle parallel-path effective resistance certifying
 *     D_theta^2 F_{1/12}(Pm, theta) > 0 on [P theta_m, theta_m].
 *
 * Compile (strict IEEE-754, no fast-math, no FMA contraction):
 *   gcc     -std=c11 -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra prove_euc_n7.c -lm -o prove_euc_n7_gcc
 *   clang-8 -std=c11 -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra prove_euc_n7.c -lm -o prove_euc_n7_clang
 *
 * Run (auto-detects all CPU cores, or specify thread count explicitly):
 *   ./prove_euc_n7_gcc
 *   ./prove_euc_n7_clang
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <unistd.h>
#include <pthread.h>

#pragma STDC FP_CONTRACT OFF

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

typedef struct {
    double lo;
    double hi;
} IV;

/*
 * Bit-exact IEEE-754 binary64 outward rounding (-1 ulp / +1 ulp).
 * Self-tested against nextafter() at startup; aborts immediately on any
 * non-finite (Inf/NaN) value so overflow or invalid operations cannot silently pass.
 */
static inline double rd_dn(double x) {
    if (x == 0.0) return -0x1.0p-1074;
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    if ((u & 0x7FF0000000000000ULL) == 0x7FF0000000000000ULL) {
        fprintf(stderr, "FATAL: non-finite IEEE-754 value in rd_dn\n");
        exit(1);
    }
    if ((int64_t)u >= 0) u--; else u++;
    double r;
    memcpy(&r, &u, sizeof(r));
    return r;
}

static inline double rd_up(double x) {
    if (x == 0.0) return 0x1.0p-1074;
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    if ((u & 0x7FF0000000000000ULL) == 0x7FF0000000000000ULL) {
        fprintf(stderr, "FATAL: non-finite IEEE-754 value in rd_up\n");
        exit(1);
    }
    if ((int64_t)u >= 0) u++; else u--;
    double r;
    memcpy(&r, &u, sizeof(r));
    return r;
}

static inline IV iv_pt(double x) { IV r = {x, x}; return r; }
static inline IV iv_make(double lo, double hi) { IV r = {lo, hi}; return r; }
static inline IV iv_add(IV a, IV b) { return iv_make(rd_dn(a.lo + b.lo), rd_up(a.hi + b.hi)); }
static inline IV iv_sub(IV a, IV b) { return iv_make(rd_dn(a.lo - b.hi), rd_up(a.hi - b.lo)); }
static inline IV iv_neg(IV a) { return iv_make(-a.hi, -a.lo); }

static inline IV iv_mul(IV a, IV b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    double lo = p1;
    if (p2 < lo) lo = p2;
    if (p3 < lo) lo = p3;
    if (p4 < lo) lo = p4;
    double hi = p1;
    if (p2 > hi) hi = p2;
    if (p3 > hi) hi = p3;
    if (p4 > hi) hi = p4;
    return iv_make(rd_dn(lo), rd_up(hi));
}

static inline IV iv_sq(IV a) {
    if (a.lo >= 0.0) return iv_make(rd_dn(a.lo * a.lo), rd_up(a.hi * a.hi));
    if (a.hi <= 0.0) return iv_make(rd_dn(a.hi * a.hi), rd_up(a.lo * a.lo));
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return iv_make(0.0, rd_up(m * m));
}

static inline IV iv_div(IV a, IV b) {
    if (b.lo <= 0.0 && 0.0 <= b.hi) {
        fprintf(stderr, "FATAL: division by zero-containing interval [%.17g, %.17g]\n", b.lo, b.hi);
        exit(1);
    }
    return iv_mul(a, iv_make(rd_dn(1.0 / b.hi), rd_up(1.0 / b.lo)));
}

static inline IV iv_sqrt(IV a) {
    if (a.lo < 0.0) {
        fprintf(stderr, "FATAL: sqrt of negative interval [%.17g, %.17g]\n", a.lo, a.hi);
        exit(1);
    }
    return iv_make((a.lo == 0.0) ? 0.0 : rd_dn(sqrt(a.lo)), rd_up(sqrt(a.hi)));
}

/* Rigorous enclosure of pi and multiples */
static const double PI_LO = 3.141592653589793116; /* < pi */
static const double PI_HI = 3.141592653589793560; /* > pi */
static IV PI_IV, TWO_PI_IV, HALF_PI_IV, THREE_HALF_PI_IV;

/*
 * Wilkinson-certified 10-term alternating Taylor polynomials for sin/cos on
 * x in [-1.58, 6.50] (reduced argument |u| <= 1.58; zero reliance on libm sin/cos):
 *   - poly_sin_small (degree 19): truncation <= 1.58^21 / 21! < 3.0e-16;
 *   - poly_cos_small (degree 18): truncation <= 1.58^20 / 20! < 3.9e-15;
 *   - Range reduction shift (|C_pi - pi| < 1.3e-16, |C_2pi - 2pi| < 2.5e-16,
 *     plus 0.5 ulp(6.5) < 4.5e-16): <= 7.0e-16;
 *   - Horner IEEE-754 binary64 rounding across 9 stages on |u| <= 1.58: < 2.0e-15;
 *   - Total worst-case error < 7.0e-15 << TRIG_PAD = 5.0e-14 (>7x safety margin).
 */
static const double TRIG_PAD = 5.0e-14;

static inline double poly_sin_small(double u) {
    double u2 = u * u, acc = 0.0;
    acc = (1.0 - acc) * u2 / 342.0;
    acc = (1.0 - acc) * u2 / 272.0;
    acc = (1.0 - acc) * u2 / 210.0;
    acc = (1.0 - acc) * u2 / 156.0;
    acc = (1.0 - acc) * u2 / 110.0;
    acc = (1.0 - acc) * u2 / 72.0;
    acc = (1.0 - acc) * u2 / 42.0;
    acc = (1.0 - acc) * u2 / 20.0;
    acc = (1.0 - acc) * u2 / 6.0;
    return u * (1.0 - acc);
}

static inline double poly_cos_small(double u) {
    double u2 = u * u, acc = 0.0;
    acc = (1.0 - acc) * u2 / 306.0;
    acc = (1.0 - acc) * u2 / 240.0;
    acc = (1.0 - acc) * u2 / 182.0;
    acc = (1.0 - acc) * u2 / 132.0;
    acc = (1.0 - acc) * u2 / 90.0;
    acc = (1.0 - acc) * u2 / 56.0;
    acc = (1.0 - acc) * u2 / 30.0;
    acc = (1.0 - acc) * u2 / 12.0;
    acc = (1.0 - acc) * u2 / 2.0;
    return 1.0 - acc;
}

static inline void scalar_sin_bounds(double x, double *lo, double *hi) {
    double v = (x <= 1.58) ? poly_sin_small(x) :
               (x <= 4.72) ? poly_sin_small(3.141592653589793116 - x) :
                             poly_sin_small(x - 6.283185307179586232);
    *lo = rd_dn(v - TRIG_PAD);
    *hi = rd_up(v + TRIG_PAD);
}

static inline void scalar_cos_bounds(double x, double *lo, double *hi) {
    double v = (x <= 1.58) ? poly_cos_small(x) :
               (x <= 4.72) ? -poly_cos_small(3.141592653589793116 - x) :
                             poly_cos_small(x - 6.283185307179586232);
    *lo = rd_dn(v - TRIG_PAD);
    *hi = rd_up(v + TRIG_PAD);
}

static inline IV iv_sin(IV I) {
    if (I.lo < -1.58 || I.hi > 6.50 || I.lo > I.hi) {
        fprintf(stderr, "FATAL: iv_sin domain [%.17g, %.17g]\n", I.lo, I.hi);
        exit(1);
    }
    double l1, h1, l2, h2;
    scalar_sin_bounds(I.lo, &l1, &h1);
    scalar_sin_bounds(I.hi, &l2, &h2);
    double lo = (l1 < l2) ? l1 : l2, hi = (h1 > h2) ? h1 : h2;
    /* All stationary points of sin in [-1.58, 6.50]: -pi/2, +pi/2, 3*pi/2 */
    if (I.lo <= -HALF_PI_IV.lo && -HALF_PI_IV.hi <= I.hi) lo = -1.0;
    if (I.lo <= HALF_PI_IV.hi && HALF_PI_IV.lo <= I.hi) hi = 1.0;
    if (I.lo <= THREE_HALF_PI_IV.hi && THREE_HALF_PI_IV.lo <= I.hi) lo = -1.0;
    if (lo < -1.0) lo = -1.0;
    if (hi > 1.0) hi = 1.0;
    return iv_make(lo, hi);
}

static inline IV iv_cos(IV I) {
    if (I.lo < -1.58 || I.hi > 6.50 || I.lo > I.hi) {
        fprintf(stderr, "FATAL: iv_cos domain [%.17g, %.17g]\n", I.lo, I.hi);
        exit(1);
    }
    double l1, h1, l2, h2;
    scalar_cos_bounds(I.lo, &l1, &h1);
    scalar_cos_bounds(I.hi, &l2, &h2);
    double lo = (l1 < l2) ? l1 : l2, hi = (h1 > h2) ? h1 : h2;
    /* All stationary points of cos in [-1.58, 6.50]: 0, pi, 2*pi */
    if (I.lo <= PI_IV.hi && PI_IV.lo <= I.hi) lo = -1.0;
    if ((I.lo <= 0.0 && 0.0 <= I.hi) || (I.lo <= TWO_PI_IV.hi && TWO_PI_IV.lo <= I.hi)) hi = 1.0;
    if (lo < -1.0) lo = -1.0;
    if (hi > 1.0) hi = 1.0;
    return iv_make(lo, hi);
}

/* Global certified constants */
static IV SEVEN_IV, INV7_IV;
static IV U_iv[6][7];
static double U_fl[6][7];
static IV HALF_ABS_LAM1, HALF_ABS_LAM2, HALF_ABS_LAM3, ELLIPSOID_RHS, TAN_PI_7;
static IV FOUR_SIN2_SK[3][3];
static double SQRT2_HI, INV_SQRT2_HI;
static double TH_REG_FL[7];
static const double X_FLOOR = 0.046;

/* Monotone enclosure of kappa(phi) = (2 - t^2)/(8 t^3) + 1/6 - t^2/3, strictly decreasing in t = sin(phi) in (0, 1] */
static inline IV iv_kappa_F12(IV Phi) {
    IV t = iv_sin(Phi);
    if (t.lo <= 0.0) { fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_kappa_F12\n"); exit(1); }
    IV th = iv_pt(t.hi), t2h = iv_sq(th);
    IV val_lo = iv_sub(
        iv_add(iv_div(iv_sub(iv_pt(2.0), t2h), iv_mul(iv_pt(8.0), iv_mul(t2h, th))),
               iv_div(iv_pt(1.0), iv_pt(6.0))),
        iv_div(t2h, iv_pt(3.0))
    );
    IV tl = iv_pt(t.lo), t2l = iv_sq(tl);
    IV val_hi = iv_sub(
        iv_add(iv_div(iv_sub(iv_pt(2.0), t2l), iv_mul(iv_pt(8.0), iv_mul(t2l, tl))),
               iv_div(iv_pt(1.0), iv_pt(6.0))),
        iv_div(t2l, iv_pt(3.0))
    );
    return iv_make(val_lo.lo, val_hi.hi);
}

/* Monotone enclosure of f2(phi) = (2 - t^2)/(8 t^3), strictly decreasing in t = sin(phi) in (0, 1] */
static inline IV iv_f2_newton(IV Phi) {
    IV t = iv_sin(Phi);
    if (t.lo <= 0.0) { fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_f2_newton\n"); exit(1); }
    IV th = iv_pt(t.hi), t2h = iv_sq(th);
    double lo = iv_div(iv_sub(iv_pt(2.0), t2h), iv_mul(iv_pt(8.0), iv_mul(t2h, th))).lo;
    IV tl = iv_pt(t.lo), t2l = iv_sq(tl);
    double hi = iv_div(iv_sub(iv_pt(2.0), t2l), iv_mul(iv_pt(8.0), iv_mul(t2l, tl))).hi;
    return iv_make(lo, hi);
}

/* Enclose sum_{j=0}^6 delta_m_j * vec[j] = sum_{a=0}^5 dZ[a] * (sum_{j=0}^6 U[a][j] * vec[j]) */
static inline IV dot_dM_vec(const IV dZ[6], const IV vec[7]) {
    double tot_lo = 0.0, tot_hi = 0.0;
    for (int a = 0; a < 6; a++) {
        IV proj = iv_mul(U_iv[a][0], vec[0]);
        for (int j = 1; j < 7; j++) proj = iv_add(proj, iv_mul(U_iv[a][j], vec[j]));
        IV term = iv_mul(dZ[a], proj);
        tot_lo = rd_dn(tot_lo + term.lo);
        tot_hi = rd_up(tot_hi + term.hi);
    }
    return iv_make(tot_lo, tot_hi);
}

/*
 * Non-rigorous float Newton solver + linear sensitivity K = -A_6x6^{-1} (B_6x7 U^T).
 * Used ONLY to propose candidate parameters (th_fl, K_fl); every mathematical claim
 * is rigorously verified in outward-rounded interval arithmetic below.
 */
static void solve_theta_and_K_fl(const double m_fl[7], const double *init_th, int max_iters,
                                 double out_th[7], double out_K[6][6]) {
    if (init_th != NULL) {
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
                double s = sin(phi), c = cos(phi);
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
        for (int r = 0; r < 6; r++) if (fabs(g[r]) > max_g) max_g = fabs(g[r]);
        if (max_g < 1e-13) break;

        for (int r = 0; r < 6; r++) A[r][6] = -g[r];
        bool sing = false;
        for (int col = 0; col < 6; col++) {
            int piv = col;
            for (int r = col + 1; r < 6; r++) if (fabs(A[r][col]) > fabs(A[piv][col])) piv = r;
            if (fabs(A[piv][col]) < 1e-14) { sing = true; break; }
            if (piv != col) {
                for (int j = col; j <= 6; j++) { double tmp = A[col][j]; A[col][j] = A[piv][j]; A[piv][j] = tmp; }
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
                        u2 += 0.5 * m_fl[i] * m_fl[j] / sin(0.5 * (th2[j] - th2[i]));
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
            double s = sin(phi), c = cos(phi), invs = 1.0 / s;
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
        for (int r = col + 1; r < 6; r++) if (fabs(M[r][col]) > fabs(M[piv][col])) piv = r;
        if (fabs(M[piv][col]) < 1e-13) { sing = true; break; }
        if (piv != col) {
            for (int j = col; j < 12; j++) { double tmp = M[col][j]; M[col][j] = M[piv][j]; M[piv][j] = tmp; }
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

typedef struct {
    uint64_t visited;
    uint64_t pruned_sector;
    uint64_t pruned_ellipsoid;
    uint64_t pruned_mass;
    uint64_t cert1_wang;
    uint64_t cert2_cycle;
    int max_depth;
} Stats;

static bool certify_box(const IV Z[6], int depth, const double *parent_th, Stats *st) {
    st->visited++;
    if (depth > st->max_depth) st->max_depth = depth;

    /* 1. D7 fundamental sector: 0 <= y1 <= tan(pi/7) * x1 */
    if (Z[1].lo > rd_up(TAN_PI_7.hi * Z[0].hi)) {
        st->pruned_sector++;
        return true;
    }

    /* 2. Global spectral ellipsoid E_7 */
    IV e_val = iv_add(
        iv_mul(HALF_ABS_LAM1, iv_add(iv_sq(Z[0]), iv_sq(Z[1]))),
        iv_add(
            iv_mul(HALF_ABS_LAM2, iv_add(iv_sq(Z[2]), iv_sq(Z[3]))),
            iv_mul(HALF_ABS_LAM3, iv_add(iv_sq(Z[4]), iv_sq(Z[5])))
        )
    );
    if (e_val.lo >= ELLIPSOID_RHS.hi) {
        st->pruned_ellipsoid++;
        return true;
    }

    /* 3. Midpoint & centered mass intervals */
    double z_mid[6];
    IV dZ[6];
    double box_max_w = 0.0;
    for (int a = 0; a < 6; a++) {
        z_mid[a] = 0.5 * (Z[a].lo + Z[a].hi);
        dZ[a] = iv_sub(Z[a], iv_pt(z_mid[a]));
        double w = Z[a].hi - Z[a].lo;
        if (w > box_max_w) box_max_w = w;
    }

    IV M_mid[7], M_box[7];
    double m_fl[7];
    for (int j = 0; j < 7; j++) {
        IV mm = INV7_IV, dm = iv_pt(0.0);
        double mf = 1.0 / 7.0;
        for (int a = 0; a < 6; a++) {
            mm = iv_add(mm, iv_mul(iv_pt(z_mid[a]), U_iv[a][j]));
            dm = iv_add(dm, iv_mul(dZ[a], U_iv[a][j]));
            mf += z_mid[a] * U_fl[a][j];
        }
        M_mid[j] = mm;
        M_box[j] = iv_add(mm, dm);
        m_fl[j] = (mf > 1e-4) ? mf : 1e-4;
    }

    for (int j = 0; j < 7; j++) {
        if (M_box[j].hi <= X_FLOOR || M_box[j].lo >= 0.5) {
            st->pruned_mass++;
            return true;
        }
    }

    double th_fl[7];
    double K_fl[6][6];
    int niters = (parent_th != NULL && box_max_w < 0.03) ? 4 : 20;
    solve_theta_and_K_fl(m_fl, parent_th, niters, th_fl, K_fl);

    bool valid_th = (th_fl[0] > 1e-5 && th_fl[5] < TWO_PI_IV.lo - 1e-5);
    for (int r = 0; r < 5; r++) if (th_fl[r+1] <= th_fl[r] + 1e-5) valid_th = false;

    if (valid_th) {
        /* ==================================================================
         * CERTIFICATE 1: Wang's functional f_{16}(m, hat_th) <= 3/8 = 0.375
         * Exact 6x6 Fourier-projected centered quadratic form Q^(16) = U H^(16) U^T
         * ================================================================== */
        double f16_fl = 0.0;
        for (int i = 0; i < 7; i++) {
            for (int j = i + 1; j < 7; j++) {
                double r = 2.0 * sin(0.5 * (th_fl[j] - th_fl[i]));
                f16_fl += m_fl[i] * m_fl[j] * (1.0 / r + 0.0625 * r * r);
            }
        }
        if (f16_fl < 0.3755) {
            IV H16[7][7];
            for (int i = 0; i < 7; i++) {
                H16[i][i] = iv_pt(0.0);
                for (int j = i + 1; j < 7; j++) {
                    IV th_j = (j == 6) ? TWO_PI_IV : iv_pt(th_fl[j]);
                    IV phi = iv_div(iv_sub(th_j, iv_pt(th_fl[i])), iv_pt(2.0));
                    IV r_iv = iv_mul(iv_pt(2.0), iv_sin(phi));
                    IV val = iv_add(iv_div(iv_pt(1.0), r_iv), iv_div(iv_sq(r_iv), iv_pt(16.0)));
                    H16[i][j] = H16[j][i] = val;
                }
            }
            IV c0 = iv_pt(0.0);
            IV HM_mid[7];
            for (int i = 0; i < 7; i++) HM_mid[i] = iv_pt(0.0);
            for (int i = 0; i < 7; i++) {
                for (int j = i + 1; j < 7; j++) {
                    c0 = iv_add(c0, iv_mul(iv_mul(M_mid[i], M_mid[j]), H16[i][j]));
                    HM_mid[i] = iv_add(HM_mid[i], iv_mul(H16[i][j], M_mid[j]));
                    HM_mid[j] = iv_add(HM_mid[j], iv_mul(H16[i][j], M_mid[i]));
                }
            }
            IV c1 = dot_dM_vec(dZ, HM_mid);

            IV HU[7][6];
            for (int i = 0; i < 7; i++) {
                for (int b = 0; b < 6; b++) {
                    IV s = iv_pt(0.0);
                    for (int j = 0; j < 7; j++) {
                        if (j != i) s = iv_add(s, iv_mul(H16[i][j], U_iv[b][j]));
                    }
                    HU[i][b] = s;
                }
            }
            IV c2 = iv_pt(0.0);
            for (int a = 0; a < 6; a++) {
                IV q_aa = iv_pt(0.0);
                for (int i = 0; i < 7; i++) q_aa = iv_add(q_aa, iv_mul(U_iv[a][i], HU[i][a]));
                c2 = iv_add(c2, iv_mul(iv_pt(0.5), iv_mul(q_aa, iv_sq(dZ[a]))));
                for (int b = a + 1; b < 6; b++) {
                    IV q_ab = iv_pt(0.0);
                    for (int i = 0; i < 7; i++) q_ab = iv_add(q_ab, iv_mul(U_iv[a][i], HU[i][b]));
                    c2 = iv_add(c2, iv_mul(q_ab, iv_mul(dZ[a], dZ[b])));
                }
            }

            IV f16_box = iv_add(iv_add(c0, c1), c2);
            if (f16_box.hi <= 0.375) {
                st->cert1_wang++;
                return true;
            }
        }

        /* ==================================================================
         * CERTIFICATE 2: F_{1/12} Convexity on [P theta_m, theta_m] via
         * O(h^2) Affine Angle Predictor + Mean-Value Jacobian + 3-Step Circulant
         * Strong Convexity Ball + 7-Cycle Parallel-Path Effective Resistance
         * ================================================================== */
        bool all_pos = true;
        for (int j = 0; j < 7; j++) if (M_box[j].lo <= 1e-4) all_pos = false;

        if (all_pos) {
            double K7[7][6];
            for (int r = 0; r < 6; r++)
                for (int a = 0; a < 6; a++) K7[r][a] = K_fl[r][a];
            for (int a = 0; a < 6; a++) K7[6][a] = 0.0;

            IV Phi_hat_mid[7][7];
            IV Phi_hat_box[7][7];
            bool hat_ordered = true;
            for (int i = 0; i < 7 && hat_ordered; i++) {
                for (int j = i + 1; j < 7; j++) {
                    IV th_j_mid = (j == 6) ? TWO_PI_IV : iv_pt(th_fl[j]);
                    IV diff_mid = iv_sub(th_j_mid, iv_pt(th_fl[i]));
                    IV diff_dZ = iv_pt(0.0);
                    for (int a = 0; a < 6; a++) {
                        IV k_diff = iv_sub(iv_pt(K7[j][a]), iv_pt(K7[i][a]));
                        diff_dZ = iv_add(diff_dZ, iv_mul(k_diff, dZ[a]));
                    }
                    IV diff_box = iv_add(diff_mid, diff_dZ);
                    if (diff_box.lo <= 2e-5 || diff_box.hi >= TWO_PI_IV.lo - 2e-5) {
                        hat_ordered = false;
                        break;
                    }
                    Phi_hat_mid[i][j] = iv_div(diff_mid, iv_pt(2.0));
                    Phi_hat_box[i][j] = iv_div(diff_box, iv_pt(2.0));
                }
            }

            if (hat_ordered) {
                IV G_mid[7];
                for (int i = 0; i < 7; i++) G_mid[i] = iv_pt(0.0);
                for (int i = 0; i < 7; i++) {
                    for (int j = i + 1; j < 7; j++) {
                        IV p = Phi_hat_mid[i][j];
                        IV s = iv_sin(p), c = iv_cos(p);
                        IV coef = iv_div(c, iv_mul(iv_pt(4.0), iv_sq(s)));
                        IV term = iv_mul(iv_mul(M_mid[i], M_mid[j]), coef);
                        G_mid[i] = iv_add(G_mid[i], term);
                        G_mid[j] = iv_sub(G_mid[j], term);
                    }
                }

                IV J_box[7][6];
                for (int i = 0; i < 7; i++)
                    for (int a = 0; a < 6; a++) J_box[i][a] = iv_pt(0.0);

                double w_fl_steps[3] = {INFINITY, INFINITY, INFINITY};
                for (int i = 0; i < 7; i++) {
                    for (int j = i + 1; j < 7; j++) {
                        IV p_iv = Phi_hat_box[i][j];
                        IV s_iv = iv_sin(p_iv), c_iv = iv_cos(p_iv);
                        IV c1_iv = iv_div(c_iv, iv_mul(iv_pt(4.0), iv_sq(s_iv)));
                        IV f2_iv = iv_f2_newton(p_iv);
                        IV mm_f2 = iv_mul(iv_mul(M_box[i], M_box[j]), f2_iv);

                        int step_s = j - i;
                        if (step_s > 3) step_s = 7 - step_s;
                        double wf = M_box[i].lo * M_box[j].lo * f2_iv.lo;
                        if (wf < w_fl_steps[step_s - 1]) w_fl_steps[step_s - 1] = wf;

                        for (int a = 0; a < 6; a++) {
                            IV mU = iv_add(iv_mul(M_box[i], U_iv[a][j]), iv_mul(M_box[j], U_iv[a][i]));
                            IV k_diff = iv_sub(iv_pt(K7[j][a]), iv_pt(K7[i][a]));
                            IV dj = iv_sub(iv_mul(mU, c1_iv), iv_mul(mm_f2, k_diff));
                            J_box[i][a] = iv_add(J_box[i][a], dj);
                            J_box[j][a] = iv_sub(J_box[j][a], dj);
                        }
                    }
                }

                double g_norm_sq_hi = 0.0;
                for (int i = 0; i < 7; i++) {
                    IV gi = G_mid[i];
                    for (int a = 0; a < 6; a++) gi = iv_add(gi, iv_mul(J_box[i][a], dZ[a]));
                    g_norm_sq_hi = rd_up(g_norm_sq_hi + iv_sq(gi).hi);
                }
                double g_hi = rd_up(sqrt(g_norm_sq_hi > 0.0 ? g_norm_sq_hi : 0.0));

                double alpha_est = INFINITY;
                for (int k = 0; k < 3; k++) {
                    double ak = FOUR_SIN2_SK[k][0].lo * w_fl_steps[0]
                              + FOUR_SIN2_SK[k][1].lo * w_fl_steps[1]
                              + FOUR_SIN2_SK[k][2].lo * w_fl_steps[2];
                    if (ak < alpha_est) alpha_est = ak;
                }
                if (alpha_est < 1e-5) alpha_est = 1e-5;
                double rho_try = 1.18 * g_hi / alpha_est;
                if (rho_try < 1e-9) rho_try = 1e-9;

                bool has_rho = false;
                double dth_pad = 0.0;

                const double mults[2] = {1.0, 1.75};
                for (int mi = 0; mi < 2; mi++) {
                    double rho = rd_up(rho_try * mults[mi]);
                    dth_pad = rd_up(SQRT2_HI * rho);
                    double dphi_pad = rd_up(INV_SQRT2_HI * rho);

                    double w_step_lo[3] = {INFINITY, INFINITY, INFINITY};
                    bool ok_phi = true;
                    for (int i = 0; i < 7 && ok_phi; i++) {
                        for (int j = i + 1; j < 7; j++) {
                            IV p_c = Phi_hat_box[i][j];
                            IV p_iv = iv_make(rd_dn(p_c.lo - dphi_pad), rd_up(p_c.hi + dphi_pad));
                            if (p_iv.lo <= 1e-5 || p_iv.hi >= PI_IV.lo - 1e-5) {
                                ok_phi = false;
                                break;
                            }
                            double f2_lo = iv_f2_newton(p_iv).lo;
                            double w_lo = rd_dn(rd_dn(M_box[i].lo * M_box[j].lo) * f2_lo);
                            if (w_lo <= 0.0) { ok_phi = false; break; }
                            int step_s = j - i;
                            if (step_s > 3) step_s = 7 - step_s;
                            if (w_lo < w_step_lo[step_s - 1]) w_step_lo[step_s - 1] = w_lo;
                        }
                    }
                    if (!ok_phi) continue;

                    double alpha_lo = INFINITY;
                    for (int k = 0; k < 3; k++) {
                        IV ak = iv_add(
                            iv_mul(FOUR_SIN2_SK[k][0], iv_pt(w_step_lo[0])),
                            iv_add(
                                iv_mul(FOUR_SIN2_SK[k][1], iv_pt(w_step_lo[1])),
                                iv_mul(FOUR_SIN2_SK[k][2], iv_pt(w_step_lo[2]))
                            )
                        );
                        if (ak.lo < alpha_lo) alpha_lo = ak.lo;
                    }
                    if (alpha_lo > 0.0 && g_hi < rd_dn(alpha_lo * rho)) {
                        has_rho = true;
                        break;
                    }
                }

                if (has_rho) {
                    IV D0[7][7];
                    for (int i = 0; i < 7; i++) {
                        for (int j = i + 1; j < 7; j++) {
                            IV dc = iv_mul(iv_pt(2.0), Phi_hat_box[i][j]);
                            D0[i][j] = iv_make(rd_dn(dc.lo - dth_pad), rd_up(dc.hi + dth_pad));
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
                            IV arc_at_Pth = (j < 6) ? D0[i + 1][j + 1] : iv_sub(TWO_PI_IV, D0[0][i + 1]);
                            double alo = (arc_at_th.lo < arc_at_Pth.lo) ? arc_at_th.lo : arc_at_Pth.lo;
                            double ahi = (arc_at_th.hi > arc_at_Pth.hi) ? arc_at_th.hi : arc_at_Pth.hi;
                            IV phi_ij = iv_div(iv_make(alo, ahi), iv_pt(2.0));
                            if (phi_ij.lo <= 1e-5 || phi_ij.hi >= PI_IV.lo - 1e-5) {
                                seg_ok = false;
                                break;
                            }
                            IV kap = iv_kappa_F12(phi_ij);
                            if (kap.lo > 0.0) {
                                double wlo = rd_dn(rd_dn(M_prime[i].lo * M_prime[j].lo) * kap.lo);
                                W_pos_lo[i][j] = W_pos_lo[j][i] = wlo;
                            } else {
                                double nwhi = rd_up(rd_up(M_prime[i].hi * M_prime[j].hi) * (-kap.lo));
                                NW_neg_hi[i][j] = NW_neg_hi[j][i] = nwhi;
                                neg_i[num_neg] = i;
                                neg_j[num_neg] = j;
                                num_neg++;
                            }
                        }
                    }

                    if (seg_ok) {
                        if (num_neg == 0) {
                            st->cert2_cycle++;
                            return true;
                        }
                        bool cyc_ok = true;
                        IV invW_hi[7];
                        for (int r = 0; r < 7; r++) {
                            int rn = (r + 1) % 7;
                            if (W_pos_lo[r][rn] <= 0.0) { cyc_ok = false; break; }
                            invW_hi[r] = iv_div(iv_pt(1.0), iv_pt(W_pos_lo[r][rn]));
                        }
                        if (cyc_ok) {
                            IV tot_load = iv_pt(0.0);
                            for (int idx = 0; idx < num_neg; idx++) {
                                int i = neg_i[idx], j = neg_j[idx];
                                IV R1_iv = iv_pt(0.0), R2_iv = iv_pt(0.0);
                                for (int r = 0; r < 7; r++) {
                                    if (r >= i && r < j) R1_iv = iv_add(R1_iv, invW_hi[r]);
                                    else R2_iv = iv_add(R2_iv, invW_hi[r]);
                                }
                                IV r1h = iv_pt(R1_iv.hi), r2h = iv_pt(R2_iv.hi);
                                IV Reff_hi = iv_div(iv_mul(r1h, r2h), iv_add(r1h, r2h));
                                tot_load = iv_add(tot_load, iv_mul(iv_pt(NW_neg_hi[i][j]), Reff_hi));
                            }
                            if (tot_load.hi < 1.0) {
                                st->cert2_cycle++;
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }

    if (depth >= 90) {
        fprintf(stderr, "MAX DEPTH 90 REACHED ON BOX:\n");
        for (int a = 0; a < 6; a++) fprintf(stderr, "  Z[%d] = [%.12g, %.12g]\n", a, Z[a].lo, Z[a].hi);
        return false;
    }

    int widest = 0;
    double max_w = Z[0].hi - Z[0].lo;
    for (int a = 1; a < 6; a++) {
        double w = Z[a].hi - Z[a].lo;
        if (w > max_w) { max_w = w; widest = a; }
    }
    double mid = 0.5 * (Z[widest].lo + Z[widest].hi);
    if (!(Z[widest].lo < mid && mid < Z[widest].hi)) {
        fprintf(stderr, "FATAL: bisection underflow on axis %d\n", widest);
        return false;
    }
    IV Z_left[6], Z_right[6];
    for (int a = 0; a < 6; a++) { Z_left[a] = Z[a]; Z_right[a] = Z[a]; }
    Z_left[widest] = iv_make(Z[widest].lo, mid);
    Z_right[widest] = iv_make(mid, Z[widest].hi);

    return certify_box(Z_left, depth + 1, th_fl, st) && certify_box(Z_right, depth + 1, th_fl, st);
}

/* Fine-grained 1024-task work queue for multi-core servers */
#define SPLIT_DEPTH 10
#define MAX_TASKS (1 << SPLIT_DEPTH)

typedef struct { IV Z[6]; } Task;
static Task g_tasks[MAX_TASKS];
static int g_num_tasks = 0;
static int g_next_task = 0;
static int g_done_tasks = 0;
static pthread_mutex_t g_mutex = PTHREAD_MUTEX_INITIALIZER;

typedef struct { Stats st; bool ok; } WorkerArg;

static void build_tasks(const IV Z[6], int d) {
    if (d == SPLIT_DEPTH) {
        for (int a = 0; a < 6; a++) g_tasks[g_num_tasks].Z[a] = Z[a];
        g_num_tasks++;
        return;
    }
    int widest = 0;
    double max_w = Z[0].hi - Z[0].lo;
    for (int a = 1; a < 6; a++) {
        double w = Z[a].hi - Z[a].lo;
        if (w > max_w) { max_w = w; widest = a; }
    }
    double mid = 0.5 * (Z[widest].lo + Z[widest].hi);
    IV Z_l[6], Z_r[6];
    for (int a = 0; a < 6; a++) { Z_l[a] = Z[a]; Z_r[a] = Z[a]; }
    Z_l[widest] = iv_make(Z[widest].lo, mid);
    Z_r[widest] = iv_make(mid, Z[widest].hi);
    build_tasks(Z_l, d + 1);
    build_tasks(Z_r, d + 1);
}

static void *worker_fn(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    memset(&wa->st, 0, sizeof(Stats));
    wa->ok = true;
    while (1) {
        pthread_mutex_lock(&g_mutex);
        int idx = g_next_task++;
        pthread_mutex_unlock(&g_mutex);
        if (idx >= g_num_tasks) break;

        bool sub_ok = certify_box(g_tasks[idx].Z, SPLIT_DEPTH, NULL, &wa->st);

        pthread_mutex_lock(&g_mutex);
        g_done_tasks++;
        if ((g_done_tasks % 64) == 0 || g_done_tasks == g_num_tasks) {
            fprintf(stderr, "  Progress: %4d / %4d subtrees certified...\n", g_done_tasks, g_num_tasks);
        }
        pthread_mutex_unlock(&g_mutex);

        if (!sub_ok) {
            wa->ok = false;
            break;
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    int nthreads = 0;
    if (argc >= 2) nthreads = atoi(argv[1]);
    if (nthreads <= 0) {
        long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
        nthreads = (ncpu > 0) ? (int)ncpu : 8;
    }
    if (nthreads > 256) nthreads = 256;

    const double test_vals[] = {0.0, -0.0, 1.0, -1.0, 0.375, -0.375, 1e-300, -1e-300, 1e-320, -1e-320, 1e100, -1e100, 3.141592653589793};
    for (size_t i = 0; i < sizeof(test_vals)/sizeof(test_vals[0]); i++) {
        double v = test_vals[i];
        if (rd_dn(v) != nextafter(v, -INFINITY) || rd_up(v) != nextafter(v, INFINITY)) {
            fprintf(stderr, "FATAL: bit-exact outward rounding self-test failed\n");
            return 1;
        }
    }

    PI_IV = iv_make(PI_LO, PI_HI);
    TWO_PI_IV = iv_mul(iv_pt(2.0), PI_IV);
    HALF_PI_IV = iv_div(PI_IV, iv_pt(2.0));
    THREE_HALF_PI_IV = iv_mul(iv_pt(3.0), HALF_PI_IV);
    SEVEN_IV = iv_pt(7.0);
    INV7_IV = iv_div(iv_pt(1.0), SEVEN_IV);

    IV sqrt2_iv = iv_sqrt(iv_pt(2.0));
    SQRT2_HI = sqrt2_iv.hi;
    INV_SQRT2_HI = iv_div(iv_pt(1.0), sqrt2_iv).hi;

    for (int i = 0; i < 7; i++) TH_REG_FL[i] = 2.0 * M_PI * (i + 1) / 7.0;

    /* Trig self-test across full domain [-1.58, 6.49], including -pi/2, 0, pi/2, pi, 3pi/2, 2pi */
    for (int i = -158; i <= 649; i++) {
        double x = i * 0.01;
        double y = (x + 0.01 <= 6.50) ? x + 0.01 : 6.50;
        IV si = iv_sin(iv_make(x, y));
        IV ci = iv_cos(iv_make(x, y));
        for (int s = 0; s <= 4; s++) {
            double t = x + (y - x) * (0.25 * s);
            if (!(si.lo <= sin(t) && sin(t) <= si.hi && ci.lo <= cos(t) && cos(t) <= ci.hi)) {
                fprintf(stderr, "FATAL: polynomial trig self-test failed at t=%.6f\n", t);
                return 1;
            }
        }
    }

    IV sqrt_2_7 = iv_sqrt(iv_div(iv_pt(2.0), SEVEN_IV));
    for (int k = 1; k <= 3; k++) {
        int rcos = 2 * (k - 1), rsin = 2 * (k - 1) + 1;
        for (int j = 0; j < 7; j++) {
            int m_idx = (k * (j + 1)) % 7;
            IV ang = iv_div(iv_mul(TWO_PI_IV, iv_pt((double)m_idx)), SEVEN_IV);
            U_iv[rcos][j] = iv_mul(sqrt_2_7, iv_cos(ang));
            U_iv[rsin][j] = iv_mul(sqrt_2_7, iv_sin(ang));
            U_fl[rcos][j] = sqrt(2.0 / 7.0) * cos(2.0 * M_PI * m_idx / 7.0);
            U_fl[rsin][j] = sqrt(2.0 / 7.0) * sin(2.0 * M_PI * m_idx / 7.0);
        }
    }

    IV csc1 = iv_div(iv_pt(1.0), iv_sin(iv_div(PI_IV, SEVEN_IV)));
    IV csc2 = iv_div(iv_pt(1.0), iv_sin(iv_div(iv_mul(iv_pt(2.0), PI_IV), SEVEN_IV)));
    IV csc3 = iv_div(iv_pt(1.0), iv_sin(iv_div(iv_mul(iv_pt(3.0), PI_IV), SEVEN_IV)));
    IV cos2 = iv_cos(iv_div(iv_mul(iv_pt(2.0), PI_IV), SEVEN_IV));
    IV cos4 = iv_cos(iv_div(iv_mul(iv_pt(4.0), PI_IV), SEVEN_IV));
    IV cos6 = iv_cos(iv_div(iv_mul(iv_pt(6.0), PI_IV), SEVEN_IV));

    IV mu1 = iv_add(iv_mul(csc1, cos2), iv_add(iv_mul(csc2, cos4), iv_mul(csc3, cos6)));
    IV mu2 = iv_add(iv_mul(csc1, cos4), iv_add(iv_mul(csc2, cos6), iv_mul(csc3, cos2)));
    IV mu3 = iv_add(iv_mul(csc1, cos6), iv_add(iv_mul(csc2, cos2), iv_mul(csc3, cos4)));

    /* Certify R(theta_reg) invertibility on 1^perp (theta_m = theta_reg => m = (1/7)*1) */
    if (!(mu1.lo > 0.0 && mu2.hi < 0.0 && mu3.hi < 0.0)) return 1;

    HALF_ABS_LAM1 = iv_div(iv_sub(iv_div(SEVEN_IV, iv_pt(16.0)), mu1), iv_pt(2.0));
    HALF_ABS_LAM2 = iv_div(iv_neg(mu2), iv_pt(2.0));
    HALF_ABS_LAM3 = iv_div(iv_neg(mu3), iv_pt(2.0));
    if (!(HALF_ABS_LAM1.lo > 0.0 && HALF_ABS_LAM2.lo > 0.0 && HALF_ABS_LAM3.lo > 0.0)) return 1;

    ELLIPSOID_RHS = iv_sub(iv_div(csc1, SEVEN_IV), iv_div(iv_pt(5.0), iv_pt(16.0)));
    if (!(ELLIPSOID_RHS.lo > 0.0)) return 1;
    TAN_PI_7 = iv_div(iv_sin(iv_div(PI_IV, SEVEN_IV)), iv_cos(iv_div(PI_IV, SEVEN_IV)));

    for (int k = 1; k <= 3; k++) {
        for (int s = 1; s <= 3; s++) {
            int idx = (s * k) % 7;
            if (idx > 3) idx = 7 - idx;
            IV ang = iv_div(iv_mul(iv_pt((double)idx), PI_IV), SEVEN_IV);
            FOUR_SIN2_SK[k - 1][s - 1] = iv_mul(iv_pt(4.0), iv_sq(iv_sin(ang)));
        }
    }

    /* Theorem 1: [(2/7)csc(pi/7) + 1/6]^3 < 9/16 */
    IV lhs = iv_add(iv_div(iv_mul(iv_pt(2.0), csc1), SEVEN_IV), iv_div(iv_pt(1.0), iv_pt(6.0)));
    IV lhs3 = iv_mul(iv_mul(lhs, lhs), lhs);
    if (!(lhs3.hi < 9.0 / 16.0)) return 1;

    /* Analytic Jensen mass floor m_i > 0.046 (exact threshold 1 - ((2*sqrt(2)/7)csc(pi/7))^(2/3) = 0.04636455...):
     * At q = 0, Lemma 2.3 gives 4*lambda >= L(1 - m_i, 0) = sqrt(2)*(1 - m_i)^(3/2),
     * while lambda < (1/7)*csc(pi/7). Certify sqrt(2)*(1 - X_FLOOR)^(3/2) > (4/7)*csc(pi/7). */
    IV ix = iv_pt(X_FLOOR);
    IV one_m_x = iv_sub(iv_pt(1.0), ix);
    IV L0_floor = iv_mul(sqrt2_iv, iv_mul(one_m_x, iv_sqrt(one_m_x)));
    IV four_Ureg7 = iv_div(iv_mul(iv_pt(4.0), csc1), SEVEN_IV);
    if (!(L0_floor.lo > four_Ureg7.hi)) {
        fprintf(stderr, "FATAL: Jensen mass floor certification failed at X_FLOOR=%.6f\n", X_FLOOR);
        return 1;
    }

    printf("Bit-exact outward rounding & polynomial trig self-tests: PASSED\n");
    printf("R(theta_reg) eigenvalues on 1^perp: mu1 in [%.10f, %.10f], mu2 in [%.10f, %.10f], mu3 in [%.10f, %.10f]\n",
           mu1.lo, mu1.hi, mu2.lo, mu2.hi, mu3.lo, mu3.hi);
    printf("Theorem 1 certified: [(2/7)csc(pi/7) + 1/6]^3 in [%.12f, %.12f] < 0.5625\n", lhs3.lo, lhs3.hi);
    printf("Jensen mass floor certified at m_min=%.4f: sqrt(2)*(1-m_min)^(3/2) >= %.12f > (4/7)csc(pi/7) <= %.12f\n",
           X_FLOOR, L0_floor.lo, four_Ureg7.hi);

    double R1_HI = iv_sqrt(iv_div(ELLIPSOID_RHS, HALF_ABS_LAM1)).hi;
    double Y1_HI = rd_up(TAN_PI_7.hi * R1_HI);
    double R2_HI = iv_sqrt(iv_div(ELLIPSOID_RHS, HALF_ABS_LAM2)).hi;
    double R3_HI = iv_sqrt(iv_div(ELLIPSOID_RHS, HALF_ABS_LAM3)).hi;
    printf("Root box E_7 / D_7: x1 in [0, %.17g] (%a), y1 in [0, %.17g] (%a), x2,y2 in [+-%.17g] (%a), x3,y3 in [+-%.17g] (%a)\n",
           R1_HI, R1_HI, Y1_HI, Y1_HI, R2_HI, R2_HI, R3_HI, R3_HI);
    printf("Launching %d worker threads across %d subtrees...\n", nthreads, 1 << SPLIT_DEPTH);

    IV root[6] = {
        iv_make(0.0, R1_HI),
        iv_make(0.0, Y1_HI),
        iv_make(-R2_HI, R2_HI),
        iv_make(-R2_HI, R2_HI),
        iv_make(-R3_HI, R3_HI),
        iv_make(-R3_HI, R3_HI)
    };

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    build_tasks(root, 0);

    pthread_t *tids = (pthread_t *)calloc((size_t)nthreads, sizeof(pthread_t));
    WorkerArg *wargs = (WorkerArg *)calloc((size_t)nthreads, sizeof(WorkerArg));
    if (!tids || !wargs) {
        fprintf(stderr, "FATAL: OOM allocating thread descriptors\n");
        free(tids); free(wargs);
        return 1;
    }
    for (int t = 0; t < nthreads; t++) {
        int rc = pthread_create(&tids[t], NULL, worker_fn, &wargs[t]);
        if (rc != 0) {
            fprintf(stderr, "FATAL: pthread_create failed for thread %d (err=%d)\n", t, rc);
            exit(1);
        }
    }

    Stats tot = {0};
    bool all_ok = true;
    for (int t = 0; t < nthreads; t++) {
        int rc = pthread_join(tids[t], NULL);
        if (rc != 0) {
            fprintf(stderr, "FATAL: pthread_join failed for thread %d (err=%d)\n", t, rc);
            all_ok = false;
        }
        if (!wargs[t].ok) all_ok = false;
        tot.visited += wargs[t].st.visited;
        tot.pruned_sector += wargs[t].st.pruned_sector;
        tot.pruned_ellipsoid += wargs[t].st.pruned_ellipsoid;
        tot.pruned_mass += wargs[t].st.pruned_mass;
        tot.cert1_wang += wargs[t].st.cert1_wang;
        tot.cert2_cycle += wargs[t].st.cert2_cycle;
        if (wargs[t].st.max_depth > tot.max_depth) tot.max_depth = wargs[t].st.max_depth;
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    uint64_t tot_leaves = tot.pruned_sector + tot.pruned_ellipsoid + tot.pruned_mass
                        + tot.cert1_wang + tot.cert2_cycle;
    bool forest_ok = (g_num_tasks == MAX_TASKS)
                  && (g_done_tasks == g_num_tasks)
                  && (tot_leaves >= (uint64_t)g_num_tasks)
                  && (tot.visited == 2ULL * tot_leaves - (uint64_t)g_num_tasks);
    if (!forest_ok) {
        fprintf(stderr, "FATAL: post-run integrity audit failed (done=%d/%d, V=%llu, 2L-N=%llu)\n",
                g_done_tasks, g_num_tasks, (unsigned long long)tot.visited,
                (unsigned long long)(2ULL * tot_leaves - (uint64_t)g_num_tasks));
        all_ok = false;
    }

    printf("\n======================================================================\n");
    printf("GLOBAL RIGOROUS VERIFICATION: %s (elapsed: %.3f s across %d threads)\n",
           all_ok ? "100% CERTIFIED!" : "FAILED", elapsed, nthreads);
    printf("  Subtrees certified      : %d / %d\n", g_done_tasks, g_num_tasks);
    printf("  Total nodes visited     : %llu\n", (unsigned long long)tot.visited);
    printf("  Pruned (D7 sector)      : %llu\n", (unsigned long long)tot.pruned_sector);
    printf("  Pruned (E7 ellipsoid)   : %llu\n", (unsigned long long)tot.pruned_ellipsoid);
    printf("  Pruned (mass floor/cap) : %llu\n", (unsigned long long)tot.pruned_mass);
    printf("  Cert 1 (Wang f16<=3/8)  : %llu\n", (unsigned long long)tot.cert1_wang);
    printf("  Cert 2 (F12 7-cycle)    : %llu\n", (unsigned long long)tot.cert2_cycle);
    printf("  Max tree depth          : %d\n", tot.max_depth);
    printf("  Integrity audit         : %s (V=2L-N_sub: %llu=%llu)\n",
           forest_ok ? "PASSED" : "FAILED",
           (unsigned long long)tot.visited,
           (unsigned long long)(2ULL * tot_leaves - (uint64_t)g_num_tasks));
    printf("======================================================================\n");

    free(tids);
    free(wargs);
    return all_ok ? 0 : 1;
}
