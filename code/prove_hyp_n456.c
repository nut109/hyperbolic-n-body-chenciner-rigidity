#ifndef __APPLE__
#define _POSIX_C_SOURCE 200809L
#else
#define _DARWIN_C_SOURCE
#endif
/*
 * prove_hyp_n456.c
 *
 * Self-contained, zero-dependency C11 outward-rounded IEEE-754 interval-arithmetic
 * verifier for full-radius uniqueness of co-circular elliptic relative equilibria
 * on the hyperbolic plane H^2 for n = 4, 5, 6 across all q = rho^2/(1+rho^2) in [0, 1].
 *
 * Certificates:
 *   - Global reductions: D_n fundamental sector, spherical norm ||z||_2^2 < 1/2 - 1/n,
 *     mass cap m_i < 1/2, and (for n=4, 5) certified uniform analytic mass floors from
 *     H_F(reg_4)|_{1^perp} <= -0.5 I.
 *   - Cert E (Per-box Energy-Jensen) & Cert G (n = 6 Bipartite Log-Convex Gap-Sum):
 *     (1+3q)(m^T H_F(hat_th, q) m - 1/4) + (1 - sum m_j^2) < max_i L(1 - m_i, q),
 *     and for n = 6, AM-GM + strict log-convexity of phi -> ln K_q(sin phi) on the
 *     even {0,2,4} or odd {1,3,5} vertex triple yields 4(psi_0+psi_1+psi_2) > 2*pi
 *     from the same certified energy bound Omega_hi (eliminating m_i -> 0^+ at q -> 1).
 *   - Shared Angle-Locking Ball: O(h^2) affine predictor hat_th(z,q) = th_mid + K_z dZ + K_q dQ
 *     + interval Mean-Value Jacobian + normalized graph-Laplacian rank-1 shifted Cholesky
 *     locking ||D(tilde_theta_{m,q} - hat_th(z,q))||_2 < rho_D.
 *   - Cert P (Outer radial inner product): Phi_q(m) = (m - 1/n 1)^T M(m, theta_{m,q}, q) < 0
 *     via exact centered quadratic form.
 *   - Cert O (Origin / near-origin radial FTC): partitions t in [0, 1] into K segments
 *     I_s = [s/K, (s+1)/K] and verifies strict negative definiteness of the zero-inversion
 *     edge-sum symmetrized Schur complement upper bound Q_ub on (I_s * Z_z) x Q via
 *     Gershgorin or Weyl + interval Cholesky, proving Phi_q(m(z)) < 0 for all z in Z_z \ {0}.
 *
 * Compile (strict IEEE-754, no fast-math, no FMA contraction):
 *   gcc     -std=c11 -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra prove_hyp_n456.c -lm -o prove_hyp_n456_gcc
 *   clang-8 -std=c11 -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra prove_hyp_n456.c -lm -o prove_hyp_n456_clang
 *
 * Run:
 *   ./prove_hyp_n456_gcc 4
 *   ./prove_hyp_n456_gcc 5
 *   ./prove_hyp_n456_gcc 6
 */

#include <time.h>
#include <unistd.h>
#include <pthread.h>
#include <stdatomic.h>
#include "iv_core.h"

#define MAX_N 6
#define MAX_D 6 /* n-1 mass Fourier coords + 1 q coord = n */

/* Problem configuration (set once in main before spawning workers) */
static int G_N = 4;      /* 4, 5, or 6 */
static int G_NM1 = 3;    /* n - 1 */
static int G_NS = 2;     /* floor(n / 2) */
static int G_DIM = 4;    /* n (z[0..n-2], q at index n-1) */

static IV INV_N_IV, SPHERE_RHS_IV, TAN_PI_N_IV;
static IV U_iv[MAX_N][MAX_N];      /* (n-1) x n orthonormal Fourier basis of 1^perp */
static double U_fl[MAX_N][MAX_N];
static IV C_KS_IV[3][3];           /* Circulant Laplacian eigenvalues c_{k,s}^{(n)} */
static double TH_REG_FL[MAX_N];
static double X_FLOOR_N = 0.0;     /* Certified uniform analytic floor (n=4: 0.175, n=5: 0.017, n=6: 0.0) */

/* ==========================================================================
 * Monotone Interval Enclosures for Hyperbolic Kernels on s in (0,1], q in [0,1]
 * ========================================================================== */

static inline IV iv_Aq_pt(double s, double q) {
    IV s2 = iv_sq(iv_pt(s));
    IV one_m_s2 = iv_sub(iv_pt(1.0), s2);
    if (one_m_s2.lo < 0.0) one_m_s2.lo = 0.0;
    IV res = iv_sub(iv_pt(1.0), iv_mul(iv_pt(q), one_m_s2));
    if (res.lo <= 0.0) { fprintf(stderr, "FATAL: A_q <= 0 (s=%.17g, q=%.17g)\n", s, q); exit(1); }
    return res;
}

static inline IV iv_Aq_iv(IV s, IV Q) {
    double lo = iv_Aq_pt(s.lo, Q.hi).lo;
    double hi = iv_Aq_pt(s.hi, Q.lo).hi;
    if (lo <= 0.0) { fprintf(stderr, "FATAL: iv_Aq_iv <= 0\n"); exit(1); }
    return iv_make(lo, hi);
}

static inline IV iv_Kq_pt(double s, double q) {
    IV A = iv_Aq_pt(s, q);
    IV sqA = iv_sqrt(A);
    IV den = iv_mul(iv_pt(s), iv_mul(A, sqA));
    return iv_div(iv_pt(1.0), den);
}

/* K_q(sin(Phi)) = 1 / (s * A_q(s)^(3/2)): decreasing in s, increasing in q */
static inline IV iv_Kq(IV Phi, IV Q) {
    IV s = iv_sin(Phi);
    if (s.lo <= 0.0) { fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_Kq\n"); exit(1); }
    double lo = iv_Kq_pt(s.hi, Q.lo).lo;
    double hi = iv_Kq_pt(s.lo, Q.hi).hi;
    return iv_make(lo, hi);
}

/* Cancellation-free W_q(s) = (1-s^2)(1+q s^2) / (s sqrt(A) [(A + q s^2) + (1+q) s sqrt(A)]) */
static inline IV iv_Wq_pt(double s, double q) {
    if (s >= 1.0) return iv_pt(0.0);
    IV s_iv = iv_pt(s);
    IV q_iv = iv_pt(q);
    IV s2 = iv_sq(s_iv);
    IV one_m_s2 = iv_sub(iv_pt(1.0), s2);
    if (one_m_s2.lo < 0.0) one_m_s2.lo = 0.0;
    IV A = iv_Aq_pt(s, q);
    IV sqA = iv_sqrt(A);
    IV s_sqA = iv_mul(s_iv, sqA);
    IV num = iv_mul(one_m_s2, iv_add(iv_pt(1.0), iv_mul(q_iv, s2)));
    IV term1 = iv_add(A, iv_mul(q_iv, s2));
    IV term2 = iv_mul(iv_add(iv_pt(1.0), q_iv), s_sqA);
    IV den = iv_mul(s_sqA, iv_add(term1, term2));
    IV res = iv_div(num, den);
    if (res.lo < 0.0) res.lo = 0.0;
    return res;
}

/* W_q(sin(Phi)): decreasing in s in (0,1], increasing in q in [0,1] */
static inline IV iv_Wq(IV Phi, IV Q) {
    IV s = iv_sin(Phi);
    if (s.lo <= 0.0) { fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_Wq\n"); exit(1); }
    double lo = iv_Wq_pt(s.hi, Q.lo).lo;
    double hi = iv_Wq_pt(s.lo, Q.hi).hi;
    return iv_make(lo, hi);
}

/* f2_q(s) = (2 - s^2)/(2 s^3 A^(3/2)) + 3 q (1 - s^2)/(2 s A^(5/2)): decreasing in s, increasing in q */
static inline IV iv_f2q_pt(double s, double q) {
    IV s_iv = iv_pt(s);
    IV s2 = iv_sq(s_iv);
    IV s3 = iv_mul(s2, s_iv);
    IV A = iv_Aq_pt(s, q);
    IV sqA = iv_sqrt(A);
    IV A32 = iv_mul(A, sqA);
    IV A52 = iv_mul(A, A32);
    IV num1 = iv_sub(iv_pt(2.0), s2);
    IV den1 = iv_mul(iv_pt(2.0), iv_mul(s3, A32));
    IV t1 = iv_div(num1, den1);
    if (q <= 0.0 || s >= 1.0) return t1;
    IV one_m_s2 = iv_sub(iv_pt(1.0), s2);
    if (one_m_s2.lo < 0.0) one_m_s2.lo = 0.0;
    IV num2 = iv_mul(iv_pt(3.0), iv_mul(iv_pt(q), one_m_s2));
    IV den2 = iv_mul(iv_pt(2.0), iv_mul(s_iv, A52));
    return iv_add(t1, iv_div(num2, den2));
}

static inline IV iv_f2q(IV Phi, IV Q) {
    IV s = iv_sin(Phi);
    if (s.lo <= 0.0) { fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_f2q\n"); exit(1); }
    double lo = iv_f2q_pt(s.hi, Q.lo).lo;
    double hi = iv_f2q_pt(s.lo, Q.hi).hi;
    return iv_make(lo, hi);
}

static inline IV iv_Tq_at_phi_pt(double phi, IV Q) {
    IV p = iv_pt(phi);
    IV s = iv_sin(p), c = iv_cos(p);
    if (s.lo <= 0.0) { fprintf(stderr, "FATAL: sin(phi)<=0 in iv_Tq\n"); exit(1); }
    IV A = iv_Aq_iv(s, Q);
    IV A32 = iv_mul(A, iv_sqrt(A));
    IV den = iv_mul(iv_sq(s), A32);
    return iv_div(c, den);
}

/* T_q(2*Phi) = cos(Phi) / (sin^2(Phi) * A_q(sin(Phi))^(3/2)), strictly decreasing in Phi in (0, pi) */
static inline IV iv_Tq(IV Phi, IV Q) {
    IV vlo = iv_Tq_at_phi_pt(Phi.hi, Q);
    IV vhi = iv_Tq_at_phi_pt(Phi.lo, Q);
    return iv_make(vlo.lo, vhi.hi);
}

/* d/dq T_q(2*Phi) = (3/2) * cos^3(Phi) / (sin^2(Phi) * A_q(sin(Phi))^(5/2)) */
static inline IV iv_dTq_dq(IV Phi, IV Q) {
    IV s = iv_sin(Phi), c = iv_cos(Phi);
    if (s.lo <= 0.0) { fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_dTq_dq\n"); exit(1); }
    IV c3 = iv_mul(iv_sq(c), c);
    IV A = iv_Aq_iv(s, Q);
    IV A52 = iv_mul(iv_sq(A), iv_sqrt(A));
    IV num = iv_mul(iv_pt(1.5), c3);
    IV den = iv_mul(iv_sq(s), A52);
    return iv_div(num, den);
}

/* Exact 2nd derivatives of T_q(2*Phi) = cos(Phi) / (sin^2(Phi) * A_q(sin(Phi))^(3/2)):
 *   d^2 T / dPhi^2 = cos(Phi) * [ (6-s^2)/(s^4 A^1.5) + 9q/(s^2 A^2.5) + 15 q^2 (1-s^2)/A^3.5 ]
 *   d^2 T / dPhi dq = -1.5*(1-s^2) * [ (2+s^2)/(s^3 A^2.5) + 5q(1-s^2)/(s A^3.5) ]
 *   d^2 T / dq^2    = 3.75 * cos^5(Phi) / (s^2 A^3.5)
 * Bracketed factors are strictly decreasing in s in (0,1] and strictly increasing in q in [0,1]. */
static inline IV iv_d2T_dphi2_pt_pos(double s, double q) {
    IV sv = iv_pt(s), qv = iv_pt(q), s2 = iv_sq(sv), s4 = iv_sq(s2);
    IV A = iv_Aq_pt(s, q), sqA = iv_sqrt(A), A32 = iv_mul(A, sqA), A52 = iv_mul(A, A32), A72 = iv_mul(A, A52);
    IV t1 = iv_div(iv_sub(iv_pt(6.0), s2), iv_mul(s4, A32));
    if (q <= 0.0) return t1;
    IV t2 = iv_div(iv_mul(iv_pt(9.0), qv), iv_mul(s2, A52));
    IV om2 = iv_sub(iv_pt(1.0), s2);
    if (om2.lo < 0.0) om2.lo = 0.0;
    IV t3 = iv_div(iv_mul(iv_mul(iv_pt(15.0), iv_sq(qv)), om2), A72);
    return iv_add(t1, iv_add(t2, t3));
}

static inline IV iv_d2T_dphi2(IV Phi, IV Q) {
    IV s = iv_sin(Phi), c = iv_cos(Phi);
    if (s.lo <= 0.0) { fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_d2T_dphi2\n"); exit(1); }
    double plo = iv_d2T_dphi2_pt_pos(s.hi, Q.lo).lo;
    double phi = iv_d2T_dphi2_pt_pos(s.lo, Q.hi).hi;
    return iv_mul(c, iv_make(plo, phi));
}

static inline IV iv_d2T_dphidq_pt_mag(double s, double q) {
    if (s >= 1.0) return iv_pt(0.0);
    IV sv = iv_pt(s), qv = iv_pt(q), s2 = iv_sq(sv), s3 = iv_mul(s2, sv);
    IV om2 = iv_sub(iv_pt(1.0), s2);
    if (om2.lo < 0.0) om2.lo = 0.0;
    IV A = iv_Aq_pt(s, q), sqA = iv_sqrt(A), A32 = iv_mul(A, sqA), A52 = iv_mul(A, A32), A72 = iv_mul(A, A52);
    IV t1 = iv_div(iv_add(iv_pt(2.0), s2), iv_mul(s3, A52));
    IV t2 = (q <= 0.0) ? iv_pt(0.0) : iv_div(iv_mul(iv_pt(5.0), iv_mul(qv, om2)), iv_mul(sv, A72));
    return iv_mul(iv_mul(iv_pt(1.5), om2), iv_add(t1, t2));
}

static inline IV iv_d2T_dphidq(IV Phi, IV Q) {
    IV s = iv_sin(Phi);
    if (s.lo <= 0.0) { fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_d2T_dphidq\n"); exit(1); }
    double mlo = iv_d2T_dphidq_pt_mag(s.hi, Q.lo).lo;
    double mhi = iv_d2T_dphidq_pt_mag(s.lo, Q.hi).hi;
    return iv_make(-mhi, -mlo);
}

static inline IV iv_d2T_dq2(IV Phi, IV Q) {
    IV s = iv_sin(Phi), c = iv_cos(Phi);
    if (s.lo <= 0.0) { fprintf(stderr, "FATAL: sin(Phi)<=0 in iv_d2T_dq2\n"); exit(1); }
    IV c2 = iv_sq(c), c5 = iv_mul(iv_sq(c2), c);
    IV A = iv_Aq_iv(s, Q), sqA = iv_sqrt(A), A72 = iv_mul(iv_mul(iv_sq(A), A), sqA);
    return iv_div(iv_mul(iv_pt(3.75), c5), iv_mul(iv_sq(s), A72));
}

/* Jensen lower bound L(1 - m, q) = 4 / (2(1-q)/(1-m) + q/(1-m)^2)^(3/2), decreasing in m, increasing in q */
static inline IV iv_L_jensen_pt(double m, double q) {
    IV t = iv_sub(iv_pt(1.0), iv_pt(m));
    if (t.lo <= 0.0) { fprintf(stderr, "FATAL: 1-m <= 0\n"); exit(1); }
    IV one_m_q = iv_sub(iv_pt(1.0), iv_pt(q));
    if (one_m_q.lo < 0.0) one_m_q.lo = 0.0;
    IV term1 = iv_div(iv_mul(iv_pt(2.0), one_m_q), t);
    IV term2 = iv_div(iv_pt(q), iv_sq(t));
    IV base = iv_add(term1, term2);
    IV den = iv_mul(base, iv_sqrt(base));
    return iv_div(iv_pt(4.0), den);
}

static inline IV iv_L_jensen_iv(IV m_iv, double q) {
    double lo = iv_L_jensen_pt(m_iv.hi, q).lo;
    double hi = iv_L_jensen_pt(m_iv.lo, q).hi;
    return iv_make(lo, hi);
}

/* Exact derivative -d/dm L(1 - m, q) = +12 * ((1-q)/t^2 + q/t^3) / g(t)^(5/2) > 0 (since L(1-m, q) is strictly convex in m) */
static inline IV iv_neg_dL_dm(IV m_iv, double q) {
    IV t = iv_sub(iv_pt(1.0), m_iv);
    if (t.lo <= 0.0) { fprintf(stderr, "FATAL: 1-m <= 0 in iv_neg_dL_dm\n"); exit(1); }
    IV t2 = iv_sq(t), t3 = iv_mul(t2, t);
    IV omq = iv_sub(iv_pt(1.0), iv_pt(q));
    if (omq.lo < 0.0) omq.lo = 0.0;
    IV g = iv_add(iv_div(iv_mul(iv_pt(2.0), omq), t), iv_div(iv_pt(q), t2));
    IV g52 = iv_mul(iv_sq(g), iv_sqrt(g));
    IV num = iv_mul(iv_pt(12.0), iv_add(iv_div(omq, t2), iv_div(iv_pt(q), t3)));
    return iv_div(num, g52);
}

/* Enclose sum_{j=0}^{n-1} delta_m_j * vec[j] = sum_{a=0}^{n-2} dZ[a] * (sum_j U[a][j] * vec[j]) */
static inline IV dot_dM_vec(const IV dZ[MAX_N], const IV vec[MAX_N]) {
    double tot_lo = 0.0, tot_hi = 0.0;
    for (int a = 0; a < G_NM1; a++) {
        IV proj = iv_mul(U_iv[a][0], vec[0]);
        for (int j = 1; j < G_N; j++) proj = iv_add(proj, iv_mul(U_iv[a][j], vec[j]));
        IV term = iv_mul(dZ[a], proj);
        tot_lo = rd_dn(tot_lo + term.lo);
        tot_hi = rd_up(tot_hi + term.hi);
    }
    return iv_make(tot_lo, tot_hi);
}

/* ==========================================================================
 * Non-rigorous Float Candidate Solver (generates th_fl, Kz_fl, Kq_fl only)
 * ========================================================================== */
static void solve_theta_and_K_fl(const double m_fl[MAX_N], double q_fl, const double *init_th,
                                 int max_iters, double out_th[MAX_N],
                                 double out_Kz[MAX_N][MAX_N], double out_Kq[MAX_N]) {
    int n = G_N, nm1 = G_NM1;
    if (init_th != NULL) {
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
                double s = sin(phi), c = cos(phi);
                double s2 = s * s;
                double Aq = 1.0 - q_fl + q_fl * s2;
                double sqA = sqrt(Aq);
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
        for (int r = 0; r < nm1; r++) if (fabs(g[r]) > max_g) max_g = fabs(g[r]);
        if (max_g < 1e-13) break;

        for (int r = 0; r < nm1; r++) A[r][nm1] = -g[r];
        bool sing = false;
        for (int col = 0; col < nm1; col++) {
            int piv = col;
            for (int r = col + 1; r < nm1; r++) if (fabs(A[r][col]) > fabs(A[piv][col])) piv = r;
            if (fabs(A[piv][col]) < 1e-14) { sing = true; break; }
            if (piv != col) {
                for (int j = col; j <= nm1; j++) { double tmp = A[col][j]; A[col][j] = A[piv][j]; A[piv][j] = tmp; }
            }
            double div = A[col][col];
            for (int j = col; j <= nm1; j++) A[col][j] /= div;
            for (int r = 0; r < nm1; r++) {
                if (r != col) {
                    double f = A[r][col];
                    for (int j = col; j <= nm1; j++) A[r][j] -= f * A[col][j];
                }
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
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        double s = sin(0.5 * (th2[j] - th2[i]));
                        double s2 = s * s, Aq = 1.0 - q_fl + q_fl * s2, sqA = sqrt(Aq);
                        double W = (1.0 - s2) * (1.0 + q_fl * s2) / (s * sqA * ((Aq + q_fl * s2) + (1.0 + q_fl) * s * sqA));
                        u2 += m_fl[i] * m_fl[j] * W;
                    }
                }
                if (u2 <= u + 1e-11) {
                    for (int i = 0; i < n; i++) out_th[i] = th2[i];
                    break;
                }
            }
            alpha *= 0.5;
        }
    }

    if (out_Kz == NULL || out_Kq == NULL) return;

    /* Solve H * [Kz | Kq] = -[B U^T | dg/dq] */
    double M[MAX_N][2 * MAX_N + 1] = {{0}};
    double B[MAX_N][MAX_N] = {{0}};
    double gq[MAX_N] = {0};
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            double phi = 0.5 * (out_th[j] - out_th[i]);
            double s = sin(phi), c = cos(phi), s2 = s * s;
            double Aq = 1.0 - q_fl + q_fl * s2, sqA = sqrt(Aq);
            double tq = c / (s2 * Aq * sqA);
            double d2 = m_fl[i] * m_fl[j] * ((1.0 + c * c) * Aq + 3.0 * q_fl * s2 * c * c) / (2.0 * s * s2 * Aq * Aq * sqA);
            double dtq_dq = 1.5 * m_fl[i] * m_fl[j] * (c * c * c) / (s2 * Aq * Aq * sqA);
            if (i < nm1) {
                M[i][i] += d2;
                B[i][i] += m_fl[j] * tq;
                B[i][j] += m_fl[i] * tq;
                gq[i] += dtq_dq;
            }
            if (j < nm1) {
                M[j][j] += d2;
                B[j][i] -= m_fl[j] * tq;
                B[j][j] -= m_fl[i] * tq;
                gq[j] -= dtq_dq;
            }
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
        for (int r = col + 1; r < nm1; r++) if (fabs(M[r][col]) > fabs(M[piv][col])) piv = r;
        if (fabs(M[piv][col]) < 1e-13) { sing = true; break; }
        if (piv != col) {
            for (int j = col; j < ncols; j++) { double tmp = M[col][j]; M[col][j] = M[piv][j]; M[piv][j] = tmp; }
        }
        double div = M[col][col];
        for (int j = col; j < ncols; j++) M[col][j] /= div;
        for (int r = 0; r < nm1; r++) {
            if (r != col) {
                double f = M[r][col];
                for (int j = col; j < ncols; j++) M[r][j] -= f * M[col][j];
            }
        }
    }
    for (int r = 0; r < nm1; r++) {
        for (int a = 0; a < nm1; a++) out_Kz[r][a] = sing ? 0.0 : M[r][nm1 + a];
        out_Kq[r] = sing ? 0.0 : M[r][2 * nm1];
    }
    for (int a = 0; a < nm1; a++) out_Kz[nm1][a] = 0.0;
    out_Kq[nm1] = 0.0;
}

/* ==========================================================================
 * Normalized Graph-Laplacian Rank-1 Shift Cholesky + Angle-Locking Ball
 * ========================================================================== */

/* Rigorous n x n interval Cholesky check of:
 *   M = H_lo + (1 / sum_d2) * (d2)(d2)^T - alpha * diag(d2) > 0   (0 < alpha < 1).
 * For any v != 0 with sum_i d2[i] v_i = 0, (d2)^T v = 0, so M > 0 certifies:
 *   v^T H(m,th,q) v >= v^T H_lo v > alpha * sum_i d2[i] v_i^2.
 */
static bool certify_norm_laplacian(const double W_lo[MAX_N][MAX_N], const double d2_vec[MAX_N], double alpha) {
    int n = G_N;
    if (!(alpha > 0.0 && alpha < 1.0)) return false;
    IV sum_d2 = iv_pt(0.0);
    for (int i = 0; i < n; i++) sum_d2 = iv_add(sum_d2, iv_pt(d2_vec[i]));
    if (!(sum_d2.lo > 0.0)) return false;
    IV inv_sum = iv_div(iv_pt(1.0), sum_d2);

    IV A[MAX_N][MAX_N];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            A[i][j] = iv_mul(inv_sum, iv_mul(iv_pt(d2_vec[i]), iv_pt(d2_vec[j])));
        }
        A[i][i] = iv_sub(A[i][i], iv_mul(iv_pt(alpha), iv_pt(d2_vec[i])));
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            IV w = iv_pt(W_lo[i][j]);
            A[i][i] = iv_add(A[i][i], w);
            A[j][j] = iv_add(A[j][j], w);
            A[i][j] = iv_sub(A[i][j], w);
            A[j][i] = A[i][j];
        }
    }

    IV L[MAX_N][MAX_N];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < i; j++) {
            IV sum = A[i][j];
            for (int k = 0; k < j; k++) sum = iv_sub(sum, iv_mul(L[i][k], L[j][k]));
            L[i][j] = iv_div(sum, L[j][j]);
        }
        IV diag = A[i][i];
        for (int k = 0; k < i; k++) diag = iv_sub(diag, iv_sq(L[i][k]));
        if (!(diag.lo > 0.0)) return false;
        L[i][i] = iv_sqrt(diag);
    }
    return true;
}

static double estimate_norm_alpha(const double W_lo[MAX_N][MAX_N], const double d2_vec[MAX_N]) {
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
            else L[i][i] = sqrt(dg);
        }
        if (ok) lo = mid; else hi = mid;
    }
    return lo;
}

static bool lock_angle_ball(const IV M_mid[MAX_N], const IV M_box[MAX_N],
                            const IV dZ[MAX_N], IV Q, double q_mid, IV dQ,
                            const double th_fl[MAX_N],
                            const double Kz[MAX_N][MAX_N], const double Kq[MAX_N],
                            IV out_D0[MAX_N][MAX_N], double *out_alpha_lo, bool need_unscaled_alpha,
                            double out_axis_err[MAX_D]) {
    int n = G_N, nm1 = G_NM1, ns = G_NS;
    if (out_axis_err) for (int a = 0; a < G_DIM; a++) out_axis_err[a] = 0.0;

    IV Phi_hat_mid[MAX_N][MAX_N], dPhi_box[MAX_N][MAX_N], Phi_hat_box[MAX_N][MAX_N];
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            IV th_j_mid = (j == nm1) ? TWO_PI_IV : iv_pt(th_fl[j]);
            IV diff_mid = iv_sub(th_j_mid, iv_pt(th_fl[i]));
            IV diff_d = iv_mul(iv_sub(iv_pt(Kq[j]), iv_pt(Kq[i])), dQ);
            for (int a = 0; a < nm1; a++) {
                IV k_diff = iv_sub(iv_pt(Kz[j][a]), iv_pt(Kz[i][a]));
                diff_d = iv_add(diff_d, iv_mul(k_diff, dZ[a]));
            }
            IV diff_box = iv_add(diff_mid, diff_d);
            if (diff_box.lo <= 2e-5 || diff_box.hi >= TWO_PI_IV.lo - 2e-5) {
                if (out_axis_err) {
                    for (int a = 0; a < nm1; a++) out_axis_err[a] += fabs(Kz[j][a] - Kz[i][a]) * dZ[a].hi;
                    out_axis_err[nm1] += fabs(Kq[j] - Kq[i]) * dQ.hi;
                }
                return false;
            }
            Phi_hat_mid[i][j] = iv_div(diff_mid, iv_pt(2.0));
            dPhi_box[i][j] = iv_div(diff_d, iv_pt(2.0));
            Phi_hat_box[i][j] = iv_div(diff_box, iv_pt(2.0));
        }
    }

    /* Exact factored 2nd-order edge-Taylor expansion of T_i(z,q) = sum_{j!=i} m_j(z) T_q(2*phi_ij(z,q)):
     *   - 0th + 1st order evaluated at midpoint (cancels to ~1e-15 by Kz, Kq)
     *   - Exact midpoint 2nd-order quadratic form Q2[i][a][b] summed across edges before multiplying dX[a]*dX[b]
     *   - Pure O(h^3) Lagrange remainder rem3[i] */
    IV dM[MAX_N];
    for (int j = 0; j < n; j++) {
        IV s = iv_pt(0.0);
        for (int a = 0; a < nm1; a++) s = iv_add(s, iv_mul(U_iv[a][j], dZ[a]));
        dM[j] = s;
    }

    IV Q0 = iv_pt(q_mid);
    IV T_mid[MAX_N], lin_z[MAX_N][MAX_N], lin_q[MAX_N], rem3[MAX_N];
    IV Q2[MAX_N][MAX_D][MAX_D];
    for (int i = 0; i < n; i++) {
        T_mid[i] = iv_pt(0.0);
        lin_q[i] = iv_pt(0.0);
        rem3[i] = iv_pt(0.0);
        for (int a = 0; a < nm1; a++) lin_z[i][a] = iv_pt(0.0);
        for (int a = 0; a < G_DIM; a++)
            for (int b = 0; b < G_DIM; b++) Q2[i][a][b] = iv_pt(0.0);
    }

    double W_est[MAX_N][MAX_N] = {{0}};
    double d2_vec[MAX_N] = {0};
    IV dQ2 = iv_sq(dQ);

    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            IV p0 = Phi_hat_mid[i][j], dp = dPhi_box[i][j], p_iv = Phi_hat_box[i][j];
            IV T0 = iv_Tq(p0, Q0);
            IV Tphi0 = iv_mul(iv_pt(-2.0), iv_f2q(p0, Q0));
            IV Tq0 = iv_dTq_dq(p0, Q0);
            IV Tpp0 = iv_d2T_dphi2(p0, Q0);
            IV Tpq0 = iv_d2T_dphidq(p0, Q0);
            IV Tqq0 = iv_d2T_dq2(p0, Q0);

            IV f2_box = iv_f2q(p_iv, Q);
            double wf = M_box[i].lo * M_box[j].lo * f2_box.lo;
            W_est[i][j] = W_est[j][i] = wf;
            d2_vec[i] += wf;
            d2_vec[j] += wf;

            T_mid[i] = iv_add(T_mid[i], iv_mul(M_mid[j], T0));
            T_mid[j] = iv_sub(T_mid[j], iv_mul(M_mid[i], T0));

            IV dkx[MAX_D];
            for (int a = 0; a < nm1; a++) dkx[a] = iv_mul(iv_pt(0.5), iv_sub(iv_pt(Kz[j][a]), iv_pt(Kz[i][a])));
            dkx[nm1] = iv_mul(iv_pt(0.5), iv_sub(iv_pt(Kq[j]), iv_pt(Kq[i])));

            for (int a = 0; a < nm1; a++) {
                IV c_phi = iv_mul(Tphi0, dkx[a]);
                lin_z[i][a] = iv_add(lin_z[i][a], iv_add(iv_mul(U_iv[a][j], T0), iv_mul(M_mid[j], c_phi)));
                lin_z[j][a] = iv_sub(lin_z[j][a], iv_add(iv_mul(U_iv[a][i], T0), iv_mul(M_mid[i], c_phi)));
            }
            IV c_q = iv_add(iv_mul(Tphi0, dkx[nm1]), Tq0);
            lin_q[i] = iv_add(lin_q[i], iv_mul(M_mid[j], c_q));
            lin_q[j] = iv_sub(lin_q[j], iv_mul(M_mid[i], c_q));

            IV col_lin[MAX_D];
            for (int b = 0; b < nm1; b++) col_lin[b] = iv_mul(Tphi0, dkx[b]);
            col_lin[nm1] = c_q;

            IV half_Tpp0 = iv_mul(iv_pt(0.5), Tpp0);
            IV half_Tqq0 = iv_mul(iv_pt(0.5), Tqq0);
            for (int a = 0; a < G_DIM; a++) {
                for (int b = a; b < G_DIM; b++) {
                    IV q_edge;
                    if (a == b) {
                        q_edge = iv_mul(half_Tpp0, iv_sq(dkx[a]));
                        if (a == nm1) q_edge = iv_add(q_edge, iv_add(iv_mul(Tpq0, dkx[nm1]), half_Tqq0));
                    } else {
                        q_edge = iv_mul(Tpp0, iv_mul(dkx[a], dkx[b]));
                        if (b == nm1) q_edge = iv_add(q_edge, iv_mul(Tpq0, dkx[a]));
                    }
                    IV bi_i = iv_pt(0.0), bi_j = iv_pt(0.0);
                    if (a < nm1) {
                        bi_i = iv_add(bi_i, iv_mul(U_iv[a][j], col_lin[b]));
                        bi_j = iv_add(bi_j, iv_mul(U_iv[a][i], col_lin[b]));
                    }
                    if (a != b && b < nm1) {
                        bi_i = iv_add(bi_i, iv_mul(U_iv[b][j], col_lin[a]));
                        bi_j = iv_add(bi_j, iv_mul(U_iv[b][i], col_lin[a]));
                    }
                    Q2[i][a][b] = iv_add(Q2[i][a][b], iv_add(bi_i, iv_mul(M_mid[j], q_edge)));
                    Q2[j][a][b] = iv_sub(Q2[j][a][b], iv_add(bi_j, iv_mul(M_mid[i], q_edge)));
                }
            }

            IV Tpp = iv_d2T_dphi2(p_iv, Q), Tpq = iv_d2T_dphidq(p_iv, Q), Tqq = iv_d2T_dq2(p_iv, Q);
            IV dTpp = iv_sub(Tpp, Tpp0), dTpq = iv_sub(Tpq, Tpq0), dTqq = iv_sub(Tqq, Tqq0);
            IV dp2 = iv_sq(dp);
            IV dR = iv_add(iv_mul(iv_pt(0.5), iv_mul(dTpp, dp2)),
                           iv_add(iv_mul(dTpq, iv_mul(dp, dQ)), iv_mul(iv_pt(0.5), iv_mul(dTqq, dQ2))));
            IV Rfull = iv_add(iv_mul(iv_pt(0.5), iv_mul(Tpp, dp2)),
                              iv_add(iv_mul(Tpq, iv_mul(dp, dQ)), iv_mul(iv_pt(0.5), iv_mul(Tqq, dQ2))));
            rem3[i] = iv_add(rem3[i], iv_add(iv_mul(M_mid[j], dR), iv_mul(dM[j], Rfull)));
            rem3[j] = iv_sub(rem3[j], iv_add(iv_mul(M_mid[i], dR), iv_mul(dM[i], Rfull)));
        }
    }

    for (int i = 0; i < n; i++) if (d2_vec[i] < 1e-12) d2_vec[i] = 1e-12;

    IV dX[MAX_D];
    for (int a = 0; a < nm1; a++) dX[a] = dZ[a];
    dX[nm1] = dQ;

    double gD_sq_hi = 0.0;
    for (int i = 0; i < n; i++) {
        IV ti = iv_add(T_mid[i], iv_add(iv_mul(lin_q[i], dQ), rem3[i]));
        for (int a = 0; a < nm1; a++) ti = iv_add(ti, iv_mul(lin_z[i][a], dZ[a]));
        double inv_sd2 = 1.0 / sqrt(d2_vec[i]);
        for (int a = 0; a < G_DIM; a++) {
            IV da2 = iv_mul(Q2[i][a][a], iv_sq(dX[a]));
            ti = iv_add(ti, da2);
            if (out_axis_err) out_axis_err[a] += iv_abs_hi(iv_mul(M_box[i], da2)) * inv_sd2;
            for (int b = a + 1; b < G_DIM; b++) {
                IV dab = iv_mul(Q2[i][a][b], iv_mul(dX[a], dX[b]));
                ti = iv_add(ti, dab);
                if (out_axis_err) {
                    double e = 0.5 * iv_abs_hi(iv_mul(M_box[i], dab)) * inv_sd2;
                    out_axis_err[a] += e;
                    out_axis_err[b] += e;
                }
            }
        }
        IV gi = iv_mul(M_box[i], ti);
        IV term = iv_div(iv_sq(gi), iv_pt(d2_vec[i]));
        gD_sq_hi = rd_up(gD_sq_hi + term.hi);
    }
    double gD_hi = rd_up(sqrt(gD_sq_hi > 0.0 ? gD_sq_hi : 0.0));

    double alphaD_est = estimate_norm_alpha(W_est, d2_vec);
    if (alphaD_est < 1e-5) alphaD_est = 1e-5;
    double rhoD_try = 1.15 * gD_hi / alphaD_est;
    if (rhoD_try < 1e-9) rhoD_try = 1e-9;

    const double mults[4] = {1.0, 1.5, 2.2, 3.3};
    for (int mi = 0; mi < 4; mi++) {
        double rhoD = rd_up(rhoD_try * mults[mi]);
        double pair_dth[MAX_N][MAX_N];
        double W_lo[MAX_N][MAX_N] = {{0}};
        double w_step_lo[3] = {INFINITY, INFINITY, INFINITY};
        bool ok_phi = true;
        for (int i = 0; i < n && ok_phi; i++) {
            for (int j = i + 1; j < n; j++) {
                IV inv_sum = iv_add(iv_div(iv_pt(1.0), iv_pt(d2_vec[i])),
                                    iv_div(iv_pt(1.0), iv_pt(d2_vec[j])));
                double dth_ij = iv_mul(iv_pt(rhoD), iv_sqrt(inv_sum)).hi;
                pair_dth[i][j] = dth_ij;
                double dphi_ij = rd_up(0.5 * dth_ij);

                IV p_c = Phi_hat_box[i][j];
                IV p_iv = iv_make(rd_dn(p_c.lo - dphi_ij), rd_up(p_c.hi + dphi_ij));
                if (p_iv.lo <= 1e-5 || p_iv.hi >= PI_IV.lo - 1e-5) { ok_phi = false; break; }
                double f2_lo = iv_f2q(p_iv, Q).lo;
                double w_lo = rd_dn(rd_dn(M_box[i].lo * M_box[j].lo) * f2_lo);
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

        double alphaD_req = rd_up(iv_div(iv_pt(gD_hi), iv_pt(rhoD)).hi);
        alphaD_req = rd_up(alphaD_req + 1e-12);
        if (alphaD_req < 1.0 && gD_hi < rd_dn(alphaD_req * rhoD) &&
            certify_norm_laplacian(W_lo, d2_vec, alphaD_req)) {
            if (need_unscaled_alpha) {
                double alpha_lo = INFINITY;
                for (int k = 0; k < ns; k++) {
                    IV ak = iv_pt(0.0);
                    for (int s = 0; s < ns; s++) ak = iv_add(ak, iv_mul(C_KS_IV[k][s], iv_pt(w_step_lo[s])));
                    if (ak.lo < alpha_lo) alpha_lo = ak.lo;
                }
                if (!(alpha_lo > 0.0)) continue;
                *out_alpha_lo = alpha_lo;
            } else {
                *out_alpha_lo = 0.0;
            }
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    IV dc = iv_mul(iv_pt(2.0), Phi_hat_box[i][j]);
                    out_D0[i][j] = iv_make(rd_dn(dc.lo - pair_dth[i][j]), rd_up(dc.hi + pair_dth[i][j]));
                }
            }
            return true;
        }
    }
    return false;
}

typedef struct {
    uint64_t visited;
    uint64_t pruned_sector;
    uint64_t pruned_sphere;
    uint64_t pruned_mass;
    uint64_t certE_energy;
    uint64_t certG_gapsum;
    uint64_t certP_phi;
    uint64_t certO_origin;
    int max_depth;
} Stats;

/* Float inverse of K_q(s) = 1/(s * (1-q+q*s^2)^(3/2)) on s in (0,1] (heuristic only; verified in IV!) */
static double inv_Kq_fl(double val, double q) {
    if (val <= 1.0) return 1.0;
    double lo = 1e-6, hi = 1.0;
    for (int it = 0; it < 50; it++) {
        double mid = 0.5 * (lo + hi);
        double A = 1.0 - q + q * mid * mid;
        double k = 1.0 / (mid * A * sqrt(A));
        if (k > val) lo = mid; else hi = mid;
    }
    return 0.5 * (lo + hi);
}

/*
 * Certificate G (n = 6 Bipartite Log-Convex Gap-Sum Exclusion):
 *   Given certified Omega_hi >= tilde_omega^2 = M_r on the box, on the even triple {0,2,4}
 *   or odd triple {1,3,5} (whose 3 pairs of adjacent gaps partition the circle 2*pi):
 *     m_{r-} K_q(sin(Delta_{r-}/2)) + m_{r+} K_q(sin(Delta_r/2)) <= Omega_hi - sum_{j in S_r} m_j.
 *   By AM-GM and strict log-convexity of phi -> ln K_q(sin phi) on (0, pi),
 *     LHS >= 2 sqrt(m_{r-} m_{r+}) K_q(sin((Delta_{r-} + Delta_r)/4)).
 *   If concrete floats psi_0, psi_1, psi_2 in (0, pi/2) satisfy psi_0 + psi_1 + psi_2 > pi/2
 *   and 2 sqrt(m_{r-,lo} m_{r+,lo}) K_q(sin(psi_t), Q.lo) > Omega_hi - sum_{j in S_r} m_{j,pos_lo},
 *   then sum_{r=0}^5 Delta_r > 4(psi_0 + psi_1 + psi_2) > 2*pi, contradiction.
 */
static bool try_cert_G_n6(const IV M_box[MAX_N], IV Qs, double Omega_hi) {
    if (G_N != 6 || !(Omega_hi > 0.0 && isfinite(Omega_hi))) return false;
    double m_pos_lo[6];
    for (int j = 0; j < 6; j++) m_pos_lo[j] = (M_box[j].lo > 0.0) ? M_box[j].lo : 0.0;

    IV Qlo_iv = iv_pt(Qs.lo);
    for (int parity = 0; parity < 2; parity++) {
        double psi[3], Br_hi[3], m_prod_lo[3];
        bool ok = true;
        double psi_sum_fl = 0.0;
        for (int t = 0; t < 3; t++) {
            int r = 2 * t + parity;
            int rm = (r + 5) % 6;
            int rp = (r + 1) % 6;
            if (!(m_pos_lo[rm] > 1e-9 && m_pos_lo[rp] > 1e-9)) { ok = false; break; }
            double other_lo = 0.0;
            for (int j = 0; j < 6; j++) {
                if (j != r && j != rm && j != rp) other_lo = rd_dn(other_lo + m_pos_lo[j]);
            }
            double br = rd_up(Omega_hi - other_lo);
            if (!(br > 0.0)) return true; /* M_r > sum_{j in S_r} m_j >= Omega_hi: immediate contradiction */
            Br_hi[t] = br;
            m_prod_lo[t] = rd_dn(m_pos_lo[rm] * m_pos_lo[rp]);
            if (!(m_prod_lo[t] > 0.0)) { ok = false; break; }
            double rhs_k = br / (2.0 * sqrt(m_prod_lo[t]));
            double s_est = inv_Kq_fl(rhs_k, Qs.lo);
            if (s_est >= 0.999999) { ok = false; break; }
            psi[t] = 0.9995 * asin(s_est);
            if (!(psi[t] > 1e-6 && psi[t] < HALF_PI_IV.lo - 1e-6)) { ok = false; break; }
            psi_sum_fl += psi[t];
        }
        if (!ok || psi_sum_fl <= 0.5 * M_PI + 1e-6) continue;

        IV psi_sum = iv_add(iv_pt(psi[0]), iv_add(iv_pt(psi[1]), iv_pt(psi[2])));
        if (!(psi_sum.lo > HALF_PI_IV.hi)) continue;

        bool all3 = true;
        for (int t = 0; t < 3; t++) {
            IV k_iv = iv_Kq(iv_pt(psi[t]), Qlo_iv);
            IV lhs_iv = iv_mul(iv_pt(2.0), iv_mul(iv_sqrt(iv_pt(m_prod_lo[t])), k_iv));
            if (!(lhs_iv.lo > Br_hi[t])) { all3 = false; break; }
        }
        if (all3) return true;
    }
    return false;
}

/* ==========================================================================
 * Certificate E / G Helper: Combined-Gradient Tangent + Q-Sliced Energy-Jensen
 * Returns: 0 = uncertified, 1 = Cert E, 2 = Cert G
 * ========================================================================== */
static int try_cert_E_slice(const IV M_mid[MAX_N], const IV M_box[MAX_N],
                            const double z_mid[MAX_N], const IV dZ[MAX_N],
                            IV z2_sum, IV Qs, int j_star, const double th_cand[MAX_N], double *out_gap) {
    int n = G_N, nm1 = G_NM1;
    double mj_hi = (M_box[j_star].hi < 0.5) ? M_box[j_star].hi : 0.499999999;
    if (mj_hi >= 0.4999) { *out_gap = 1e9; return 0; }

    IV Qhi_iv = iv_pt(Qs.hi);
    IV HF[MAX_N][MAX_N];
    for (int i = 0; i < n; i++) {
        HF[i][i] = iv_pt(0.0);
        for (int j = i + 1; j < n; j++) {
            IV th_j = (j == nm1) ? TWO_PI_IV : iv_pt(th_cand[j]);
            IV phi = iv_div(iv_sub(th_j, iv_pt(th_cand[i])), iv_pt(2.0));
            if (phi.lo <= 1e-5 || phi.hi >= PI_IV.lo - 1e-5) { *out_gap = 1e9; return 0; }
            IV wq = iv_Wq(phi, Qhi_iv);
            IV s2 = iv_sq(iv_sin(phi));
            HF[i][j] = HF[j][i] = iv_add(wq, iv_mul(iv_pt(0.5), s2));
        }
    }

    /* Bound 1: direct non-negative simplex bound (tight when some M_box.lo <= 0) */
    double m_pos_hi[MAX_N], m_pos_lo[MAX_N], sum_m2_pos_lo = 0.0;
    for (int j = 0; j < n; j++) {
        m_pos_lo[j] = (M_box[j].lo > 0.0) ? M_box[j].lo : 0.0;
        m_pos_hi[j] = (M_box[j].hi < 0.5) ? M_box[j].hi : 0.5;
        if (m_pos_hi[j] <= 0.0) { *out_gap = -1.0; return 1; }
        sum_m2_pos_lo = rd_dn(sum_m2_pos_lo + rd_dn(m_pos_lo[j] * m_pos_lo[j]));
    }
    double mHFm_pos_hi = 0.0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            mHFm_pos_hi = rd_up(mHFm_pos_hi + rd_up(2.0 * rd_up(rd_up(m_pos_hi[i] * m_pos_hi[j]) * HF[i][j].hi)));

    IV one_p_3q = iv_add(iv_pt(1.0), iv_mul(iv_pt(3.0), Qhi_iv));
    double lhs_const_lo = iv_L_jensen_pt(mj_hi, Qs.lo).lo;
    double best_sum_m2_lo = iv_add(INV_N_IV, z2_sum).lo;
    if (sum_m2_pos_lo > best_sum_m2_lo) best_sum_m2_lo = sum_m2_pos_lo;
    double two_U_pos = rd_up(mHFm_pos_hi - 0.25);
    if (two_U_pos < 0.0) two_U_pos = 0.0;
    IV rhs_pos = iv_add(iv_mul(one_p_3q, iv_pt(two_U_pos)), iv_pt(rd_up(1.0 - best_sum_m2_lo)));
    double gap = rd_up(rhs_pos.hi - lhs_const_lo);
    if (gap < 0.0) { *out_gap = gap; return 1; }

    /* Bound 2: combined-gradient centered form exploiting strict convexity of L(1 - m_j, q) and -||z||^2 */
    IV c0 = iv_pt(0.0), HF_Mmid[MAX_N];
    for (int i = 0; i < n; i++) HF_Mmid[i] = iv_pt(0.0);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            c0 = iv_add(c0, iv_mul(iv_pt(2.0), iv_mul(iv_mul(M_mid[i], M_mid[j]), HF[i][j])));
            HF_Mmid[i] = iv_add(HF_Mmid[i], iv_mul(HF[i][j], M_mid[j]));
            HF_Mmid[j] = iv_add(HF_Mmid[j], iv_mul(HF[i][j], M_mid[i]));
        }
    }
    IV HFU[MAX_N][MAX_N];
    for (int i = 0; i < n; i++)
        for (int b = 0; b < nm1; b++) {
            IV s = iv_pt(0.0);
            for (int j = 0; j < n; j++) if (j != i) s = iv_add(s, iv_mul(HF[i][j], U_iv[b][j]));
            HFU[i][b] = s;
        }
    IV c2 = iv_pt(0.0);
    for (int a = 0; a < nm1; a++) {
        IV q_aa = iv_pt(0.0);
        for (int i = 0; i < n; i++) q_aa = iv_add(q_aa, iv_mul(U_iv[a][i], HFU[i][a]));
        c2 = iv_add(c2, iv_mul(q_aa, iv_sq(dZ[a])));
        for (int b = a + 1; b < nm1; b++) {
            IV q_ab = iv_pt(0.0);
            for (int i = 0; i < n; i++) q_ab = iv_add(q_ab, iv_mul(U_iv[a][i], HFU[i][b]));
            c2 = iv_add(c2, iv_mul(iv_pt(2.0), iv_mul(q_ab, iv_mul(dZ[a], dZ[b]))));
        }
    }

    if (M_mid[j_star].hi < 0.4999) {
        IV zmid2 = iv_pt(0.0);
        for (int a = 0; a < nm1; a++) zmid2 = iv_add(zmid2, iv_sq(iv_pt(z_mid[a])));
        IV L_mid = iv_L_jensen_iv(M_mid[j_star], Qs.lo);
        IV neg_dL = iv_neg_dL_dm(M_mid[j_star], Qs.lo);

        IV val0 = iv_sub(
            iv_add(iv_mul(one_p_3q, iv_sub(c0, iv_pt(0.25))),
                   iv_sub(iv_sub(iv_pt(1.0), INV_N_IV), zmid2)),
            L_mid
        );
        IV lin_tot = iv_pt(0.0);
        for (int a = 0; a < nm1; a++) {
            IV proj = iv_pt(0.0);
            for (int j = 0; j < n; j++) proj = iv_add(proj, iv_mul(U_iv[a][j], HF_Mmid[j]));
            IV ga = iv_add(
                iv_sub(iv_mul(iv_mul(iv_pt(2.0), one_p_3q), proj), iv_mul(iv_pt(2.0), iv_pt(z_mid[a]))),
                iv_mul(neg_dL, U_iv[a][j_star])
            );
            lin_tot = iv_add(lin_tot, iv_mul(ga, dZ[a]));
        }
        IV diff_tot = iv_add(iv_add(val0, lin_tot), iv_mul(one_p_3q, c2));
        if (diff_tot.hi < gap) gap = diff_tot.hi;
        if (diff_tot.hi < 0.0) { *out_gap = diff_tot.hi; return 1; }
    }

    /* For n = 6, test Bipartite Log-Convex Gap-Sum Exclusion (Cert G) using tight Omega_hi */
    if (G_N == 6) {
        double Omega_hi = rhs_pos.hi;
        IV c1_iv = iv_mul(iv_pt(2.0), dot_dM_vec(dZ, HF_Mmid));
        IV mHFm_cen = iv_add(iv_add(c0, c1_iv), c2);
        double two_U_cen = rd_up(mHFm_cen.hi - 0.25);
        if (two_U_cen < 0.0) two_U_cen = 0.0;
        double om_cen = iv_add(iv_mul(one_p_3q, iv_pt(two_U_cen)), iv_pt(rd_up(1.0 - best_sum_m2_lo))).hi;
        if (om_cen < Omega_hi) Omega_hi = om_cen;
        if (try_cert_G_n6(M_box, Qs, Omega_hi)) {
            *out_gap = -1.0;
            return 2;
        }
    }
    *out_gap = gap;
    return 0;
}

static int try_cert_E_with_th(const IV M_mid[MAX_N], const IV M_box[MAX_N],
                              const double z_mid[MAX_N], const IV dZ[MAX_N],
                              IV z2_sum, IV Q, int j_star, const double th_cand[MAX_N]) {
    int nm1 = G_NM1;
    if (!(th_cand[0] > 1e-5 && th_cand[nm1 - 1] < TWO_PI_IV.lo - 1e-5)) return 0;
    for (int r = 0; r < nm1 - 1; r++) if (th_cand[r + 1] <= th_cand[r] + 1e-5) return 0;

    double gap1 = 1e9;
    int r1 = try_cert_E_slice(M_mid, M_box, z_mid, dZ, z2_sum, Q, j_star, th_cand, &gap1);
    if (r1 > 0) return r1;

    /* On near-misses, partition Q into 8 contiguous bit-exact sub-intervals sharing endpoints */
    if (gap1 < ((G_N == 6) ? 1.80 : 0.60) && (Q.hi - Q.lo) > 1e-4) {
        double qm = 0.5 * (Q.lo + Q.hi);
        double q1 = 0.5 * (Q.lo + qm), q3 = 0.5 * (qm + Q.hi);
        double qpts[9] = {Q.lo, 0.5 * (Q.lo + q1), q1, 0.5 * (q1 + qm), qm,
                          0.5 * (qm + q3), q3, 0.5 * (q3 + Q.hi), Q.hi};
        for (int s = 0; s < 8; s++) if (!(qpts[s] <= qpts[s + 1])) return 0;
        int used_kind = 1;
        for (int s = 0; s < 8; s++) {
            double gs = 1e9;
            int rs = try_cert_E_slice(M_mid, M_box, z_mid, dZ, z2_sum, iv_make(qpts[s], qpts[s + 1]), j_star, th_cand, &gs);
            if (rs == 0) return 0;
            if (rs == 2) used_kind = 2;
        }
        return used_kind;
    }
    return 0;
}

/* ==========================================================================
 * Certificate O: Edge-Sum Symmetrized Schur Complement + K-Segment Radial FTC
 * ========================================================================== */
static bool certify_origin_subbox(const IV Zh[MAX_N], IV Q, double q_mid, IV dQ) {
    int n = G_N, nm1 = G_NM1;

    double zh_mid[MAX_N];
    IV dZh[MAX_N];
    for (int a = 0; a < nm1; a++) {
        zh_mid[a] = 0.5 * (Zh[a].lo + Zh[a].hi);
        dZh[a] = iv_sub(Zh[a], iv_pt(zh_mid[a]));
    }

    IV Mh_mid[MAX_N], Mh_box[MAX_N];
    double mh_fl[MAX_N];
    for (int j = 0; j < n; j++) {
        IV mm = INV_N_IV, dm = iv_pt(0.0);
        double mf = 1.0 / (double)n;
        for (int a = 0; a < nm1; a++) {
            mm = iv_add(mm, iv_mul(iv_pt(zh_mid[a]), U_iv[a][j]));
            dm = iv_add(dm, iv_mul(dZh[a], U_iv[a][j]));
            mf += zh_mid[a] * U_fl[a][j];
        }
        Mh_mid[j] = mm;
        Mh_box[j] = iv_add(mm, dm);
        if (Mh_box[j].lo <= 1e-4) return false;
        mh_fl[j] = mf;
    }

    double th_h[MAX_N], Kz_h[MAX_N][MAX_N], Kq_h[MAX_N];
    solve_theta_and_K_fl(mh_fl, q_mid, NULL, 15, th_h, Kz_h, Kq_h);
    if (!(th_h[0] > 1e-5 && th_h[nm1 - 1] < TWO_PI_IV.lo - 1e-5)) return false;
    for (int r = 0; r < nm1 - 1; r++) if (th_h[r + 1] <= th_h[r] + 1e-5) return false;

    IV D0_h[MAX_N][MAX_N];
    double alpha_lo = 0.0;
    if (!lock_angle_ball(Mh_mid, Mh_box, dZh, Q, q_mid, dQ, th_h, Kz_h, Kq_h, D0_h, &alpha_lo, true, NULL))
        return false;

    double s1_fl = sin(M_PI / (double)n);
    double A1_fl = 1.0 - q_mid + q_mid * s1_fl * s1_fl;
    double gamma_fl = 0.5 * (1.0 + 3.0 * q_mid * s1_fl * s1_fl / A1_fl);
    IV gam_iv = iv_pt(gamma_fl);

    IV e_Kq[MAX_N][MAX_N], e_wH[MAX_N][MAX_N], e_cs[MAX_N][MAX_N], e_ca[MAX_N][MAX_N];
    double H_fl[MAX_N][MAX_N] = {{0}};
    double Sg_fl[MAX_N][MAX_N] = {{0}};

    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            IV phi = iv_div(D0_h[i][j], iv_pt(2.0));
            if (phi.lo <= 1e-5 || phi.hi >= PI_IV.lo - 1e-5) return false;
            IV kq = iv_Kq(phi, Q);
            IV tq = iv_Tq(phi, Q);
            IV f2 = iv_f2q(phi, Q);
            IV s = iv_sin(phi);
            IV s2 = iv_sq(s);
            IV Aq = iv_Aq_iv(s, Q);
            IV c_fac = iv_mul(iv_pt(0.5), iv_add(iv_pt(1.0), iv_mul(iv_pt(3.0), iv_div(iv_mul(Q, s2), Aq))));

            e_Kq[i][j] = kq;
            e_wH[i][j] = iv_mul(gam_iv, iv_mul(iv_mul(Mh_box[i], Mh_box[j]), f2));
            e_cs[i][j] = iv_mul(iv_mul(iv_pt(0.5), iv_add(gam_iv, c_fac)), tq);
            e_ca[i][j] = iv_mul(iv_mul(iv_pt(0.5), iv_sub(gam_iv, c_fac)), tq);

            double w_mid = 0.5 * (e_wH[i][j].lo + e_wH[i][j].hi);
            double cs_mid = 0.5 * (e_cs[i][j].lo + e_cs[i][j].hi);
            H_fl[i][i] += w_mid; H_fl[j][j] += w_mid;
            H_fl[i][j] -= w_mid; H_fl[j][i] -= w_mid;
            for (int a = 0; a < nm1; a++) {
                double mv = mh_fl[j] * U_fl[a][i] + mh_fl[i] * U_fl[a][j];
                Sg_fl[i][a] += cs_mid * mv;
                Sg_fl[j][a] -= cs_mid * mv;
            }
        }
    }

    /* Fixed real trial matrix LU_fl (n x nm1) from float midpoint solve (H_fl + 1*1^T) LU_fl = Sg_fl */
    double Msys[MAX_N][2 * MAX_N] = {{0}};
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) Msys[i][j] = H_fl[i][j] + 1.0;
        for (int a = 0; a < nm1; a++) Msys[i][n + a] = Sg_fl[i][a];
    }
    int ncols = n + nm1;
    for (int col = 0; col < n; col++) {
        int piv = col;
        for (int r = col + 1; r < n; r++) if (fabs(Msys[r][col]) > fabs(Msys[piv][col])) piv = r;
        if (fabs(Msys[piv][col]) < 1e-13) return false;
        if (piv != col) {
            for (int j = col; j < ncols; j++) { double t = Msys[col][j]; Msys[col][j] = Msys[piv][j]; Msys[piv][j] = t; }
        }
        double div = Msys[col][col];
        for (int j = col; j < ncols; j++) Msys[col][j] /= div;
        for (int r = 0; r < n; r++) {
            if (r != col) {
                double f = Msys[r][col];
                for (int j = col; j < ncols; j++) Msys[r][j] -= f * Msys[col][j];
            }
        }
    }
    double LU_fl[MAX_N][MAX_N];
    for (int i = 0; i < n; i++)
        for (int a = 0; a < nm1; a++) {
            LU_fl[i][a] = Msys[i][n + a];
            if (!isfinite(LU_fl[i][a])) return false;
        }

    IV AgU[MAX_N][MAX_N];
    for (int i = 0; i < n; i++)
        for (int a = 0; a < nm1; a++) AgU[i][a] = iv_pt(0.0);

    IV Qub[MAX_N][MAX_N];
    for (int a = 0; a < nm1; a++)
        for (int b = 0; b < nm1; b++) Qub[a][b] = iv_pt(0.0);

    /* Exact equilibrium edge-sum assembly (zero diagonal/Laplacian cancellation!) */
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            IV mv[MAX_N], deta[MAX_N];
            for (int a = 0; a < nm1; a++) {
                mv[a] = iv_add(iv_mul(Mh_box[j], U_iv[a][i]), iv_mul(Mh_box[i], U_iv[a][j]));
                deta[a] = iv_sub(iv_pt(LU_fl[i][a]), iv_pt(LU_fl[j][a]));
                IV ag_term = iv_mul(e_ca[i][j], mv[a]);
                AgU[i][a] = iv_add(AgU[i][a], ag_term);
                AgU[j][a] = iv_sub(AgU[j][a], ag_term);
            }
            for (int a = 0; a < nm1; a++) {
                for (int b = a; b < nm1; b++) {
                    IV dm_e = iv_mul(e_Kq[i][j], iv_add(iv_mul(U_iv[a][i], U_iv[b][j]), iv_mul(U_iv[a][j], U_iv[b][i])));
                    IV ls_e = iv_mul(e_cs[i][j], iv_add(iv_mul(deta[a], mv[b]), iv_mul(deta[b], mv[a])));
                    IV lhl_e = iv_mul(e_wH[i][j], iv_mul(deta[a], deta[b]));
                    IV delta_e = iv_add(iv_sub(dm_e, ls_e), lhl_e);
                    Qub[a][b] = iv_add(Qub[a][b], delta_e);
                }
            }
        }
    }

    IV inv_gam_alpha = iv_div(iv_pt(1.0), iv_mul(gam_iv, iv_pt(alpha_lo)));
    for (int a = 0; a < nm1; a++) {
        for (int b = a; b < nm1; b++) {
            IV aa_ab = iv_pt(0.0);
            for (int i = 0; i < n; i++) aa_ab = iv_add(aa_ab, iv_mul(AgU[i][a], AgU[i][b]));
            Qub[a][b] = iv_add(Qub[a][b], iv_mul(inv_gam_alpha, aa_ab));
            Qub[b][a] = Qub[a][b];
        }
    }

    /* Fast Gershgorin negativity check */
    bool gersh_ok = true;
    for (int a = 0; a < nm1; a++) {
        double row_ub = Qub[a][a].hi;
        for (int b = 0; b < nm1; b++) {
            if (b != a) row_ub = rd_up(row_ub + iv_abs_hi(Qub[a][b]));
        }
        if (!(row_ub < 0.0)) { gersh_ok = false; break; }
    }
    if (gersh_ok) return true;

    /* Diagonal-hi + off-diagonal Weyl Cholesky fallback:
     * Since v_a^2 >= 0, Q_aa v_a^2 <= Qub[a][a].hi * v_a^2 (zero diagonal radius!),
     * and off-diagonal perturbations satisfy |delta_ab| <= rad_ab -> ||Rad_off||_F. */
    double M_neg[MAX_N][MAX_N];
    double rad_off_sq_hi = 0.0;
    for (int a = 0; a < nm1; a++) {
        M_neg[a][a] = -Qub[a][a].hi;
        for (int b = a + 1; b < nm1; b++) {
            double mid = 0.5 * (Qub[a][b].lo + Qub[a][b].hi);
            double r1 = rd_up(Qub[a][b].hi - mid);
            double r2 = rd_up(mid - Qub[a][b].lo);
            double rad = (r1 > r2) ? r1 : r2;
            M_neg[a][b] = M_neg[b][a] = -mid;
            rad_off_sq_hi = rd_up(rad_off_sq_hi + rd_up(2.0 * rd_up(rad * rad)));
        }
    }
    double r_frob = rd_up(sqrt(rad_off_sq_hi > 0.0 ? rad_off_sq_hi : 0.0));
    IV ChA[MAX_N][MAX_N], ChL[MAX_N][MAX_N];
    for (int a = 0; a < nm1; a++) {
        for (int b = 0; b < nm1; b++) ChA[a][b] = iv_pt(M_neg[a][b]);
        ChA[a][a] = iv_sub(ChA[a][a], iv_pt(r_frob));
    }
    for (int i = 0; i < nm1; i++) {
        for (int j = 0; j < i; j++) {
            IV sum = ChA[i][j];
            for (int k = 0; k < j; k++) sum = iv_sub(sum, iv_mul(ChL[i][k], ChL[j][k]));
            ChL[i][j] = iv_div(sum, ChL[j][j]);
        }
        IV diag = ChA[i][i];
        for (int k = 0; k < i; k++) diag = iv_sub(diag, iv_sq(ChL[i][k]));
        if (!(diag.lo > 0.0)) return false;
        ChL[i][i] = iv_sqrt(diag);
    }
    return true;
}

static bool try_cert_origin_q(const IV Z[MAX_D], IV Q, double q_mid, IV dQ, double z_max_rad) {
    int nm1 = G_NM1;
    const int Ks[3] = {1, 4, 8};
    int nK = (z_max_rad < 0.035) ? 3 : (z_max_rad < 0.09) ? 2 : 1;
    for (int ki = 0; ki < nK; ki++) {
        int K = Ks[ki];
        bool all_seg_ok = true;
        for (int s = 0; s < K; s++) {
            IV Tseg = iv_div(iv_make((double)s, (double)(s + 1)), iv_pt((double)K));
            if (s == 0) Tseg.lo = 0.0;
            if (s == K - 1) Tseg.hi = 1.0;
            IV Zh[MAX_N];
            for (int a = 0; a < nm1; a++) Zh[a] = iv_mul(Tseg, Z[a]);
            if (!certify_origin_subbox(Zh, Q, q_mid, dQ)) {
                all_seg_ok = false;
                break;
            }
        }
        if (all_seg_ok) return true;
    }
    return false;
}

static bool try_cert_origin(const IV Z[MAX_D], IV Q, double q_mid, IV dQ, double z_max_rad) {
    if (try_cert_origin_q(Z, Q, q_mid, dQ, z_max_rad)) return true;
    if (z_max_rad < 0.06 && (Q.hi - Q.lo) > 0.008) {
        int nq = (Q.hi - Q.lo > 0.04) ? 8 : 4;
        double qpts[9];
        qpts[0] = Q.lo; qpts[nq] = Q.hi;
        double qm = 0.5 * (Q.lo + Q.hi);
        if (nq == 4) {
            qpts[1] = 0.5 * (Q.lo + qm); qpts[2] = qm; qpts[3] = 0.5 * (qm + Q.hi);
        } else {
            double q1 = 0.5 * (Q.lo + qm), q3 = 0.5 * (qm + Q.hi);
            qpts[1] = 0.5 * (Q.lo + q1); qpts[2] = q1; qpts[3] = 0.5 * (q1 + qm); qpts[4] = qm;
            qpts[5] = 0.5 * (qm + q3); qpts[6] = q3; qpts[7] = 0.5 * (q3 + Q.hi);
        }
        for (int s = 0; s < nq; s++) if (!(qpts[s] <= qpts[s + 1])) return false;
        for (int s = 0; s < nq; s++) {
            IV Qs = iv_make(qpts[s], qpts[s + 1]);
            double qsm = 0.5 * (Qs.lo + Qs.hi);
            IV dQs = iv_sub(Qs, iv_pt(qsm));
            if (!try_cert_origin_q(Z, Qs, qsm, dQs, z_max_rad)) return false;
        }
        return true;
    }
    return false;
}

/* ==========================================================================
 * Dynamic Work-Stealing Task Pool (deterministic bisection tree, 100% CPU use)
 * ========================================================================== */
#define MAX_SPLIT_DEPTH 14
#define POOL_CAP (1 << 20)

typedef struct {
    IV Z[MAX_D];
    int depth;
    bool has_th;
    double th[MAX_N];
} PoolItem;

static PoolItem *g_pool = NULL;
static int g_pool_top = 0;
static int g_active_workers = 0;
static atomic_int g_idle_workers;
static atomic_bool g_abort_flag;
static int g_split_depth = 12;
static int g_init_tasks = 0;
static int g_done_init = 0;
static pthread_mutex_t g_pool_mtx = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_pool_cv = PTHREAD_COND_INITIALIZER;

static bool pool_try_offload(const IV Z[MAX_D], int depth, const double *th_fl) {
    if (atomic_load_explicit(&g_idle_workers, memory_order_acquire) <= 0 || depth > 55) return false;
    bool pushed = false;
    pthread_mutex_lock(&g_pool_mtx);
    if (atomic_load_explicit(&g_idle_workers, memory_order_acquire) > 0 && g_pool_top < POOL_CAP) {
        PoolItem *it = &g_pool[g_pool_top++];
        for (int a = 0; a < G_DIM; a++) it->Z[a] = Z[a];
        it->depth = depth;
        if (th_fl != NULL) {
            it->has_th = true;
            for (int j = 0; j < G_N; j++) it->th[j] = th_fl[j];
        } else {
            it->has_th = false;
        }
        pushed = true;
        pthread_cond_signal(&g_pool_cv);
    }
    pthread_mutex_unlock(&g_pool_mtx);
    return pushed;
}

/* ==========================================================================
 * Main Recursive Box Verifier
 * ========================================================================== */
static bool certify_box(const IV Z[MAX_D], int depth, const double *parent_th, Stats *st) {
    int n = G_N, nm1 = G_NM1;
    st->visited++;
    if (depth > st->max_depth) st->max_depth = depth;

    /* 1. D_n fundamental sector: 0 <= y1 <= tan(pi/n) * x1 */
    if (Z[1].lo > rd_up(TAN_PI_N_IV.hi * Z[0].hi)) {
        st->pruned_sector++;
        return true;
    }

    /* 2. Spherical norm bound: ||z||_2^2 < 1/2 - 1/n */
    IV z2_sum = iv_pt(0.0);
    for (int a = 0; a < nm1; a++) z2_sum = iv_add(z2_sum, iv_sq(Z[a]));
    if (z2_sum.lo >= SPHERE_RHS_IV.hi) {
        st->pruned_sphere++;
        return true;
    }

    /* 3. Midpoint & centered mass intervals + q interval */
    double z_mid[MAX_N];
    IV dZ[MAX_N];
    double box_max_w = 0.0;
    double z_max_rad = 0.0;
    for (int a = 0; a < nm1; a++) {
        z_mid[a] = 0.5 * (Z[a].lo + Z[a].hi);
        dZ[a] = iv_sub(Z[a], iv_pt(z_mid[a]));
        double w = Z[a].hi - Z[a].lo;
        if (w > box_max_w) box_max_w = w;
        double rad = iv_abs_hi(Z[a]);
        if (rad > z_max_rad) z_max_rad = rad;
    }
    IV Q = Z[nm1];
    double q_mid = 0.5 * (Q.lo + Q.hi);
    IV dQ = iv_sub(Q, iv_pt(q_mid));
    if (Q.hi - Q.lo > box_max_w) box_max_w = Q.hi - Q.lo;

    IV M_mid[MAX_N], M_box[MAX_N];
    double m_fl[MAX_N];
    bool all_pos = true;
    for (int j = 0; j < n; j++) {
        IV mm = INV_N_IV, dm = iv_pt(0.0);
        double mf = 1.0 / (double)n;
        for (int a = 0; a < nm1; a++) {
            mm = iv_add(mm, iv_mul(iv_pt(z_mid[a]), U_iv[a][j]));
            dm = iv_add(dm, iv_mul(dZ[a], U_iv[a][j]));
            mf += z_mid[a] * U_fl[a][j];
        }
        M_mid[j] = mm;
        M_box[j] = iv_add(mm, dm);
        if (M_box[j].hi <= X_FLOOR_N || M_box[j].lo >= 0.5) {
            st->pruned_mass++;
            return true;
        }
        if (M_box[j].lo <= 1e-5) all_pos = false;
        m_fl[j] = (mf > 1e-4) ? mf : 1e-4;
    }

    double th_fl[MAX_N], Kz_fl[MAX_N][MAX_N], Kq_fl[MAX_N];
    int niters = (parent_th != NULL && box_max_w < 0.04) ? 5 : 20;
    solve_theta_and_K_fl(m_fl, q_mid, parent_th, niters, th_fl, Kz_fl, Kq_fl);

    bool valid_th = (th_fl[0] > 1e-5 && th_fl[nm1 - 1] < TWO_PI_IV.lo - 1e-5);
    for (int r = 0; r < nm1 - 1; r++) if (th_fl[r + 1] <= th_fl[r] + 1e-5) valid_th = false;

    /* ======================================================================
     * CERTIFICATE E / G: Per-Box Energy-Jensen & (n=6) Bipartite Gap-Sum
     * ====================================================================== */
    {
        int j_star = 0;
        for (int j = 1; j < n; j++) if (M_box[j].hi < M_box[j_star].hi) j_star = j;
        if (M_box[j_star].hi < 0.4999) {
            int res = valid_th ? try_cert_E_with_th(M_mid, M_box, z_mid, dZ, z2_sum, Q, j_star, th_fl) : 0;
            if (res > 0) {
                if (res == 1) st->certE_energy++; else st->certG_gapsum++;
                return true;
            }
            if (!all_pos) {
                double m_soft[MAX_N], s_tot = 0.0;
                for (int j = 0; j < n; j++) { m_soft[j] = (m_fl[j] > 0.05) ? m_fl[j] : 0.05; s_tot += m_soft[j]; }
                for (int j = 0; j < n; j++) m_soft[j] /= s_tot;
                double th_soft[MAX_N];
                solve_theta_and_K_fl(m_soft, q_mid, TH_REG_FL, 10, th_soft, NULL, NULL);
                res = try_cert_E_with_th(M_mid, M_box, z_mid, dZ, z2_sum, Q, j_star, th_soft);
                if (res > 0) {
                    if (res == 1) st->certE_energy++; else st->certG_gapsum++;
                    return true;
                }
                res = try_cert_E_with_th(M_mid, M_box, z_mid, dZ, z2_sum, Q, j_star, TH_REG_FL);
                if (res > 0) {
                    if (res == 1) st->certE_energy++; else st->certG_gapsum++;
                    return true;
                }
            }
        }
    }

    bool contains_zero = true;
    for (int a = 0; a < nm1; a++) {
        if (Z[a].lo > 0.0 || Z[a].hi < 0.0) { contains_zero = false; break; }
    }

    /* ======================================================================
     * CERTIFICATE P: Direct Radial Mismatch (M_i.lo > M_j.hi) & Outer Phi_q(m) < 0
     * ====================================================================== */
    double axis_err[MAX_D] = {0};
    bool has_axis_err = false;
    if (valid_th && all_pos && !contains_zero) {
        IV D0[MAX_N][MAX_N];
        double alpha_lo = 0.0;
        bool lok = lock_angle_ball(M_mid, M_box, dZ, Q, q_mid, dQ, th_fl, Kz_fl, Kq_fl, D0, &alpha_lo, false, axis_err);
        if (!lok) {
            double esum = 0.0;
            for (int a = 0; a < G_DIM; a++) esum += axis_err[a];
            has_axis_err = (esum > 0.0);
        }
        if (lok) {
            bool d0_ok = true;
            double K_mid_fl[MAX_N][MAX_N] = {{0}};
            IV dK_iv[MAX_N][MAX_N], M_rad[MAX_N];
            for (int i = 0; i < n; i++) M_rad[i] = iv_pt(0.0);
            for (int i = 0; i < n && d0_ok; i++) {
                dK_iv[i][i] = iv_pt(0.0);
                for (int j = i + 1; j < n; j++) {
                    IV phi = iv_div(D0[i][j], iv_pt(2.0));
                    if (phi.lo <= 1e-5 || phi.hi >= PI_IV.lo - 1e-5) { d0_ok = false; break; }
                    IV k_iv = iv_Kq(phi, Q);
                    M_rad[i] = iv_add(M_rad[i], iv_mul(M_box[j], k_iv));
                    M_rad[j] = iv_add(M_rad[j], iv_mul(M_box[i], k_iv));
                    double km = 0.5 * (k_iv.lo + k_iv.hi);
                    K_mid_fl[i][j] = K_mid_fl[j][i] = km;
                    dK_iv[i][j] = dK_iv[j][i] = iv_sub(k_iv, iv_pt(km));
                }
            }
            if (d0_ok) {
                double max_Mlo = -1.0, min_Mhi = INFINITY;
                for (int i = 0; i < n; i++) {
                    if (M_rad[i].lo > max_Mlo) max_Mlo = M_rad[i].lo;
                    if (M_rad[i].hi < min_Mhi) min_Mhi = M_rad[i].hi;
                }
                if (max_Mlo > min_Mhi) {
                    st->certP_phi++;
                    return true;
                }
                IV delta_box[MAX_N], delta_mid[MAX_N];
                for (int i = 0; i < n; i++) {
                    delta_box[i] = iv_sub(M_box[i], INV_N_IV);
                    delta_mid[i] = iv_sub(M_mid[i], INV_N_IV);
                }
                IV K_m_mid[MAX_N], K_dm_mid[MAX_N];
                for (int i = 0; i < n; i++) {
                    K_m_mid[i] = iv_pt(0.0);
                    K_dm_mid[i] = iv_pt(0.0);
                    for (int j = 0; j < n; j++) {
                        if (j != i) {
                            IV km = iv_pt(K_mid_fl[i][j]);
                            K_m_mid[i] = iv_add(K_m_mid[i], iv_mul(km, M_mid[j]));
                            K_dm_mid[i] = iv_add(K_dm_mid[i], iv_mul(km, delta_mid[j]));
                        }
                    }
                }
                IV val0 = iv_pt(0.0), grad_vec[MAX_N];
                for (int i = 0; i < n; i++) {
                    val0 = iv_add(val0, iv_mul(delta_mid[i], K_m_mid[i]));
                    grad_vec[i] = iv_add(K_m_mid[i], K_dm_mid[i]);
                }
                IV term_lin = dot_dM_vec(dZ, grad_vec);

                IV KU[MAX_N][MAX_N];
                for (int i = 0; i < n; i++) {
                    for (int b = 0; b < nm1; b++) {
                        IV s = iv_pt(0.0);
                        for (int j = 0; j < n; j++) if (j != i) s = iv_add(s, iv_mul(iv_pt(K_mid_fl[i][j]), U_iv[b][j]));
                        KU[i][b] = s;
                    }
                }
                IV term_quad = iv_pt(0.0);
                for (int a = 0; a < nm1; a++) {
                    IV q_aa = iv_pt(0.0);
                    for (int i = 0; i < n; i++) q_aa = iv_add(q_aa, iv_mul(U_iv[a][i], KU[i][a]));
                    term_quad = iv_add(term_quad, iv_mul(q_aa, iv_sq(dZ[a])));
                    for (int b = a + 1; b < nm1; b++) {
                        IV q_ab = iv_pt(0.0);
                        for (int i = 0; i < n; i++) q_ab = iv_add(q_ab, iv_mul(U_iv[a][i], KU[i][b]));
                        term_quad = iv_add(term_quad, iv_mul(iv_pt(2.0), iv_mul(q_ab, iv_mul(dZ[a], dZ[b]))));
                    }
                }

                IV term_dK = iv_pt(0.0);
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        IV pair_mm = iv_add(iv_mul(delta_box[i], M_box[j]), iv_mul(delta_box[j], M_box[i]));
                        term_dK = iv_add(term_dK, iv_mul(pair_mm, dK_iv[i][j]));
                    }
                }

                IV Phi_tot = iv_add(iv_add(val0, term_lin), iv_add(term_quad, term_dK));
                if (Phi_tot.hi < 0.0) {
                    st->certP_phi++;
                    return true;
                }
            }
        }
    }

    /* ======================================================================
     * CERTIFICATE O: Origin / Near-Origin Radial FTC Hull Box
     * ====================================================================== */
    if (contains_zero || z_max_rad < 0.14) {
        if (try_cert_origin(Z, Q, q_mid, dQ, z_max_rad)) {
            st->certO_origin++;
            return true;
        }
    }

    if (depth >= 90) {
        fprintf(stderr, "MAX DEPTH 90 REACHED ON BOX (n=%d):\n", n);
        for (int a = 0; a < G_DIM; a++) fprintf(stderr, "  Z[%d] = [%.12g, %.12g]\n", a, Z[a].lo, Z[a].hi);
        return false;
    }

    int widest = 0;
    if (has_axis_err) {
        double best_err = -1.0;
        for (int a = 0; a < G_DIM; a++) {
            if (axis_err[a] > best_err && (Z[a].hi - Z[a].lo) > 1e-12) {
                best_err = axis_err[a];
                widest = a;
            }
        }
    } else {
        double best_score = Z[0].hi - Z[0].lo;
        for (int a = 1; a < G_DIM; a++) {
            double w = Z[a].hi - Z[a].lo;
            double score = (a == nm1) ? (0.5 * w) : w;
            if (score > best_score) { best_score = score; widest = a; }
        }
    }
    double mid = 0.5 * (Z[widest].lo + Z[widest].hi);
    if (!(Z[widest].lo < mid && mid < Z[widest].hi)) {
        fprintf(stderr, "FATAL: bisection underflow on axis %d\n", widest);
        return false;
    }
    IV Z_l[MAX_D], Z_r[MAX_D];
    for (int a = 0; a < G_DIM; a++) { Z_l[a] = Z[a]; Z_r[a] = Z[a]; }
    Z_l[widest] = iv_make(Z[widest].lo, mid);
    Z_r[widest] = iv_make(mid, Z[widest].hi);

    if (atomic_load_explicit(&g_abort_flag, memory_order_acquire)) return false;
    const double *pass_th = valid_th ? th_fl : NULL;
    if (pool_try_offload(Z_r, depth + 1, pass_th)) {
        return certify_box(Z_l, depth + 1, pass_th, st);
    }
    return certify_box(Z_l, depth + 1, pass_th, st) && certify_box(Z_r, depth + 1, pass_th, st);
}

typedef struct { Stats st; bool ok; } WorkerArg;

static void build_tasks(const IV Z[MAX_D], int d) {
    if (d == g_split_depth) {
        PoolItem *it = &g_pool[g_pool_top++];
        for (int a = 0; a < G_DIM; a++) it->Z[a] = Z[a];
        it->depth = g_split_depth;
        it->has_th = false;
        g_init_tasks++;
        return;
    }
    int widest = 0;
    double best_score = Z[0].hi - Z[0].lo;
    for (int a = 1; a < G_DIM; a++) {
        double w = Z[a].hi - Z[a].lo;
        double score = (a == G_NM1) ? (0.5 * w) : w;
        if (score > best_score) { best_score = score; widest = a; }
    }
    double mid = 0.5 * (Z[widest].lo + Z[widest].hi);
    IV Z_l[MAX_D], Z_r[MAX_D];
    for (int a = 0; a < G_DIM; a++) { Z_l[a] = Z[a]; Z_r[a] = Z[a]; }
    Z_l[widest] = iv_make(Z[widest].lo, mid);
    Z_r[widest] = iv_make(mid, Z[widest].hi);
    build_tasks(Z_l, d + 1);
    build_tasks(Z_r, d + 1);
}

static void *worker_fn(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    memset(&wa->st, 0, sizeof(Stats));
    wa->ok = true;
    int log_step = (g_init_tasks >= 16384) ? 1024 : 256;
    while (1) {
        PoolItem item;
        pthread_mutex_lock(&g_pool_mtx);
        while (g_pool_top == 0 && g_active_workers > 0 && !atomic_load_explicit(&g_abort_flag, memory_order_acquire)) {
            atomic_fetch_add_explicit(&g_idle_workers, 1, memory_order_acq_rel);
            pthread_cond_wait(&g_pool_cv, &g_pool_mtx);
            atomic_fetch_sub_explicit(&g_idle_workers, 1, memory_order_acq_rel);
        }
        if (atomic_load_explicit(&g_abort_flag, memory_order_acquire) || (g_pool_top == 0 && g_active_workers == 0)) {
            pthread_cond_broadcast(&g_pool_cv);
            pthread_mutex_unlock(&g_pool_mtx);
            break;
        }
        item = g_pool[--g_pool_top];
        g_active_workers++;
        pthread_mutex_unlock(&g_pool_mtx);

        bool sub_ok = certify_box(item.Z, item.depth, item.has_th ? item.th : NULL, &wa->st);

        pthread_mutex_lock(&g_pool_mtx);
        g_active_workers--;
        if (item.depth == g_split_depth) {
            g_done_init++;
            if ((g_done_init % log_step) == 0 || g_done_init == g_init_tasks) {
                fprintf(stderr, "  [n=%d] Progress: %5d / %5d initial subtrees completed (pool=%d, active=%d)...\n",
                        G_N, g_done_init, g_init_tasks, g_pool_top, g_active_workers);
            }
        }
        if (!sub_ok) {
            wa->ok = false;
            atomic_store_explicit(&g_abort_flag, true, memory_order_release);
            pthread_cond_broadcast(&g_pool_cv);
            pthread_mutex_unlock(&g_pool_mtx);
            break;
        }
        if (g_pool_top == 0 && g_active_workers == 0) {
            pthread_cond_broadcast(&g_pool_cv);
        }
        pthread_mutex_unlock(&g_pool_mtx);
    }
    return NULL;
}

/* Startup rigorous certification of uniform analytic mass floor for n=4 (0.175) and n=5 (0.017) over q in [0,1] */
static bool certify_uniform_floor(int n, double x_floor) {
    if (n == 6) return true;
    const int NQ = 1000;
    IV phi_pi4 = iv_div(PI_IV, iv_pt(4.0));
    IV phi_pi8 = iv_div(PI_IV, iv_pt(8.0));
    IV s2_pi8 = iv_sq(iv_sin(phi_pi8));

    for (int k = 0; k < NQ; k++) {
        double ql = (double)k / (double)NQ;
        double qh = (double)(k + 1) / (double)NQ;
        IV Qsub = iv_make(ql, qh);
        IV two_U_4 = iv_mul(iv_pt(0.5), iv_Wq(phi_pi4, Qsub));
        double lhs_lo = iv_L_jensen_pt(x_floor, ql).lo;
        IV one_p_3q = iv_add(iv_pt(1.0), iv_mul(iv_pt(3.0), iv_pt(qh)));
        IV ix = iv_pt(x_floor);
        IV one_m_x = iv_sub(iv_pt(1.0), ix);
        IV sum_m2_lo = iv_add(iv_sq(ix), iv_div(iv_sq(one_m_x), iv_pt((double)(n - 1))));
        IV one_m_sum_m2_hi = iv_sub(iv_pt(1.0), sum_m2_lo);
        IV rhs;
        if (n == 4) {
            rhs = iv_add(iv_mul(one_p_3q, iv_pt(two_U_4.hi)), one_m_sum_m2_hi);
        } else {
            IV cross_4 = iv_add(iv_Wq(phi_pi8, Qsub), iv_mul(iv_pt(0.5), s2_pi8));
            IV A4 = iv_add(two_U_4, iv_pt(0.25));
            IV two_c_m_A = iv_sub(iv_mul(iv_pt(2.0), cross_4), A4);
            if (!(two_c_m_A.lo > 0.0)) return false; /* explicit concavity g''(x) < 0 */
            IV g_p = iv_sub(iv_mul(iv_pt(2.0), iv_sub(cross_4, A4)),
                            iv_mul(iv_mul(iv_pt(2.0), ix), two_c_m_A));
            if (!(g_p.lo > 0.0)) return false;
            IV two_U_ub = iv_sub(iv_add(iv_mul(iv_sq(one_m_x), A4),
                                        iv_mul(iv_pt(2.0), iv_mul(ix, iv_mul(one_m_x, cross_4)))),
                                 iv_pt(0.25));
            rhs = iv_add(iv_mul(one_p_3q, iv_pt(two_U_ub.hi)), one_m_sum_m2_hi);
        }
        if (!(rhs.hi < lhs_lo)) return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <n: 4|5|6> [nthreads]\n", argv[0]);
        return 1;
    }
    G_N = atoi(argv[1]);
    if (G_N < 4 || G_N > 6) {
        fprintf(stderr, "FATAL: n must be 4, 5, or 6 (got %d)\n", G_N);
        return 1;
    }
    G_NM1 = G_N - 1;
    G_NS = G_N / 2;
    G_DIM = G_N;
    g_split_depth = (G_N == 6) ? 14 : 12;

    int nthreads = 0;
    if (argc >= 3) nthreads = atoi(argv[2]);
    if (nthreads <= 0) {
        long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
        nthreads = (ncpu > 0) ? (int)ncpu : 8;
    }
    if (nthreads > 256) nthreads = 256;

    iv_core_init_and_selftest();

    IV N_iv = iv_pt((double)G_N);
    INV_N_IV = iv_div(iv_pt(1.0), N_iv);
    SPHERE_RHS_IV = iv_sub(iv_pt(0.5), INV_N_IV);
    IV pi_n = iv_div(PI_IV, N_iv);
    TAN_PI_N_IV = iv_div(iv_sin(pi_n), iv_cos(pi_n));

    for (int i = 0; i < G_N; i++) TH_REG_FL[i] = 2.0 * M_PI * (i + 1) / (double)G_N;

    IV sqrt_2_n = iv_sqrt(iv_div(iv_pt(2.0), N_iv));
    IV inv_sqrt_n = iv_div(iv_pt(1.0), iv_sqrt(N_iv));
    int row = 0;
    for (int k = 1; k <= (G_N - 1) / 2; k++) {
        for (int j = 0; j < G_N; j++) {
            int m_idx = (k * (j + 1)) % G_N;
            IV ang = iv_div(iv_mul(TWO_PI_IV, iv_pt((double)m_idx)), N_iv);
            U_iv[row][j] = iv_mul(sqrt_2_n, iv_cos(ang));
            U_iv[row + 1][j] = iv_mul(sqrt_2_n, iv_sin(ang));
            U_fl[row][j] = sqrt(2.0 / G_N) * cos(2.0 * M_PI * m_idx / G_N);
            U_fl[row + 1][j] = sqrt(2.0 / G_N) * sin(2.0 * M_PI * m_idx / G_N);
        }
        row += 2;
    }
    if ((G_N % 2) == 0) {
        for (int j = 0; j < G_N; j++) {
            double sgn = ((j + 1) % 2 == 0) ? 1.0 : -1.0;
            U_iv[row][j] = iv_mul(iv_pt(sgn), inv_sqrt_n);
            U_fl[row][j] = sgn / sqrt((double)G_N);
        }
        row += 1;
    }

    for (int k = 1; k <= G_NS; k++) {
        for (int s = 1; s <= G_NS; s++) {
            int idx = (s * k) % G_N;
            if (idx > G_NS) idx = G_N - idx;
            IV ang = iv_div(iv_mul(iv_pt((double)idx), PI_IV), N_iv);
            double mult = (2 * s == G_N) ? 2.0 : 4.0;
            C_KS_IV[k - 1][s - 1] = iv_mul(iv_pt(mult), iv_sq(iv_sin(ang)));
        }
    }

    X_FLOOR_N = (G_N == 4) ? 0.175 : (G_N == 5) ? 0.017 : 0.0;
    if (!certify_uniform_floor(G_N, X_FLOOR_N)) {
        fprintf(stderr, "FATAL: uniform analytic mass floor certification failed for n=%d\n", G_N);
        return 1;
    }

    double R_HI = iv_sqrt(SPHERE_RHS_IV).hi;
    double Y1_HI = rd_up(TAN_PI_N_IV.hi * R_HI);

    printf("======================================================================\n");
    printf("HYPERBOLIC H^2 VERIFIER (n = %d, q in [0, 1], %dD search space)\n", G_N, G_DIM);
    printf("Bit-exact outward rounding & polynomial trig self-tests: PASSED\n");
    if (G_N < 6)
        printf("Uniform analytic mass floor certified over all q in [0,1]: m_i > %.4f\n", X_FLOOR_N);
    else
        printf("Boundary m_i -> 0^+ certified dynamically via per-box Energy-Jensen (Cert E)\n");
    printf("Root box: x1 in [0, %.17g] (%a), y1 in [0, %.17g] (%a), z_rest in [+-%.17g], q in [0, 1]\n",
           R_HI, R_HI, Y1_HI, Y1_HI, R_HI);
    printf("Launching %d worker threads across %d subtrees...\n", nthreads, 1 << g_split_depth);

    IV root[MAX_D];
    root[0] = iv_make(0.0, R_HI);
    root[1] = iv_make(0.0, Y1_HI);
    for (int a = 2; a < G_NM1; a++) root[a] = iv_make(-R_HI, R_HI);
    root[G_NM1] = iv_make(0.0, 1.0);

    atomic_init(&g_idle_workers, 0);
    atomic_init(&g_abort_flag, false);

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    g_pool = (PoolItem *)malloc((size_t)POOL_CAP * sizeof(PoolItem));
    if (!g_pool) { fprintf(stderr, "FATAL: OOM allocating work pool\n"); return 1; }
    build_tasks(root, 0);

    pthread_t *tids = (pthread_t *)calloc((size_t)nthreads, sizeof(pthread_t));
    WorkerArg *wargs = (WorkerArg *)calloc((size_t)nthreads, sizeof(WorkerArg));
    if (!tids || !wargs) {
        fprintf(stderr, "FATAL: OOM allocating thread descriptors\n");
        free(tids); free(wargs); free(g_pool);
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
        tot.pruned_sphere += wargs[t].st.pruned_sphere;
        tot.pruned_mass += wargs[t].st.pruned_mass;
        tot.certE_energy += wargs[t].st.certE_energy;
        tot.certG_gapsum += wargs[t].st.certG_gapsum;
        tot.certP_phi += wargs[t].st.certP_phi;
        tot.certO_origin += wargs[t].st.certO_origin;
        if (wargs[t].st.max_depth > tot.max_depth) tot.max_depth = wargs[t].st.max_depth;
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    /* Mandatory post-run completeness & binary-forest invariant audit */
    uint64_t tot_leaves = tot.pruned_sector + tot.pruned_sphere + tot.pruned_mass
                        + tot.certE_energy + tot.certG_gapsum + tot.certO_origin + tot.certP_phi;
    bool forest_ok = (g_init_tasks == (1 << g_split_depth))
                  && (g_done_init == g_init_tasks)
                  && (g_pool_top == 0)
                  && (g_active_workers == 0)
                  && !atomic_load_explicit(&g_abort_flag, memory_order_acquire)
                  && (tot_leaves >= (uint64_t)g_init_tasks)
                  && (tot.visited == 2ULL * tot_leaves - (uint64_t)g_init_tasks);
    if (!forest_ok) {
        fprintf(stderr, "FATAL: post-run integrity audit failed (done=%d/%d, pool=%d, active=%d, V=%llu, 2L-N=%llu)\n",
                g_done_init, g_init_tasks, g_pool_top, g_active_workers,
                (unsigned long long)tot.visited,
                (unsigned long long)(2ULL * tot_leaves - (uint64_t)g_init_tasks));
        all_ok = false;
    }

    printf("\n======================================================================\n");
    printf("H^2 GLOBAL VERIFICATION (n=%d, q in [0,1]): %s (elapsed: %.3f s across %d threads)\n",
           G_N, all_ok ? "100% CERTIFIED!" : "FAILED", elapsed, nthreads);
    printf("  Subtrees certified      : %d / %d\n", g_done_init, g_init_tasks);
    printf("  Total nodes visited     : %llu\n", (unsigned long long)tot.visited);
    printf("  Pruned (D_n sector)     : %llu\n", (unsigned long long)tot.pruned_sector);
    printf("  Pruned (sphere bound)   : %llu\n", (unsigned long long)tot.pruned_sphere);
    printf("  Pruned (mass floor/cap) : %llu\n", (unsigned long long)tot.pruned_mass);
    printf("  Cert E (Energy-Jensen)  : %llu\n", (unsigned long long)tot.certE_energy);
    printf("  Cert G (Bipartite Gap)  : %llu\n", (unsigned long long)tot.certG_gapsum);
    printf("  Cert O (Origin Schur)   : %llu\n", (unsigned long long)tot.certO_origin);
    printf("  Cert P (Outer Phi_q<0)  : %llu\n", (unsigned long long)tot.certP_phi);
    printf("  Max tree depth          : %d\n", tot.max_depth);
    printf("  Integrity audit         : %s (pool=%d, active=%d, V=2L-N_sub: %llu=%llu)\n",
           forest_ok ? "PASSED" : "FAILED", g_pool_top, g_active_workers,
           (unsigned long long)tot.visited,
           (unsigned long long)(2ULL * tot_leaves - (uint64_t)g_init_tasks));
    printf("======================================================================\n");

    free(tids);
    free(wargs);
    free(g_pool);
    return all_ok ? 0 : 1;
}
