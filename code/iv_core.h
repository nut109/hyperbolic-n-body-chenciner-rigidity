/*
 * iv_core.h
 *
 * Shared zero-dependency C99 outward-rounded IEEE-754 binary64 interval arithmetic
 * and Wilkinson-certified polynomial trigonometric enclosures.
 *
 * Must be compiled under strict IEEE-754 mode with FMA contraction disabled:
 *   -std=c99 -O2 -fno-fast-math -ffp-contract=off
 */
#ifndef COCIRCULAR_IV_CORE_H
#define COCIRCULAR_IV_CORE_H

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <math.h>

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
 * Aborts immediately on any non-finite (Inf/NaN) value.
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

static inline double iv_abs_hi(IV a) {
    double m = -a.lo;
    return (a.hi > m) ? a.hi : m;
}

/* Rigorous enclosure of pi and multiples */
static const double PI_LO = 3.141592653589793116; /* < pi */
static const double PI_HI = 3.141592653589793560; /* > pi */
static IV PI_IV, TWO_PI_IV, HALF_PI_IV, THREE_HALF_PI_IV;

/*
 * Wilkinson-certified 10-term alternating Taylor polynomials for sin/cos on
 * x in [-1.58, 6.50] (reduced |u| <= 1.58; zero reliance on libm sin/cos):
 *   Total worst-case error < 5.7e-15 << TRIG_PAD = 5.0e-14.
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
    if (I.lo <= PI_IV.hi && PI_IV.lo <= I.hi) lo = -1.0;
    if ((I.lo <= 0.0 && 0.0 <= I.hi) || (I.lo <= TWO_PI_IV.hi && TWO_PI_IV.lo <= I.hi)) hi = 1.0;
    if (lo < -1.0) lo = -1.0;
    if (hi > 1.0) hi = 1.0;
    return iv_make(lo, hi);
}

static inline void iv_core_init_and_selftest(void) {
    const double test_vals[] = {0.0, -0.0, 1.0, -1.0, 0.375, -0.375, 1e-300, -1e-300, 1e-320, -1e-320, 1e100, -1e100, 3.141592653589793};
    for (size_t i = 0; i < sizeof(test_vals)/sizeof(test_vals[0]); i++) {
        double v = test_vals[i];
        if (rd_dn(v) != nextafter(v, -INFINITY) || rd_up(v) != nextafter(v, INFINITY)) {
            fprintf(stderr, "FATAL: bit-exact outward rounding self-test failed\n");
            exit(1);
        }
    }
    PI_IV = iv_make(PI_LO, PI_HI);
    TWO_PI_IV = iv_mul(iv_pt(2.0), PI_IV);
    HALF_PI_IV = iv_div(PI_IV, iv_pt(2.0));
    THREE_HALF_PI_IV = iv_mul(iv_pt(3.0), HALF_PI_IV);

    for (int i = -158; i <= 649; i++) {
        double x = i * 0.01;
        double y = (x + 0.01 <= 6.50) ? x + 0.01 : 6.50;
        IV si = iv_sin(iv_make(x, y));
        IV ci = iv_cos(iv_make(x, y));
        for (int s = 0; s <= 4; s++) {
            double t = x + (y - x) * (0.25 * s);
            if (!(si.lo <= sin(t) && sin(t) <= si.hi && ci.lo <= cos(t) && cos(t) <= ci.hi)) {
                fprintf(stderr, "FATAL: polynomial trig self-test failed at t=%.6f\n", t);
                exit(1);
            }
        }
    }
}

#endif /* COCIRCULAR_IV_CORE_H */
