#!/usr/bin/env python3
"""
check_conjecture61.py

Reproducible numerical stress-test for Conjecture 6.1 (Sharp all-n hyperbolic
radial covariance inequality) in:
  F. Ren and S. Zheng, "Variational and Computer-Assisted Rigidity of Co-Circular
  Elliptic Relative Equilibria on H^2 (n <= 6) and in the Euclidean Newtonian
  7-Body Problem" (2026).

Procedure:
  1. Sample 1,000 random mass vectors per n across 10 values
     n in {3, 4, 5, 6, 7, 8, 9, 10, 12, 15} (10,000 trials total) using
     symmetric Dirichlet distributions Dir(alpha, ..., alpha) with
     alpha in {0.05, 0.2, 0.5, 1.0, 2.5} (200 samples each), paired with
     q in {0, 0.25, 0.5, 0.75, 1} and uniform random q in [0, 1].
     Solve the unique tangential equilibrium theta_{m,q} via Newton's method
     in IEEE-754 binary64 arithmetic to gradient residual < 1e-9.
  2. Re-solve and re-evaluate every near-critical sample whose binary64 excess
     over n/(n-1) is < 1e-3 (and at least the 5 closest samples per n) in
     60-digit arbitrary-precision decimal arithmetic (Python stdlib `decimal`,
     Newton residual < 1e-50) to rule out floating-point cancellation near
     simplex vertices.

Dependencies: Python 3 + NumPy (no external arbitrary-precision packages needed).
Exit code 0 iff all 10,000 trials converge and all binary64 & 60-digit checks
strictly satisfy Conjecture 6.1 with zero violations.
"""

import sys
import numpy as np
from decimal import Decimal, getcontext


def solve_theta_f64(m, q, tol=1e-13, max_iter=80):
    """Solve T_i(m, theta, q) = 0 in C_n (theta_{n-1} = 2*pi) in IEEE-754 binary64."""
    n = len(m)
    theta = np.linspace(2.0 * np.pi / n, 2.0 * np.pi, n)
    idx_i, idx_j = np.triu_indices(n, k=1)
    mm = m[idx_i] * m[idx_j]
    for _ in range(max_iter):
        phi = 0.5 * (theta[idx_j] - theta[idx_i])
        s = np.sin(phi)
        c = np.cos(phi)
        s2 = s * s
        A = 1.0 - q + q * s2
        A15 = A * np.sqrt(A)
        t = c / (s2 * A15)
        f2 = (2.0 - s2) / (2.0 * s2 * s * A15) + (3.0 * q * (1.0 - s2)) / (2.0 * s * A15 * A)
        gt = mm * t
        g = np.zeros(n)
        np.add.at(g, idx_i, gt)
        np.add.at(g, idx_j, -gt)
        if np.max(np.abs(g[:-1])) < tol:
            break
        w = mm * f2
        H = np.zeros((n, n))
        H[idx_i, idx_j] = -w
        H[idx_j, idx_i] = -w
        np.fill_diagonal(H, -H.sum(axis=1))
        step = np.linalg.solve(H[:-1, :-1], -g[:-1])
        alpha = 1.0
        while alpha > 1e-12:
            th_new = theta.copy()
            th_new[:-1] += alpha * step
            if th_new[0] > 1e-12 and np.all(np.diff(th_new) > 1e-12):
                theta = th_new
                break
            alpha *= 0.5
        else:
            return None, None
    phi = 0.5 * (theta[idx_j] - theta[idx_i])
    s = np.sin(phi)
    c = np.cos(phi)
    s2 = s * s
    A = 1.0 - q + q * s2
    A15 = A * np.sqrt(A)
    gt = mm * (c / (s2 * A15))
    g = np.zeros(n)
    np.add.at(g, idx_i, gt)
    np.add.at(g, idx_j, -gt)
    if np.max(np.abs(g)) > 1e-9:
        return None, None
    k = 1.0 / (s * A15)
    M = np.zeros(n)
    np.add.at(M, idx_i, m[idx_j] * k)
    np.add.at(M, idx_j, m[idx_i] * k)
    return M, theta


# 60-digit arbitrary-precision Decimal routines
getcontext().prec = 60


def _dec_pi():
    def atan_inv(inv_x):
        x2 = Decimal(inv_x * inv_x)
        term = Decimal(1) / Decimal(inv_x)
        s = term
        k = 1
        while True:
            term = -term / x2
            add = term / Decimal(2 * k + 1)
            if abs(add) < Decimal("1e-62"):
                break
            s += add
            k += 1
        return s

    return Decimal(16) * atan_inv(5) - Decimal(4) * atan_inv(239)


PI_D = _dec_pi()
TWO_PI_D = Decimal(2) * PI_D
HALF_PI_D = PI_D / Decimal(2)


def _dec_sin_cos(x):
    """Compute (sin(x), cos(x)) for x in (0, pi) to 60 decimal digits."""
    neg_cos = False
    if x > HALF_PI_D:
        u = PI_D - x
        neg_cos = True
    else:
        u = x
    u2 = u * u
    s_term = u
    s_sum = s_term
    k = 1
    while True:
        s_term = -s_term * u2 / Decimal((2 * k) * (2 * k + 1))
        s_sum += s_term
        if abs(s_term) < Decimal("1e-62"):
            break
        k += 1
    c_term = Decimal(1)
    c_sum = c_term
    k = 1
    while True:
        c_term = -c_term * u2 / Decimal((2 * k - 1) * (2 * k))
        c_sum += c_term
        if abs(c_term) < Decimal("1e-62"):
            break
        k += 1
    return s_sum, (-c_sum if neg_cos else c_sum)


def _solve_linear_dec(A, b):
    m = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, m):
            f = M[r][col] / pv
            for c in range(col, m + 1):
                M[r][c] -= f * M[col][c]
    x = [Decimal(0)] * m
    for r in range(m - 1, -1, -1):
        s = M[r][m]
        for c in range(r + 1, m):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def verify_dec60(m_f64, q_f64, th_init_f64):
    """Re-solve theta_{m,q} and evaluate the Conjecture 6.1 excess at 60 digits."""
    n = len(m_f64)
    m_raw = [Decimal.from_float(float(v)) for v in m_f64]
    s_m = sum(m_raw)
    m = [v / s_m for v in m_raw]
    q = Decimal.from_float(float(q_f64))
    one = Decimal(1)
    two = Decimal(2)
    half = Decimal("0.5")
    three = Decimal(3)

    theta = [Decimal.from_float(float(v)) for v in th_init_f64]
    theta[-1] = TWO_PI_D

    for _ in range(25):
        g = [Decimal(0)] * n
        H = [[Decimal(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                phi = half * (theta[j] - theta[i])
                s, c = _dec_sin_cos(phi)
                s2 = s * s
                A = one - q + q * s2
                sqrtA = A.sqrt()
                A15 = A * sqrtA
                t = c / (s2 * A15)
                f2 = (two - s2) / (two * s2 * s * A15) + (three * q * (one - s2)) / (two * s * A15 * A)
                mm = m[i] * m[j]
                gt = mm * t
                g[i] += gt
                g[j] -= gt
                w = mm * f2
                H[i][i] += w
                H[j][j] += w
                H[i][j] -= w
                H[j][i] -= w
        res = max(abs(x) for x in g[:-1])
        if res < Decimal("1e-50"):
            break
        H_sub = [row[:-1] for row in H[:-1]]
        step = _solve_linear_dec(H_sub, [-x for x in g[:-1]])
        alpha = one
        while alpha > Decimal("1e-12"):
            th_new = [theta[i] + alpha * step[i] for i in range(n - 1)] + [TWO_PI_D]
            if th_new[0] > Decimal("1e-15") and all(
                th_new[i + 1] - th_new[i] > Decimal("1e-15") for i in range(n - 1)
            ):
                theta = th_new
                break
            alpha *= half

    g = [Decimal(0)] * n
    M = [Decimal(0)] * n
    for i in range(n):
        for j in range(i + 1, n):
            phi = half * (theta[j] - theta[i])
            s, c = _dec_sin_cos(phi)
            s2 = s * s
            A = one - q + q * s2
            A15 = A * A.sqrt()
            gt = m[i] * m[j] * c / (s2 * A15)
            g[i] += gt
            g[j] -= gt
            k = one / (s * A15)
            M[i] += m[j] * k
            M[j] += m[i] * k
    res = max(abs(x) for x in g)
    inv_n = one / Decimal(n)
    dm = [m[i] - inv_n for i in range(n)]
    phi_q = sum(dm[i] * M[i] for i in range(n))
    mbar = sum(M) * inv_n
    norm2 = sum(x * x for x in dm)
    ratio = (-phi_q) / (mbar * norm2)
    target = Decimal(n) / Decimal(n - 1)
    return float(res), ratio, ratio - target


def main():
    rng = np.random.default_rng(42)
    ns = [3, 4, 5, 6, 7, 8, 9, 10, 12, 15]
    alphas = [0.05, 0.2, 0.5, 1.0, 2.5]
    per_alpha = 200  # 1,000 samples per n -> 10,000 total
    qs_fixed = [0.0, 0.25, 0.5, 0.75, 1.0]

    total_trials = 0
    f64_violations = 0
    per_n_selected = {}

    for n in ns:
        target = n / (n - 1.0)
        samples = []
        for a in alphas:
            for k in range(per_alpha):
                m = rng.dirichlet(np.full(n, a))
                m = np.maximum(m, 1e-5)
                m /= m.sum()
                if np.linalg.norm(m - 1.0 / n) < 1e-10:
                    continue
                q = qs_fixed[k % 5] if k < 50 else float(rng.uniform(0.0, 1.0))
                total_trials += 1
                M, th = solve_theta_f64(m, q)
                if M is None:
                    print(f"FATAL: binary64 Newton failed to converge (n={n}, q={q})", file=sys.stderr)
                    sys.exit(1)
                dm = m - 1.0 / n
                ratio = float(-np.dot(dm, M) / (np.mean(M) * np.dot(dm, dm)))
                ex = ratio - target
                if ex <= 0.0:
                    f64_violations += 1
                samples.append((ex, m, q, th))
        samples.sort(key=lambda x: x[0])
        selected = [x for x in samples if x[0] < 1e-3]
        if len(selected) < 5:
            selected = samples[:5]
        per_n_selected[n] = selected

    total_rechecked = 0
    max_res = 0.0
    max_diff = 0.0
    dec_violations = 0

    print("Conjecture 6.1 full-simplex numerical check (10,000 binary64 + 60-digit near-critical audit):")
    for n in ns:
        sel = per_n_selected[n]
        min_ex_dec = None
        max_diff_n = 0.0
        for ex_f64, m, q, th in sel:
            res, _, ex_d = verify_dec60(m, q, th)
            total_rechecked += 1
            max_res = max(max_res, res)
            diff = abs(float(ex_d) - ex_f64)
            max_diff_n = max(max_diff_n, diff)
            max_diff = max(max_diff, diff)
            if min_ex_dec is None or ex_d < min_ex_dec:
                min_ex_dec = ex_d
            if ex_d <= 0:
                dec_violations += 1
                print(f"VIOLATION (60-digit): n={n}, q={q}, excess={ex_d}", file=sys.stderr)
        print(
            f"  n={n:2d}: 1000 trials, dec60_rechecked={len(sel):3d}, "
            f"min_excess_dec60={float(min_ex_dec):+.6e}, max|f64-dec60|={max_diff_n:.2e}"
        )

    print(
        f"Summary: total={total_trials}, f64_violations={f64_violations}, "
        f"dec60_rechecked={total_rechecked}, max_dec60_residual={max_res:.2e}, "
        f"max|f64-dec60|={max_diff:.2e}, dec60_violations={dec_violations}"
    )
    if f64_violations > 0 or dec_violations > 0 or max_res >= 1e-50:
        sys.exit(1)


if __name__ == "__main__":
    main()
