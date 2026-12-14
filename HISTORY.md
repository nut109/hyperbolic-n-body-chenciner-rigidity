# Revision History

This changelog tracks public releases, mathematical refinements, and verifier audits for the manuscript and computer-assisted proof package. Prior versions will remain archived via Git tags (and Zenodo versioned snapshots once a release DOI is minted).

## Unreleased / Initial Public Repository (2026-12-14)

- **Manuscript (`paper/main.tex`, `paper/main.pdf`, 22 pages, 0 warnings / 0 overfulls)**:
  - Full-radius rigidity on the hyperbolic plane $\mathbb{H}^2$ for $n = 3$ (purely analytic via universal angular gap bound $\Delta_i \le \frac{2\pi}{3}$) and $n = 4, 5, 6$ (cross-verified over $q = \sinh^2 R / (1 + \sinh^2 R) \in [0, 1]$).
  - Complete five-regime closed-form algebraic bifurcation classification of non-regular isosceles equilibria on $\mathbb{S}^2$ at $n = 3$ (Proposition 2.7), including critical radii $\rho = \frac{4}{5}$ and $\rho = \sqrt{\frac{2}{3}}$.
  - Independent short proof of Chenciner's problem (ACS Problem 12) at Euclidean Newtonian $n = 7$ via $f_{16}/F_{1/12}$ decoupling, the 3-line analytic Jensen mass floor $m_i > 0.046$, and $7$-cycle effective resistance.
  - Conjecture 6.1 (with uniform variational sharpness proof of the constant $\frac{n}{n-1}$ across all $q \in [0,1]$) and Proposition 6.2 (Boost.Interval certified indefiniteness of $\operatorname{Sym}(D_m M_{\mathrm{red}})|_{\mathbf{1}^\perp}$ at $n = 4, q = 0$).
  - Added 2020 Mathematics Subject Classification (`70F10; Secondary 65G20, 65G40`), keywords, and embedded PDF metadata.
- **Verification suite (`code/`, `logs/`)**:
  - Two independent implementations (`ISO C11` zero-dependency outward-rounded verifiers and `C++17 Boost.Interval + 256-bit GNU MPFR` verifiers) executed across three FMA-free compilation/arithmetic environments (`GCC 9.4.0`, `Clang 8.0.1`, `G++ 9.4.0 + Boost + MPFR`), all `0` FMA instructions.
  - Race-free concurrency (`<stdatomic.h>` acquire/release atomics in C11; `std::atomic` + `std::vector<uint8_t>` flags in C++17), full-precision `%.17g`/`%a` root-box endpoint logging, and mandatory post-run completeness and binary-forest invariant checks (`V = 2L - N_sub`).
  - All 12 verbatim execution logs certified with `exit code 0` and `Integrity audit : PASSED`.
