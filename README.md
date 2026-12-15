# Variational and Computer-Assisted Rigidity of Co-Circular Elliptic Relative Equilibria on $\mathbb{H}^2$ ($n \le 6$) and in the Euclidean Newtonian $7$-Body Problem

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25177812.svg)](https://doi.org/10.5281/zenodo.25177812)
[![Software Archive DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25176750.svg)](https://doi.org/10.5281/zenodo.25176750)

**Authors:** Fashen Ren (`fren483@connect.hkust-gz.edu.cn`, ORCID: [0009-0006-4822-8620](https://orcid.org/0009-0006-4822-8620)), Shibo Zheng (`2023151610075@stu.scu.edu.cn`, ORCID: [0009-0006-4347-0098](https://orcid.org/0009-0006-4347-0098))  
**Preprint (Zenodo DOI):** [10.5281/zenodo.25177812](https://doi.org/10.5281/zenodo.25177812)  
**Code & Logs Archive (Zenodo Concept DOI):** [10.5281/zenodo.25176750](https://doi.org/10.5281/zenodo.25176750)  
**Manuscript:** [paper/main.pdf](paper/main.pdf) (25 pages, LaTeX source in [paper/main.tex](paper/main.tex))  
**2020 Mathematics Subject Classification:** `70F10` (Primary); `65G20`, `65G40` (Secondary)  
**Keywords:** co-circular central configurations, Chenciner's problem, curved $n$-body problem, hyperbolic plane, relative equilibria, interval arithmetic, computer-assisted proof  
**License:** Code & logs under [MIT](LICENSE); manuscript under CC BY 4.0

---

## Theorem-to-Artifact Verification Map

Every result in [paper/main.pdf](paper/main.pdf) is either proved purely analytically or cross-verified by **two FMA-free interval-arithmetic implementations with independent arithmetic layers** (zero-dependency ISO C11 and C++17 Boost.Interval + 256-bit GNU MPFR; the C++17 verifiers port the certificate logic of the C11 verifiers, so agreement rules out rounding/trig-layer errors, not a shared logical error) executed across **three compilation/arithmetic environments** (`GCC 9.4.0`, `Clang 8.0.1`, `G++ 9.4.0 + Boost.Interval + MPFR-256`):

| Result | Scope | Proof Type | Verification Code & Logs | Status |
|---|---|---|---|---|
| **Theorem 1.1(i)** (Lemmas 2.1–2.3, Thm. 2.4, Prop. 2.6) | All $n \ge 3$, all $q \in [0, 1]$: concentric orbit-circle automatic zero CoM, $m_i < \frac{1}{2}$, sharp $\Delta_i \le \frac{2\pi}{3}$, dipole/antipodal spectral negativity | Purely analytic | — | Proved |
| **Theorem 1.1(ii)** (Corollary 2.5) | $\mathbb{H}^2$, $n = 3$, all $R \in (0, \infty)$ ($q \in [0, 1]$) | Purely analytic | — | Proved |
| **Theorem 1.1(iii)** (Section 4) | $\mathbb{H}^2$, $n = 4, 5, 6$, all $R \in (0, \infty)$ ($q \in [0, 1]$) | Variational + CAP | `code/prove_hyp_n456.c`, `code/iv_core.h`, `code/verify_hyp_boost.cpp` → `logs/hyp_n{4,5,6}_{gcc,clang,boost_mpfr}.log` (9 runs) | Certified (9/9, 0 FMA) |
| **Theorem 1.1(iv)** (Proposition 2.7) | $\mathbb{S}^2$ ($q < 0$), $n = 3$, full 5-regime algebraic bifurcation classification for $\rho = \sin R \in (0, 1)$ | Purely analytic (closed form; elementary re-derivation of Diacu 2016, Thm. 3) + MPFR cross-check | Exact cubic factorization; $\rho = \frac{9}{10}$ cross-checked in `code/verify_hyp_boost.cpp` → `logs/hyp_n4_boost_mpfr.log` | Proved & cross-checked |
| **Theorem 1.2** (Section 5) | Euclidean Newtonian $n = 7$ ($q = 0$, Chenciner's problem / ACS Problem 12) | $f_{16}/F_{1/12}$ decoupling + Jensen floor ($m_i > 0.046$) + CAP | `code/prove_euc_n7.c`, `code/verify_euc_n7_boost.cpp` → `logs/euc_n7_{gcc,clang,boost_mpfr}.log` (3 runs) | Certified (3/3, 0 FMA) |
| **Conjecture 6.1** (Sharpness & sampling) | All $n \ge 3$, all $q \in [0, 1]$: uniform sharpness of $\frac{n}{n-1}$, $n=3$ symmetric slice, and $10{,}000$-sample + $60$-digit check | Purely analytic (sharpness) + `scripts/check_conjecture61.py`; conjecture open for general $n$ | `scripts/check_conjecture61.py` (`make check-conjecture61`) | Sharpness proved |
| **Proposition 6.2** | Indefiniteness of $\operatorname{Sym}(D_m M_{\mathrm{red}})|_{\mathbf{1}^\perp}$ at $n = 4, q = 0$ | Analytic negative direction + Boost.Interval Krawczyk/Cholesky | `code/verify_hyp_boost.cpp` → `logs/hyp_n4_boost_mpfr.log` | Certified |

---

## Directory Layout

```text
hyperbolic-n-body-chenciner-rigidity/
├── README.md                       # Overview, theorem-to-artifact map, reproducibility & BibTeX
├── HISTORY.md                      # Revision history and verification audit trail
├── CITATION.cff                    # Machine-readable citation metadata (GitHub / Zenodo)
├── .zenodo.json                    # Archival metadata (authors, MSC 2020, keywords)
├── LICENSE                         # MIT License (code & logs); manuscript under CC BY 4.0
├── Makefile                        # One-command build, FMA audit, checksums, and verification
├── SHA256SUMS                      # Verbatim SHA-256 manifest for all 5 source files, 1 script & 12 logs
├── .gitignore
├── paper/
│   ├── main.tex                    # Complete 25-page LaTeX manuscript (0 warnings, 0 overfulls)
│   └── main.pdf                    # Compiled PDF (embedded Title/Author/MSC/Keywords metadata)
├── code/
│   ├── iv_core.h                   # Bit-exact ±1 ulp outward rounding & Wilkinson trig header (for prove_hyp_n456.c)
│   ├── prove_hyp_n456.c            # Zero-dependency ISO C11 verifier for H^2 (n = 4, 5, 6; q in [0,1])
│   ├── verify_hyp_boost.cpp        # Independent C++17 Boost.Interval + MPFR-256 verifier for H^2 & Prop 6.2
│   ├── prove_euc_n7.c              # Single-file standalone ISO C11 verifier for Euclidean n = 7 (embedded iv_core.h routines)
│   └── verify_euc_n7_boost.cpp     # Independent C++17 Boost.Interval + MPFR-256 verifier for n = 7
├── scripts/
│   └── check_conjecture61.py       # 10,000-sample binary64 + 60-digit near-critical audit for Conjecture 6.1
└── logs/
    ├── hyp_n4_gcc.log              # Verbatim GCC 9.4.0 log (H^2, n = 4)
    ├── hyp_n4_clang.log            # Verbatim Clang 8.0.1 log (H^2, n = 4)
    ├── hyp_n4_boost_mpfr.log       # Verbatim Boost.Interval + MPFR-256 log (H^2, n = 4 + Prop 6.2)
    ├── hyp_n5_gcc.log              # Verbatim GCC 9.4.0 log (H^2, n = 5)
    ├── hyp_n5_clang.log            # Verbatim Clang 8.0.1 log (H^2, n = 5)
    ├── hyp_n5_boost_mpfr.log       # Verbatim Boost.Interval + MPFR-256 log (H^2, n = 5)
    ├── hyp_n6_gcc.log              # Verbatim GCC 9.4.0 log (H^2, n = 6)
    ├── hyp_n6_clang.log            # Verbatim Clang 8.0.1 log (H^2, n = 6)
    ├── hyp_n6_boost_mpfr.log       # Verbatim Boost.Interval + MPFR-256 log (H^2, n = 6)
    ├── euc_n7_gcc.log              # Verbatim GCC 9.4.0 log (Euclidean n = 7)
    ├── euc_n7_clang.log            # Verbatim Clang 8.0.1 log (Euclidean n = 7)
    └── euc_n7_boost_mpfr.log       # Verbatim Boost.Interval + MPFR-256 log (Euclidean n = 7)
```

---

## Quick Reproducibility (`Makefile`)

All six binaries compile under strict IEEE-754 binary64 arithmetic with FMA contraction explicitly disabled (`-fno-fast-math -ffp-contract=off`). Concurrency uses ISO C11 `<stdatomic.h>` acquire/release atomics and mutexes (C) or `std::atomic` and `std::vector<uint8_t>` flags (C++17), with mandatory post-run checks of thread return codes, task-pool drain, and the exact binary-forest identity $V = 2L - N_{\mathrm{sub}}$.

```bash
# 1. Verify SHA-256 integrity of all 5 source files, 1 sampling script, and 12 verbatim logs
make sha256

# 2. Build all 6 binaries and verify 0 FMA instructions across every binary
#    (override CLANG=clang if clang-8 is not installed under that versioned name;
#     on macOS the Makefile adds -D_DARWIN_C_SOURCE for prove_euc_n7.c automatically)
make build check-fma

# 3. Fast verification (<10 s on multi-core x86_64): H^2 n=4,5 + Prop 6.2 + MPFR S^2 cross-check
make verify-quick

# 4. Full 12-run cross-verification (use verify-all-logged to record host/compiler/commit/SHA256 provenance)
make verify-all
make verify-all-logged

# 5. Reproduce Section 6 Conjecture 6.1 check (10,000 binary64 + 478 60-digit near-critical audits)
make check-conjecture61
```

Manual compilation commands (dual-socket AMD EPYC 9354 Linux `x86_64`, Ubuntu 20.04, kernel `5.4.0-216-generic`):

```bash
cd code

# Hyperbolic H^2 (n = 4, 5, 6; all q in [0, 1])
gcc     -std=c11   -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra prove_hyp_n456.c -lm -o prove_hyp_n456_gcc
clang-8 -std=c11   -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra prove_hyp_n456.c -lm -o prove_hyp_n456_clang
g++     -std=c++17 -O2 -fno-fast-math -ffp-contract=off -frounding-math -pthread -Wall -Wextra \
        verify_hyp_boost.cpp -lmpfr -lgmp -lm -o verify_hyp_boost

# Euclidean Newtonian n = 7 (q = 0)
gcc     -std=c11   -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra prove_euc_n7.c -lm -o prove_euc_n7_gcc
clang-8 -std=c11   -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra prove_euc_n7.c -lm -o prove_euc_n7_clang
g++     -std=c++17 -O2 -fno-fast-math -ffp-contract=off -frounding-math -pthread -Wall -Wextra \
        verify_euc_n7_boost.cpp -lmpfr -lgmp -lm -o verify_euc_n7_boost
```

---

## Cross-Verified Results Summary (12 / 12 Runs Certified, Exit Code `0`, `0` FMA)

In all 12 runs, `Integrity audit : PASSED` is enforced at exit, the exact binary-forest identity $V = 2L - N_{\mathrm{sub}}$ holds to the integer, and GCC 9.4.0 and Clang 8.0.1 produce **bit-for-bit identical** counts across every counter.

### Part I: Hyperbolic Plane $\mathbb{H}^2$ ($n = 4, 5, 6$; all $q \in [0, 1]$, 122 threads)

| $n$ | Environment | Time (s) | Subtrees ($N_{\mathrm{sub}}$) | Nodes ($V$) | Sector | Sphere | Mass | Cert E | Cert G | Cert O | Cert P | $d_{\max}$ | $V = 2L - N_{\mathrm{sub}}$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| 4 | GCC 9.4.0 | 0.038 | 4,096 | 8,120 | 1,623 | 896 | 1,734 | 258 | 0 | 312 | 1,285 | 22 | Exact |
| 4 | Clang 8.0.1 | 0.031 | 4,096 | 8,120 | 1,623 | 896 | 1,734 | 258 | 0 | 312 | 1,285 | 22 | Exact |
| 4 | Boost+MPFR | 0.060 | 4,096 | 8,120 | 1,559 | 920 | 1,774 | 258 | 0 | 312 | 1,285 | 22 | Exact |
| 5 | GCC 9.4.0 | 1.599 | 4,096 | 453,626 | 18,217 | 1,024 | 1,586 | 25,400 | 0 | 11,252 | 171,382 | 34 | Exact |
| 5 | Clang 8.0.1 | 1.394 | 4,096 | 453,626 | 18,217 | 1,024 | 1,586 | 25,400 | 0 | 11,252 | 171,382 | 34 | Exact |
| 5 | Boost+MPFR | 3.339 | 4,096 | 470,278 | 17,916 | 1,024 | 1,585 | 26,239 | 0 | 11,781 | 178,642 | 35 | Exact |
| 6 | GCC 9.4.0 | 185.438 | 16,384 | 101,541,694 | 1,749,134 | 6,098 | 25,452 | 5,864,249 | 11,705,302 | 237,925 | 31,190,879 | 50 | Exact |
| 6 | Clang 8.0.1 | 162.604 | 16,384 | 101,541,694 | 1,749,134 | 6,098 | 25,452 | 5,864,249 | 11,705,302 | 237,925 | 31,190,879 | 50 | Exact |
| 6 | Boost+MPFR | 336.830 | 16,384 | 102,475,220 | 1,777,751 | 6,092 | 25,916 | 5,851,342 | 11,744,808 | 239,096 | 31,600,797 | 50 | Exact |

### Part II: Euclidean Newtonian $n = 7$ ($q = 0$, 122 threads, Jensen mass floor $m_i > 0.046$)

| Environment | Time (s) | Subtrees ($N_{\mathrm{sub}}$) | Nodes ($V$) | $D_7$ Sector | $\mathcal{E}_7$ Ellipsoid | Mass Bounds | Cert 1 ($f_{16} \le 3/8$) | Cert 2 ($F_{1/12}$ 7-cycle) | $d_{\max}$ | $V = 2L - N_{\mathrm{sub}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| GCC 9.4.0 | 65.460 | 1,024 | 92,911,458 | 2,241,237 | 17,107 | 2,153,758 | 4,654,716 | 37,389,423 | 36 | Exact |
| Clang 8.0.1 | 59.966 | 1,024 | 92,911,458 | 2,241,237 | 17,107 | 2,153,758 | 4,654,716 | 37,389,423 | 36 | Exact |
| Boost+MPFR | 142.815 | 1,024 | 94,600,608 | 2,296,344 | 17,232 | 2,191,254 | 4,680,006 | 38,115,980 | 36 | Exact |

---

## Citation

```bibtex
@misc{ren2026cocircular,
  author    = {Ren, Fashen and Zheng, Shibo},
  title     = {Variational and Computer-Assisted Rigidity of Co-Circular Elliptic Relative Equilibria on $\mathbb{H}^2$ ($n \le 6$) and in the Euclidean Newtonian $7$-Body Problem},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25177812},
  url       = {https://doi.org/10.5281/zenodo.25177812},
  note      = {Preprint. Companion verified code and logs archived at doi:10.5281/zenodo.25176750}
}
```

---

## SHA-256 Manifest

Run `make sha256` (or `sha256sum -c SHA256SUMS`) to verify all 18 artifact files:

### Source Files (`code/`) and Scripts (`scripts/`)

| File | SHA-256 |
|---|---|
| `code/iv_core.h` | `4eb66acb3c2f89d8baeb84cda140d7bba69a2ffe7f96d2707cead0e49734b10b` |
| `code/prove_hyp_n456.c` | `fc6a498437458caedbfbe86622b4526a55926af15d67399cd9b29c6060233d5c` |
| `code/verify_hyp_boost.cpp` | `b6ef88b46ce6e9845a886a6d68e9ee5d5519c4b8f507ef938dc08b84d4a9516e` |
| `code/prove_euc_n7.c` | `446a6acb44dd3bc48aa3a812d62fb607a822e75f035332f639d218f99f55c098` |
| `code/verify_euc_n7_boost.cpp` | `533b7ee21f421f710ea5ecc39d8af8400e75e17e6f42b66d87a1a7e422cd34e0` |
| `scripts/check_conjecture61.py` | `71dfa8a4fcea2fe5cfd879487b65b505a74b28c19ba204b81e0bcc62e1a839bd` |

### Verbatim Verification Logs (`logs/`)

| File | SHA-256 |
|---|---|
| `logs/hyp_n4_gcc.log` | `e4586be87853e2df97159336aea06108a9938c32111badb71c7dd07400ec6d7e` |
| `logs/hyp_n4_clang.log` | `3737c69e863af36abd8efd11482c6172fec5d731ac6ebf3bc5e9a794b74f1856` |
| `logs/hyp_n4_boost_mpfr.log` | `68a2df04404b631b0594b92f89326bbab11264861f4db80edb9487384a39ea14` |
| `logs/hyp_n5_gcc.log` | `b26ee590ef1e1985fb974e687310f9319b5ad5aa36a7cb930c689b7837e14fb2` |
| `logs/hyp_n5_clang.log` | `e22d2534d5a94bab9ea9d93b67044c08fe78865269bbe956b6631c27a1625ca0` |
| `logs/hyp_n5_boost_mpfr.log` | `89f3eb05a49d051c7975dfc485d6a25ef2ade5c658020f3021c6a5c5b166d2d1` |
| `logs/hyp_n6_gcc.log` | `0a8c1fa8ca76c318465d866b329e9e9a40e1505ae02231575476f4f9378e6554` |
| `logs/hyp_n6_clang.log` | `7ae027e8fb2d8c961e886acd794ccbaca1c35d8e0e83fcf1f287e142173b321b` |
| `logs/hyp_n6_boost_mpfr.log` | `b5ccbb75a1c45a52348f02318fcd3384d978e11903c0b37b1c910e9a31ea5e0c` |
| `logs/euc_n7_gcc.log` | `aaafba9203d2ab3f465bea9e9de72ed5b9f28d9bf89b8f03044c3a5f4a3824cc` |
| `logs/euc_n7_clang.log` | `5e1931c9653ed5e270d9fab905c00c42e09b1b2e681f627d0c1b1531d8320ca8` |
| `logs/euc_n7_boost_mpfr.log` | `bda21ce45f04b60b5240a8b20bf0b7d3cc5f7b20ab7b44b72294088f6cfd2194` |
