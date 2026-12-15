# Revision History

This changelog tracks public releases, mathematical refinements, and verifier audits for the manuscript and computer-assisted proof package. Prior versions will remain archived via Git tags (and Zenodo versioned snapshots once a release DOI is minted).

## v1.0.2 — Prior-Work Citations, Verification Scope & Makefile Fixes (2026-12-15)

- Merged [PR #1](https://github.com/nut109/hyperbolic-n-body-chenciner-rigidity/pull/1) (from line-by-line review of the manuscript and C11 verifiers) and updated manuscript date to December 15, 2026.

- **Prior work and citations (`paper/main.tex`)**: corrected the pointer to Diacu's curved 3-body paper (Theorem 3 is the $\mathbb{S}^2$ isosceles family; Theorem 4 is the $\mathbb{H}^2$ isosceles nonexistence result) and cited its journal version; stated that the $n = 3$ result on $\mathbb{H}^2$ is already claimed in the literature (Diacu 2012, Diacu 2016, Diacu–Zhu 2020) and that Proposition 2.7 re-derives Diacu's Theorem 3, noting the one endpoint ($\rho = \sqrt{2/3}$) where the counts differ; added Tibboel (2016), Cors–Hall–Roberts (2014), Hampton (2016), Corbera–Valls (2019), and Tang–Zhu (Physica D 2024); fixed Hampton's 2005 title; updated the Wu reference to version 2 and stated what Wu's theorem would subsume.
- **Verification claims**: replaced "two independent implementations" by "two implementations with independent arithmetic layers" (the C++17 verifiers port the C11 certificate logic); corrected Appendix A on the Boost `sqrt` lower-endpoint rounding switch, on the startup self-tests actually run by each Boost verifier, on the embedded `iv_core.h` copy, and on the logs containing stderr progress lines.
- **Makefile**: `check-fma` now also matches `vfnmadd*`/`vfnmsub*` (and AArch64 `fnmadd`/`fnmsub`), which the previous pattern missed; `prove_euc_n7.c` builds on macOS via `-D_DARWIN_C_SOURCE`.
- Zero changes to `code/`, `scripts/`, or `logs/` (`make sha256` passes 18/18). Theorem, proposition, and equation numbers are unchanged (the two new remarks are unnumbered).

## v1.0.1 — Permanent Zenodo DOI Embedded (2026-12-14)

- Embedded the permanent Zenodo Concept DOI (`10.5281/zenodo.25176750`, always resolving to the latest archival snapshot) in `paper/main.tex`, `paper/main.pdf`, `CITATION.cff`, and `README.md` (with Zenodo badge and BibTeX `doi` field).
- Zero changes to `code/`, `scripts/`, or `logs/` (`make sha256` passes 18/18).

## v1.0.0 — First Public Archival Release & Pre-Submission Review Polish (2026-12-14)

- Publicly released on GitHub and permanently archived on Zenodo (Concept DOI `10.5281/zenodo.25176750`; v1.0.0 Version DOI `10.5281/zenodo.25176751`), incorporating internal and informal pre-submission review feedback.
- Added co-author Shibo Zheng (`2023151610075@stu.scu.edu.cn`, ORCID `0009-0006-4347-0098`) and standalone reproducible script `scripts/check_conjecture61.py` (`make check-conjecture61`, included in `SHA256SUMS`).
- **Manuscript (`paper/main.tex`, `paper/main.pdf`, 24 pages, 0 warnings / 0 overfulls)** (zero changes to verification code or logs; all 18 `SHA256SUMS` pass):
  - Clarified concentric orbit-circle scope in Abstract, Section 1, Theorem 1.1, and Section 2.1, and revised Section 2.3 so automatic vanishing of the extrinsic Euclidean center of mass is presented uniformly with the centered Euclidean ($q = 0$) case and Lorentz boost conservation.
  - Replaced `"short proof"` with `"variational and certified proof"` / `"analytic reduction and certified computation"` for Theorem 1.2, clarifying its role as an independent verification complementary to Wu's unrefereed preprint and Lean 4 formalization.
  - Tightened Section 2.6 / Proposition 2.6 heading from `"local rigidity"` to `"dipole/antipodal spectral negativity"` (noting full local rigidity for $n = 3, 4$) and clarified the novelty of Proposition 2.7 ($\mathbb{S}^2$) relative to Diacu (2015).
  - Eliminated notation collisions across Sections 2–6 and Appendix A (`[m_j](Z)` vs. radial force `M_i`, `m_{\mathrm{floor},n}`, `\mathcal{D}_E`, `\mathcal{A}_4/\mathcal{B}_4`, `S_0/S_2/S_q`, `\nu_k`), clarified interval retention of first-order terms in (27), explicit monotonicity in Section 4.1(a)–(b), and narrow certified margins in Remark 5.5.
  - Added $10{,}000$-sample full-simplex Dirichlet numerical check for Conjecture 6.1 ($1{,}000$ samples per $n$ across $10$ values $n \in \{3,\dots,15\}$ in `binary64`, with all $478$ near-critical samples re-verified in $60$-digit arbitrary-precision decimal arithmetic to gradient residual $< 10^{-50}$, zero violations), replaced step variable `\eta` with collision-free `\tau`, unified `"concentric"` terminology across all $\mathbb{H}^2$ statements, and distinguished $R \in (0,\infty) \leftrightarrow q \in (0,1)$ from its closure $[0,1]$.
  - Expanded Appendix A (x86-64 SSE2 specification, exact Sterbenz lemma across $(1.58, 6.50]$, trigonometric input domain invariance & runtime guards, and Env 3 `RoundGuard`/MPFR/`volatile` safeguards under GCC `-frounding-math`) and added **Appendix B (Table 3: Lemma-to-Code Audit Map)** with explicit `hyp`/`euc` file attributions, transparent disclosure of the standalone verbatim primitive copy in `prove_euc_n7.c` and the $10^6$-point copy check in `verify_euc_n7_boost.cpp`, and exact characterization of the archived stdout logs (adding a `verify-all-logged` provenance-recording target to `Makefile`).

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
