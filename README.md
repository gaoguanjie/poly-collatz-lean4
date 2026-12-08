# Exact Stopping Times and Super-Linear Lower Bounds for the Polynomial Collatz Map over $\mathbb{F}_2[x]$ (Lean 4 Formalization)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](https://github.com/leanprover-community/mathlib4)
[![Sorry count](https://img.shields.io/badge/sorry-0-brightgreen)](#quick-reproduction--verification)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-yellow.svg)](LICENSE)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24985837.svg)](https://doi.org/10.5281/zenodo.24985837)

**Author:** Guanjie Gao (School of Mathematical Sciences, Nankai University; ORCID: [0009-0001-7122-2466](https://orcid.org/0009-0001-7122-2466))
**Status:** Accompanying Lean 4 formalization for the manuscript submitted to *Finite Fields and Their Applications*.

> **Self-containment note for referees:** All mathematical proofs in the accompanying manuscript are completely self-contained. This repository provides the corresponding full **Lean 4 (`v4.36.0`) + Mathlib4 (`v4.36.0`)** kernel-verified formalization across **10 modules (6,549 lines, 316,624 bytes)** with **zero `sorry`s**, **zero `admit`s**, **zero custom axioms**, and all **29 audited main theorems** depending exclusively on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## Summary of Formalized Results

Working over `(ZMod 2)[X]` ($\mathbb{F}_2[x]$), this library formalizes:

1. **Universal Termination, Reversal Duality, and $\hat{T}$-Conjugacy** ([`PolyCollatz/Duality.lean`](PolyCollatz/Duality.lean)):
   - Universal termination of $S_3$ on all odd polynomials and of $T, T_1$ on all nonzero polynomials.
   - Exact reversal duality $t_{\min}(f, T) = 2\,t_{\min}(\operatorname{rev}(f), S_3) + \deg f$, $t_{\min}(f, T_1) = t_{\min}(\operatorname{rev}(f), S_3) + \deg f$, and the universal identity $2\,t_{\min}(f, T_1) = t_{\min}(f, T) + \deg f$ for all $f \neq 0$.
   - Inselmann's conjugating bijections $\Phi, \Phi^{-1}$, piecewise equivalence for $\hat{T} = \Phi \circ T_1 \circ \Phi^{-1}$, and $\hat{\tau}(f) = t_{\min}(f, T_1) - 1$ for every odd $f \neq 1$.
2. **Exact Closed-Form Stopping Times — Theorem A** ([`PolyCollatz/ExactFormula.lean`](PolyCollatz/ExactFormula.lean)):
   - For all $1 \le \ell \le k \le n$,
     $$t_{\min}\bigl(Q(n, 2^k - 2^{k-\ell}),\, S_3\bigr) = 2^n\bigl((k + \ell - 3)\cdot 2^k + 4\bigr),$$
     with specializations to $Q(n, 2^k - 1)$, $P_n = Q(n, 2^n - 1)$, and $R_n = Q(n + 1, 2^n - 1)$ under $S_3, T_1, T$, and $\hat{\tau}(P_n) = (2n - 2)4^n + 4\cdot 2^n - 2$ for all $n \ge 1$.
3. **All-Degree Super-Linear Lower Bounds — Theorem B** ([`PolyCollatz/LowerBound.lean`](PolyCollatz/LowerBound.lean)):
   - **Two-anchor covering:** For every $d \ge 15$, an odd degree-$d$ polynomial $f$ with $t_{\min}(f, T) \ge (2\lfloor \log_4(d+1) \rfloor - 2)d \ge d(\lfloor \log_2 d \rfloor - 3)$ and $2\,t_{\min}(f, T_1) \ge (2\lfloor \log_4(d+1) \rfloor - 1)d \ge d(\lfloor \log_2 d \rfloor - 2)$; in particular $t_{\min}(f, T) \ge d\ln d$ for $d \ge 4095$ and $2\,t_{\min}(f, T_1) \ge d\ln d$ for $d \ge 255$.
   - **Six-anchor refinement (Rosenperl's empirical bound):** For every $d \ge 65535 = 4^8 - 1$, an odd degree-$d$ polynomial $f$ satisfying
     $$t_{\min}(f, T) \ge d\bigl(\lfloor \log_2 d \rfloor + 1\bigr) > d\log_2 d \ge d\log_b d \qquad (\forall\, b \ge 2).$$

---

## Quick Reproduction & Verification

With [`elan`](https://github.com/leanprover/elan) installed (which automatically selects `leanprover/lean4:v4.36.0` from [`lean-toolchain`](lean-toolchain)), reproduce the full kernel verification in 3 commands:

```bash
lake exe cache get
lake build
lake env lean PolyCollatz.lean
```

Or run the standalone one-command audit script (checks LF-only line endings, exact line/byte counts, comment/string-aware forbidden-keyword scan, `lake build`, and strict 29-theorem `#print axioms` allow-list):

```bash
bash verify.sh
```

**Expected output summary of `bash verify.sh`:**
- `[1/4]` Pure LF verified across all 10 `.lean` files: **6,549 lines**, **316,624 bytes** total (matching Paper Table 2).
- `[2/4]` Zero occurrences in Lean code of `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, `ofReduceBool`, or `trustCompiler`.
- `[3/4]` `lake build` succeeds with exit code `0`.
- `[4/4]` `lake env lean PolyCollatz.lean` prints all 29 audited theorems, each depending exclusively on `[propext, Classical.choice, Quot.sound]`, ending with:
  ```text
  ALL VERIFICATION CHECKS PASSED (29/29 theorems audited)
  ```

---

## Reviewer Guide: Inspecting Specification Fidelity

To quickly verify that the Lean 4 definitions and theorem statements faithfully match the manuscript:

1. **Core definitions** (`T`, `T1`, `stripX`, `T3`, `S3`, `Terminates`, `stopTime`, `polyQ`, `polyP`, `polyR`):
   [`PolyCollatz/Basic.lean`](PolyCollatz/Basic.lean)
2. **Universal termination, reversal duality, and Inselmann's $\Phi / \Phi^{-1} / \hat{T}$**:
   [`PolyCollatz/Duality.lean`](PolyCollatz/Duality.lean)
3. **Exact closed-form stopping times (Theorem A & `Nat` truncated-subtraction forms)**:
   [`PolyCollatz/ExactFormula.lean`](PolyCollatz/ExactFormula.lean)
4. **Odd degree padding (`padOdd`) and all-degree lower bounds (Theorem B)**:
   [`PolyCollatz/LowerBound.lean`](PolyCollatz/LowerBound.lean)
5. **Complete paper-to-Lean correspondence (Sections 1–5, Appendix A, Table 3, and all 29 theorems of Table 4)**:
   [`SPEC_MAPPING.md`](SPEC_MAPPING.md)

---

## Repository Layout & Module Table (Paper Table 2)

| File | Lines (`wc -l`) | Bytes (`wc -c`) | Role |
| :--- | ---: | ---: | :--- |
| [`PolyCollatz/Basic.lean`](PolyCollatz/Basic.lean) | 353 | 13,185 | Core definitions (`T`, `T1`, `stripX`, `T3`, `S1`, `S2`, `S3`, `Terminates`, `stopTime`, `polyQ`, `polyP`, `polyR`) |
| [`PolyCollatz/Truncation.lean`](PolyCollatz/Truncation.lean) | 511 | 21,786 | Universal truncation, gap jumps, low-term invariance, truncation monotonicity, period-power collapse |
| [`PolyCollatz/Duality.lean`](PolyCollatz/Duality.lean) | 714 | 31,159 | Universal termination, reversal duality ($T_3 \leftrightarrow S_3$), $2\,t_{\min}(f, T_1) = t_{\min}(f, T) + \deg f$, $\Phi / \Phi^{-1} / \hat{T}$ conjugacy |
| [`PolyCollatz/LucasBlock.lean`](PolyCollatz/LucasBlock.lean) | 655 | 26,251 | Characteristic-2 Lucas submasks, geometric-series cancellation, $2^n$-block decomposition (`HBlock`, `EBlock`) |
| [`PolyCollatz/BlockZero.lean`](PolyCollatz/BlockZero.lean) | 698 | 35,727 | Block-Zero Shift Identity, exact degree at $(m+1)2^n$, top-drop collapse, half-power reduction |
| [`PolyCollatz/TailMonomial.lean`](PolyCollatz/TailMonomial.lean) | 1,285 | 66,699 | Bitwise block-submask toolkit and exact 3-monomial ($G_0$) / 4-monomial ($G_1$) trajectories |
| [`PolyCollatz/TailWindow.lean`](PolyCollatz/TailWindow.lean) | 1,311 | 70,833 | Deficit function, Master Error-Block Identity, Phase 1/2 window step, Tail-Window Collapse Theorem |
| [`PolyCollatz/ExactFormula.lean`](PolyCollatz/ExactFormula.lean) | 420 | 20,658 | Telescoping recurrences and exact closed forms for $Q(n, 2^k - 2^{k-\ell})$, $Q(n, 2^k - 1)$, $P_n$, $R_n$, $\hat{\tau}(P_n)$ |
| [`PolyCollatz/LowerBound.lean`](PolyCollatz/LowerBound.lean) | 557 | 28,445 | Odd degree padding (`padOdd`), two-anchor covering ($d \ge 15, 255, 4095$), six-anchor refinement ($d \ge 65535$, all $b \ge 2$) |
| [`PolyCollatz.lean`](PolyCollatz.lean) | 45 | 1,881 | Root re-export module and `#print axioms` audit of all 29 main theorems |
| **Lean 4 Total (10 files)** | **6,549** | **316,624** | **Zero `sorry`, zero `admit`, zero custom axioms** |

Additional repository files:
- [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json): Pinned Lean 4 (`v4.36.0`) and Mathlib4 (`v4.36.0`) build configuration.
- [`verify.sh`](verify.sh): Idempotent one-command verification and audit script.
- [`SPEC_MAPPING.md`](SPEC_MAPPING.md): Complete paper-to-Lean declaration mapping and boundary analysis.
- [`CITATION.cff`](CITATION.cff) & [`LICENSE`](LICENSE): Citation metadata (CFF 1.2.0) and Apache-2.0 license.
- [`.github/workflows/ci.yml`](.github/workflows/ci.yml): Continuous integration workflow running `bash verify.sh` on Ubuntu.

---

## License & Citation

This formalization is released under the [Apache License 2.0](LICENSE) (Copyright 2026 Guanjie Gao). Citation metadata is provided in [`CITATION.cff`](CITATION.cff).

If you use this formalization, please cite the archived `v1.0.0` release:

```bibtex
@software{gao_2026_polycollatz_lean4,
  author       = {Gao, Guanjie},
  title        = {{Exact Stopping Times and Super-Linear Lower Bounds for the Polynomial Collatz Map over $\mathbb{F}_2[x]$ (Lean 4 Formalization)}},
  year         = {2026},
  version      = {v1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24985837},
  url          = {https://doi.org/10.5281/zenodo.24985837}
}
```
