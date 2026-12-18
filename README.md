# Exact Stopping Times and Super-Linear Lower Bounds for the Polynomial Collatz Map over $\mathbb{F}_2[x]$ (Lean 4 Formalization)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](https://github.com/leanprover-community/mathlib4)
[![Sorry count](https://img.shields.io/badge/sorry-0-brightgreen)](#quick-reproduction--verification)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-yellow.svg)](LICENSE)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24985837.svg)](https://doi.org/10.5281/zenodo.24985837)
[![Preprint](https://img.shields.io/badge/Hexagon-2612.02864v2-0f766e)](https://hexagonmath.org/2612.02864v2)

**Guanjie Gao** · School of Mathematical Sciences, Nankai University · [ORCID 0009-0001-7122-2466](https://orcid.org/0009-0001-7122-2466)

This Lean 4 formalization accompanies the [Hexagon preprint `hexagon:2612.02864v2`](https://hexagonmath.org/2612.02864v2).
It gives exact stopping times for a family of polynomials over $\mathbb{F}_2[x]$ and constructs, for every degree $d \ge 65535$, an odd polynomial whose orbit under the standard Collatz map takes more than $d\log_2 d$ steps to reach $1$.

[Reproduce the verification](#quick-reproduction--verification) · [Find a Lean declaration](SPEC_MAPPING.md) · [Cite the paper or software](#license--citation)

> **Scope for referees.** The paper gives mathematical proofs independently of Lean. The library covers termination, reversal duality, polynomial conjugacy, the exact $S_3$ orbit formula and the finite-degree bounds. Section 6 of the paper explains how these results fit together. The comparisons of maxima, asymptotic limits, non-visit observation following Corollary 3.4 and Laurent-series interpretation have no separate Lean declarations.

## Quick Reproduction & Verification

Install Git and [elan](https://github.com/leanprover/elan). The [toolchain file](lean-toolchain) selects Lean 4 `v4.36.0`, and [Lake](lakefile.toml) pins Mathlib to `v4.36.0`. The audit uses Bash and standard Unix tools including `awk`, `grep` and `wc`.

```bash
git clone https://github.com/gaoguanjie/poly-collatz-lean4.git
cd poly-collatz-lean4
lake exe cache get
bash verify.sh
```

The [verification script](verify.sh) performs four steps.

1. Check for carriage returns in project Lean files and print line and byte counts with `wc`. Compare the output with [Table 2](#repository-layout--module-table-paper-table-2) manually. The script does not enforce fixed counts.
2. Scan Lean code for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, `ofReduceBool` and `trustCompiler`, skipping comments and string contents.
3. Run `lake build`.
4. Run `lake env lean PolyCollatz.lean` and check the `#print axioms` output for the [29 selected declarations](PolyCollatz.lean#L17-L45) in Table 4. Each report must list exactly `[propext, Classical.choice, Quot.sound]`.

The expected totals are **10 Lean files**, **6,549 lines** and **316,624 bytes**, with no forbidden keywords in the scanned code. A successful audit prints

```text
ALL VERIFICATION CHECKS PASSED (29/29 theorems audited)
```

To inspect the build and axiom reports directly after fetching the cache, run the two Lean commands from the repository root.

```bash
lake build
lake env lean PolyCollatz.lean
```

## Summary of Formalized Results

The library represents $\mathbb F_2[x]$ as `(ZMod 2)[X]`. A polynomial $f$ is **odd** if $f(0)=1$. Write $t_{\min}(f,F)$ for the least nonnegative integer $t$ such that $F^{[t]}(f)=1$, when such a time exists. In Lean, [`stopTime F f`](PolyCollatz/Basic.lean#L127) defaults to zero if $f$ never reaches $1$. The [specification guide](SPEC_MAPPING.md) explains how the theorems establish termination.

### Termination, reversal and conjugacy

The [standard map *T* and shortcut map *T*<sub>1</sub>](PolyCollatz/Basic.lean#L95-L99) reach $1$ from every nonzero input. The [universal identity](PolyCollatz/Duality.lean#L507) holds for every $f\ne 0$.

$$
2t_{\min}(f,T_1)=t_{\min}(f,T)+\deg f.
$$

For **odd** $f$, the accelerated map $T_3$ and its reversal dual $S_3$ also reach $1$. Put $r=t_{\min}(\mathrm{rev}(f),S_3)$, where $\mathrm{rev}(f)=x^{\deg f}f(x^{-1})$. Reversal determines the stopping times for [*T*<sub>3</sub>](PolyCollatz/Duality.lean#L285) and for [*T*<sub>1</sub> and *T*](PolyCollatz/Duality.lean#L451-L457).

$$
t_{\min}(f,T_3)=r,\qquad
t_{\min}(f,T_1)=r+\deg f,\qquad
t_{\min}(f,T)=2r+\deg f.
$$

[`Duality.lean`](PolyCollatz/Duality.lean#L547) also proves that $\Phi$ and $\Phi^{-1}$ are inverse bijections and that $\hat{T}=\Phi\circ T_1\circ\Phi^{-1}$ agrees with Inselmann's piecewise formula. For odd $f\ne 1$,

$$
\hat{\tau}(f)=t_{\min}(f,\hat{T})=t_{\min}(f,T_1)-1.
$$

### Theorem A · Exact stopping times

For nonnegative integers $n,m$, define the [geometric family](PolyCollatz/Basic.lean#L235)

$$
Q(n,m)=\sum_{j=0}^{m}x^{j(2^n+1)}.
$$

For $1\le\ell\le k\le n$, let $g=Q(n,2^k-2^{k-\ell})$ and $D=\deg g$. The exact orbit formula is

$$
s=t_{\min}(g,S_3)=2^n\bigl((k+\ell-3)2^k+4\bigr).
$$

Since $g$ is [odd](PolyCollatz/Basic.lean#L281) and [self-reciprocal](PolyCollatz/Duality.lean#L515), the reversal identities give

$$
t_{\min}(g,T_3)=s,\qquad t_{\min}(g,T_1)=s+D,\qquad t_{\min}(g,T)=2s+D.
$$

In Lean, combine `reverse_polyQ` and the odd-input theorems in [`Duality.lean`](PolyCollatz/Duality.lean) with `stopTime_S3_polyQ_orbit_add` in [`ExactFormula.lean`](PolyCollatz/ExactFormula.lean#L168).

Setting $\ell=k$ gives $Q(n,2^k-1)$. The library gives explicit $S_3,T_1,T$ times for $P_n=Q(n,2^n-1)$ and $R_n=Q(n+1,2^n-1)$, including $n=1$. For $n\ge 1$ it also proves

$$
\hat{\tau}(P_n)=(2n-2)4^n+4\cdot 2^n-2.
$$

**Boundary cases in Lean.** Subtraction on `Nat` truncates negative results to zero. The direct formula [`stopTime_S3_polyQ_orbit`](PolyCollatz/ExactFormula.lean#L217) therefore assumes $k+\ell\ge 3$. The equivalent [`stopTime_S3_polyQ_orbit_add`](PolyCollatz/ExactFormula.lean#L168) covers the full range, including $k=\ell=1$, by writing

$$
s+3\cdot 2^{n+k}=(k+\ell)2^{n+k}+4\cdot 2^n.
$$

The $S_3$ and $T$ formulas for $P_n$ and $R_n$ likewise use additive forms to cover $n=1$.

### Theorem B · Lower bounds at every sufficiently large degree

**Two anchors.** For $d\ge 15$, set $n=\lfloor\log_4(d+1)\rfloor$. Choose $P_n$ if $d<\deg R_n$ and $R_n$ otherwise. Applying [`padOdd`](PolyCollatz/LowerBound.lean#L45) to this choice gives [an odd polynomial](PolyCollatz/LowerBound.lean#L100) $f$ of degree $d$ satisfying both inequalities

$$
\begin{aligned}
t_{\min}(f,T)&\ge (2n-2)d\ge d(\lfloor\log_2 d\rfloor-3),\\
2t_{\min}(f,T_1)&\ge (2n-1)d\ge d(\lfloor\log_2 d\rfloor-2).
\end{aligned}
$$

In particular, $t_{\min}(f,T)\ge d\ln d$ for $d\ge4095$ and $2t_{\min}(f,T_1)\ge d\ln d$ for $d\ge255$.

**Six anchors.** The refinement proves Rosenperl's empirical bound in base $2$ and for every real base $b\ge 2$. For each $d\ge65535=4^8-1$, the [discrete bound](PolyCollatz/LowerBound.lean#L285) and the [real logarithm bound](PolyCollatz/LowerBound.lean#L523) use the same odd polynomial $f$ of degree $d$, independent of $b$.

$$
t_{\min}(f,T)\ge d(\lfloor\log_2 d\rfloor+1)>d\log_2 d\ge d\log_b d.
$$

## Reviewer Guide

[`SPEC_MAPPING.md`](SPEC_MAPPING.md) maps results in Sections 1–5 and Appendix A to Lean declarations. It includes the definitions in Table 3, the 29 declarations audited in Table 4 and the boundary cases for natural-number subtraction.

| To check | Start here |
| :--- | :--- |
| Maps, termination predicate, stopping time and polynomial families | [`Basic.lean`](PolyCollatz/Basic.lean#L95) |
| Odd-input hypotheses, reversal and conjugacy | [`Duality.lean`](PolyCollatz/Duality.lean#L244) |
| Theorem A and its additive forms | [`ExactFormula.lean`](PolyCollatz/ExactFormula.lean#L168) |
| Degree padding and the witnesses for Theorem B | [`LowerBound.lean`](PolyCollatz/LowerBound.lean#L45) |

---

## Repository Layout & Module Table (Paper Table 2)

| File | Lines (`wc -l`) | Bytes (`wc -c`) | Role |
| :--- | ---: | ---: | :--- |
| [`PolyCollatz/Basic.lean`](PolyCollatz/Basic.lean) | 353 | 13,185 | Core definitions (`T`, `T1`, `stripX`, `T3`, `S1`, `S2`, `S3`, `Terminates`, `stopTime`, `polyQ`, `polyP`, `polyR`) |
| [`PolyCollatz/Truncation.lean`](PolyCollatz/Truncation.lean) | 511 | 21,786 | Universal truncation, gap jumps, low-term invariance, truncation monotonicity, period-power collapse |
| [`PolyCollatz/Duality.lean`](PolyCollatz/Duality.lean) | 714 | 31,159 | Universal termination, reversal duality ($T_3 \leftrightarrow S_3$), $2 t_{\min}(f, T_1) = t_{\min}(f, T) + \deg f$, $\Phi / \Phi^{-1} / \hat{T}$ conjugacy |
| [`PolyCollatz/LucasBlock.lean`](PolyCollatz/LucasBlock.lean) | 655 | 26,251 | Characteristic-2 Lucas submasks, geometric-series cancellation, $2^n$-block decomposition (`HBlock`, `EBlock`) |
| [`PolyCollatz/BlockZero.lean`](PolyCollatz/BlockZero.lean) | 698 | 35,727 | Block-Zero Shift Identity, exact degree at $(m+1)2^n$, top-drop collapse, half-power reduction |
| [`PolyCollatz/TailMonomial.lean`](PolyCollatz/TailMonomial.lean) | 1,285 | 66,699 | Bitwise block-submask toolkit and exact 3-monomial ($G_0$) / 4-monomial ($G_1$) trajectories |
| [`PolyCollatz/TailWindow.lean`](PolyCollatz/TailWindow.lean) | 1,311 | 70,833 | Deficit function, Master Error-Block Identity, Phase 1/2 window step, Tail-Window Collapse Theorem |
| [`PolyCollatz/ExactFormula.lean`](PolyCollatz/ExactFormula.lean) | 420 | 20,658 | Exact $S_3$ times for the orbit family, $S_3,T_1,T$ times for $P_n,R_n$ and $\hat{\tau}(P_n)$ |
| [`PolyCollatz/LowerBound.lean`](PolyCollatz/LowerBound.lean) | 557 | 28,445 | Odd degree padding, two-anchor bounds from $d=15$, natural-log thresholds $255,4095$ and six-anchor bounds from $d=65535$ |
| [`PolyCollatz.lean`](PolyCollatz.lean) | 45 | 1,881 | Re-exports the library and runs `#print axioms` on 29 selected declarations |
| **Lean 4 Total (10 files)** | **6,549** | **316,624** | **Zero `sorry`, zero `admit`, zero custom axioms** |

The [CI workflow](.github/workflows/ci.yml) fetches the Mathlib cache and runs [`bash verify.sh`](verify.sh) on Ubuntu. [`lake-manifest.json`](lake-manifest.json) records the exact dependency revisions.

---

## License & Citation

The Lean formalization is available under the [Apache License 2.0](LICENSE). Copyright 2026 Guanjie Gao. [`CITATION.cff`](CITATION.cff) records the software metadata and identifies the preprint as the preferred citation for the mathematical results.

### Cite the paper

Guanjie Gao. *Exact Stopping Times and Super-Linear Lower Bounds for the Polynomial Collatz Map over* $\mathbb{F}_2[x]$. Hexagon preprint [2612.02864v2](https://hexagonmath.org/2612.02864v2), 2026.

### Cite the formalization

For the Lean proofs, cite the [archived `v1.0.0` release](https://doi.org/10.5281/zenodo.24985837).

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
