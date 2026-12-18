# PolyCollatz Formalization Specification Mapping (`SPEC_MAPPING.md`)

This guide maps the definitions and results in the [Hexagon preprint (v2)](https://hexagonmath.org/2612.02864v2) to the Lean sources. It distinguishes individual theorem statements from consequences obtained by combining them. The paper's Section 6 describes the scope of the formalization.

- **Lean toolchain** ([`lean-toolchain`](lean-toolchain)): `leanprover/lean4:v4.36.0`
- **Dependencies** ([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)): `mathlib` (`rev = "v4.36.0"`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), library `PolyCollatz` (`version = "1.0.0"`)

The [archived release](https://doi.org/10.5281/zenodo.24985837) is tagged `v1.0.0`. Its [original Lake configuration](https://github.com/gaoguanjie/poly-collatz-lean4/blob/v1.0.0/lakefile.toml) still says `0.1.0`. The current package version matches the release tag.

---

## 1. Build Status, Module Inventory (Paper Table 2), and Kernel `#print axioms` Audit

### 1.1 Verification Commands

| Command | Exit Code | Summary | Notes |
| :--- | :---: | :--- | :--- |
| `lake build` | `0` | `Build completed successfully` | Lean may issue module-system warnings for Mathlib imports in `Basic.lean` and `LowerBound.lean`. |
| `lake env lean PolyCollatz.lean` | `0` | 29 `#print axioms` reports | Each selected declaration depends on exactly `[propext, Classical.choice, Quot.sound]`. |
| `bash verify.sh` | `0` | `ALL VERIFICATION CHECKS PASSED (29/29 theorems audited)` | Checks line endings, reports file sizes, scans source, builds the library and checks the axiom reports. |

### 1.2 Exact Line and Byte Counts Across All 10 `.lean` Modules (Paper Table 2)

The script rejects carriage returns and prints `wc -l -c` for each source file. Compare the counts below with the output manually. All ten files end with `\n`.

| # | Module File | Lines (`wc -l`) | Bytes (`wc -c`) | Mathematical Role |
| :---: | :--- | ---: | ---: | :--- |
| 1 | [`PolyCollatz/Basic.lean`](PolyCollatz/Basic.lean) | 353 | 13,185 | Core definitions (`T`, `T1`, `stripX`, `T3`, `S1`, `S2`, `S3`, `Terminates`, `stopTime`, `polyQ`, `polyP`, `polyR`) and basic properties |
| 2 | [`PolyCollatz/Truncation.lean`](PolyCollatz/Truncation.lean) | 511 | 21,786 | Truncation operator `trunc`, universal truncation `S3_iter_eq_trunc`, shift invariance, gap-jump lemma `S3_gap_jump`, one-sided gap stay `S3_gap_stay_of_coeff`, low-term invariance `S3_low_term_invariance`, truncation monotonicity `S3_trunc_monotone`, `one_add_X_pow_two_pow`, period-power collapse `S3_period_power_collapse` |
| 3 | [`PolyCollatz/Duality.lean`](PolyCollatz/Duality.lean) | 714 | 31,159 | Universal termination (`terminates_S3_of_odd`, `terminates_T_of_ne_zero`, `terminates_T1_of_ne_zero`), reversal duality (`rev_T3_eq_S3_rev`, `stopTime_T_eq_two_mul_S3_add_natDegree`, `stopTime_T1_eq_S3_add_natDegree`), universal identity `two_mul_stopTime_T1_eq_stopTime_T_add_natDegree`, `polyQ` self-reciprocity (`reverse_polyQ`), and Inselmann's conjugating bijections `Phi`/`PhiInv` and operator `That` |
| 4 | [`PolyCollatz/LucasBlock.lean`](PolyCollatz/LucasBlock.lean) | 655 | 26,251 | Characteristic-2 bitwise submask helpers, Lucas's theorem `coeff_one_add_X_pow`, geometric-series identity `one_add_X_pow_sub_mul_geom`, and carry-free $2^n$-block decomposition (`HBlock`, `EBlock`) |
| 5 | [`PolyCollatz/BlockZero.lean`](PolyCollatz/BlockZero.lean) | 698 | 35,727 | Block-Zero Shift Identity `blockZero_shift_identity`, base case `S3_polyQ_one_stopTime`, exact degree `blockZero_natDegree`, top-drop collapse `top_drop_collapse`, and half-power reduction `half_power_reduction` |
| 6 | [`PolyCollatz/TailMonomial.lean`](PolyCollatz/TailMonomial.lean) | 1,285 | 66,699 | Bitwise block-submask toolkit and exact $S_3$-trajectories of the 3-monomial $G_0$ (`three_monomial_trajectory`) and 4-monomial $G_1$ (`four_monomial_trajectory`) |
| 7 | [`PolyCollatz/TailWindow.lean`](PolyCollatz/TailWindow.lean) | 1,311 | 70,833 | Deficit function `deficit`, master error-block identity `EBlock_mul_pow_d`, exact $b = d$ two-monomial block formulas, Phase 1/2 window step, and Tail-Window Collapse Theorem `tail_window_collapse` |
| 8 | [`PolyCollatz/ExactFormula.lean`](PolyCollatz/ExactFormula.lean) | 420 | 20,658 | Exact $S_3$ times for the orbit family, $S_3,T_1,T$ times for $P_n$ and $R_n$, and $\hat{\tau}(P_n)$ |
| 9 | [`PolyCollatz/LowerBound.lean`](PolyCollatz/LowerBound.lean) | 557 | 28,445 | Odd degree padding (`padOdd`), two-anchor covering (`dyadic_lower_bound`, `superlinear_log2_lower_bound`, `rosenperl_lower_bound`, `shortcut_superlinear_lower_bound`), and six-anchor refinement (`six_anchor_log2_lower_bound`, `rosenperl_logb_lower_bound`) for every base $b \ge 2$ |
| 10 | [`PolyCollatz.lean`](PolyCollatz.lean) | 45 | 1,881 | Root re-export module and `#print axioms` audit of 29 selected declarations |
| **Total** | **10 `.lean` files** | **6,549** | **316,624** | **Zero `sorry`, zero `admit`, zero custom axioms** |

### 1.3 Forbidden-Keyword and Integrity Scan

[`verify.sh`](verify.sh) discovers all 10 `.lean` files deterministically, enforces pure LF line endings (zero `\r`), strips Lean line comments (`--`), nested block comments (`/- ... -/`), standard strings, char literals, and raw strings (`r#"..."#`) while scanning code splices inside interpolated strings (`s!"...{...}..."`), and performs a case-insensitive whole-word scan strictly on stripped Lean code:

| Check | Scope | Hits in Lean Code | Status |
| :--- | :---: | :---: | :--- |
| LF-only line endings (no `\r`) | All 10 `.lean` files | **0 CRLF** | PASS |
| Unclosed comments / strings at EOF | All 10 `.lean` files | **0** | PASS |
| `sorry`, `admit` | All 10 `.lean` files | **0** | PASS |
| `axiom` (custom axiom declarations) | All 10 `.lean` files | **0** | PASS (`#print axioms` uses plural `axioms`) |
| `native_decide`, `unsafe`, `implemented_by`, `partial` | All 10 `.lean` files | **0** | PASS |
| `ofReduceBool`, `trustCompiler` | All 10 `.lean` files | **0** | PASS |

---

## 2. Core Definitions Correspondence (Paper Table 3)

In Lean 4, the polynomial ring $\mathbb{F}_2[x]$ is formalized as `Polynomial (ZMod 2)` (abbreviated `(ZMod 2)[X]`), the indeterminate as `Polynomial.X`, polynomial degree as `Polynomial.natDegree` (with `0.natDegree = 0`), polynomial reversal as `Polynomial.reverse`, and division by $x$ (right-shifting coefficients) as `Polynomial.divX`.

### 2.1 Primary Mathematical Objects (12 Core Definitions)

| Mathematical Object | Lean Identifier & Location | Exact Lean Definition | Mathematical Meaning & Totalization Notes |
| :--- | :--- | :--- | :--- |
| Standard Collatz map $T$ | `PolyCollatz.T`<br>[`PolyCollatz/Basic.lean:95`](PolyCollatz/Basic.lean#L95) | `if f.coeff 0 = 0 then f.divX else (X + 1) * f + 1` | $T(f) = f/x$ if $f(0) = 0$, else $(x+1)f + 1$. Totalized with `T 0 = 0`; $1 \mapsto x \mapsto 1$. |
| Shortcut Collatz map $T_1$ | `PolyCollatz.T1`<br>[`PolyCollatz/Basic.lean:99`](PolyCollatz/Basic.lean#L99) | `if f.coeff 0 = 0 then f.divX else ((X + 1) * f + 1).divX` | $T_1(f) = f/x$ if $f(0) = 0$, else $((x+1)f + 1)/x$. `T1 0 = 0`; `T1 1 = 1`. |
| Odd accelerated map $T_3$ | `PolyCollatz.T3`<br>[`PolyCollatz/Basic.lean:107`](PolyCollatz/Basic.lean#L107) | `stripX ((X + 1) * f + 1)` | For odd $f$, $T_3(f) = ((x+1)f + 1)/x^{v_x((x+1)f + 1)}$ with $v_x \ge 1$. |
| Dual annihilation map $S_3$ | `PolyCollatz.S3`<br>[`PolyCollatz/Basic.lean:119`](PolyCollatz/Basic.lean#L119) | `S2 (S1 f)` | For $f \neq 0$, `S3 f = (X + 1) * f + X ^ (f.natDegree + 1)` ([`S3_eq_of_ne_zero`](PolyCollatz/Basic.lean#L197)); [`S3_zero`](PolyCollatz/Basic.lean#L203): `S3 0 = 0`; `S3 1 = 1`. |
| Minimum stopping time $t_{\min}(f, F)$ | `PolyCollatz.stopTime`<br>[`PolyCollatz/Basic.lean:127`](PolyCollatz/Basic.lean#L127) | `open Classical in if h : Terminates F f then Nat.find h else 0` | Least $t \in \mathbb{N}$ with $F^{[t]}(f) = 1$ if `Terminates F f`, else `0`. Section 5 explains the termination guarantees for the audited declarations. |
| Geometric family $Q(n, m)$ | `PolyCollatz.polyQ`<br>[`PolyCollatz/Basic.lean:235`](PolyCollatz/Basic.lean#L235) | `∑ s ∈ Finset.range (m + 1), X ^ (s * (2 ^ n + 1))` | Odd, degree $m(2^n + 1)$, self-reciprocal ([`reverse_polyQ`](PolyCollatz/Duality.lean#L515)). `polyQ n 0 = 1`. |
| Inselmann family $P_n$ | `PolyCollatz.polyP`<br>[`PolyCollatz/Basic.lean:240`](PolyCollatz/Basic.lean#L240) | `polyQ n (2 ^ n - 1)` | $P_n = Q(n, 2^n - 1)$ of exact degree `4 ^ n - 1` ([`polyP_natDegree`](PolyCollatz/Basic.lean#L308)). |
| Half-scale anchor $R_n$ | `PolyCollatz.polyR`<br>[`PolyCollatz/Basic.lean:244`](PolyCollatz/Basic.lean#L244) | `polyQ (n + 1) (2 ^ n - 1)` | $R_n = Q(n+1, 2^n - 1)$ of degree `(2 ^ n - 1) * (2 ^ (n + 1) + 1) = 2 * 4 ^ n - 2 ^ n - 1` ([`polyR_natDegree`](PolyCollatz/Basic.lean#L320), [`polyR_natDegree_expanded`](PolyCollatz/ExactFormula.lean#L356)). |
| Inverse conjugating bijection $\Phi^{-1}$ | `PolyCollatz.PhiInv`<br>[`PolyCollatz/Duality.lean:547`](PolyCollatz/Duality.lean#L547) | `f + f.divX` | Pure-polynomial form of $[\frac{x+1}{x} f]_{\ge 0}$; satisfies [`PhiInv_Phi`](PolyCollatz/Duality.lean#L571) and [`Phi_PhiInv`](PolyCollatz/Duality.lean#L606). |
| Conjugating bijection $\Phi$ | `PolyCollatz.Phi`<br>[`PolyCollatz/Duality.lean:552`](PolyCollatz/Duality.lean#L552) | `∑ k ∈ Finset.range (g.natDegree + 1), C (∑ j ∈ Finset.Ico k (g.natDegree + 1), g.coeff j) * X ^ k` | Pure-polynomial form of $[\frac{x}{x+1} g]_{\ge 0}$; fixes `1`. |
| Conjugated operator $\hat{T}$ | `PolyCollatz.That`<br>[`PolyCollatz/Duality.lean:635`](PolyCollatz/Duality.lean#L635) | `Phi (T1 (PhiInv f))` | $\hat{T} = \Phi \circ T_1 \circ \Phi^{-1}$; equivalent to piecewise definition by [`That_eq_piecewise`](PolyCollatz/Duality.lean#L641). |
| Odd degree-padding operator $\mathrm{padOdd}$ | `PolyCollatz.padOdd`<br>[`PolyCollatz/LowerBound.lean:45`](PolyCollatz/LowerBound.lean#L45) | `if d = g.natDegree then g.reverse else (X ^ d + g).reverse` | Given odd $g$ with $\deg g \le d$, constructs an odd polynomial of exact degree $d$ ([`padOdd_props`](PolyCollatz/LowerBound.lean#L48)). |

### 2.2 Auxiliary Definitions

| Mathematical Object | Lean Identifier & Location | Notes |
| :--- | :--- | :--- |
| Strip all factors of $x$ | `PolyCollatz.stripX` ([`PolyCollatz/Basic.lean:103`](PolyCollatz/Basic.lean#L103)) | `Polynomial.divX^[f.natTrailingDegree] f`; odd whenever $f \neq 0$. |
| Multiply by $x + 1$ ($S_1$) | `PolyCollatz.S1` ([`PolyCollatz/Basic.lean:111`](PolyCollatz/Basic.lean#L111)) | `(X + 1) * f`; first factor in $S_3 = S_2 \circ S_1$. |
| Kill leading term ($S_2$) | `PolyCollatz.S2` ([`PolyCollatz/Basic.lean:115`](PolyCollatz/Basic.lean#L115)) | `if f = 0 then 0 else f + X ^ f.natDegree`; strips $x^{\deg f}$ for $f \neq 0$. |
| Termination predicate | `PolyCollatz.Terminates` ([`PolyCollatz/Basic.lean:123`](PolyCollatz/Basic.lean#L123)) | `∃ t : ℕ, F^[t] f = 1`. |
| Degree-$D$ truncation | `PolyCollatz.trunc` ([`PolyCollatz/Truncation.lean:23`](PolyCollatz/Truncation.lean#L23)) | `∑ i ∈ Finset.range (D + 1), C (f.coeff i) * X ^ i`. |
| Block polynomial $H_{a, m, B}$ | `PolyCollatz.HBlock` ([`PolyCollatz/LucasBlock.lean:381`](PolyCollatz/LucasBlock.lean#L381)) | $H_{a,m,B}(x)=\sum_{u\preceq a,\,0\le B-u\le m}x^{B-u}$. The corresponding term in the block expansion is $x^{B\cdot 2^n}H_{a,m,B}(x)$. |
| Low error polynomial $E_{a, L}$ | `PolyCollatz.EBlock` ([`PolyCollatz/LucasBlock.lean:386`](PolyCollatz/LucasBlock.lean#L386)) | $\sum_{v \preceq a,\, v < L} x^v$. For $B\le m$ and $B\le a$, [`X_pow_mul_HBlock`](PolyCollatz/LucasBlock.lean#L468) gives $x^{a-B}H_{a,m,B}(x)=(x+1)^a+E_{a,a-B}(x)$. |
| Window deficit $\delta(d)$ | `PolyCollatz.deficit` ([`PolyCollatz/TailWindow.lean:20`](PolyCollatz/TailWindow.lean#L20)) | Governs window start degree: $\deg(S_3^{[a\cdot 2^n]} Q) = C\cdot 2^n + C - \delta(2^k - a)$. |

---

## 3. Paper-to-Lean Mapping (Sections 1–5 & Appendix A)

The comparisons of maxima in Remark 5.4, the limit statements, the non-visit observation after Corollary 3.4 and the Laurent-series interpretation have no separate Lean declarations. In Theorem B, the proof of [`superlinear_log2_lower_bound`](PolyCollatz/LowerBound.lean#L163) reuses the witness from `dyadic_lower_bound`. The proof of [`rosenperl_logb_lower_bound`](PolyCollatz/LowerBound.lean#L523) takes the witness from `six_anchor_log2_lower_bound` before introducing the base $b$.

| Paper Reference | Paper Result / Statement | Lean File & Line | Lean Declaration Name |
| :--- | :--- | :--- | :--- |
| **Section 1** | | | |
| Definition 1.1 | Polynomial Collatz maps $T, T_1, T_3, S_3$ and $t_{\min}$ | [`PolyCollatz/Basic.lean:95`](PolyCollatz/Basic.lean#L95) | `T`, `T1` (`:99`), `stripX` (`:103`), `T3` (`:107`), `S1` (`:111`), `S2` (`:115`), `S3` (`:119`), `Terminates` (`:123`), `stopTime` (`:127`) |
| Definition 1.2 | Geometric polynomial family $Q(n, m), P_n, R_n$ and self-reciprocity | [`PolyCollatz/Basic.lean:235`](PolyCollatz/Basic.lean#L235) | `polyQ`, `polyP` (`:240`), `polyR` (`:244`); `reverse_polyQ` ([`Duality.lean:515`](PolyCollatz/Duality.lean#L515)) |
| Theorem A, eq. (1.1) | Exact $S_3$-stopping time of $Q(n, 2^k - 2^{k-\ell})$ ($1 \le \ell \le k \le n$) | [`PolyCollatz/ExactFormula.lean:168`](PolyCollatz/ExactFormula.lean#L168) | `stopTime_S3_polyQ_orbit_add`, `stopTime_S3_polyQ_orbit` (`:217`, $k+\ell\ge3$) |
| Theorem A, consequences of (1.1) | For $g=Q(n,2^k-2^{k-\ell})$, $D=\deg g$ and $s=t_{\min}(g,S_3)$, the $T_3,T_1,T$ times are $s,s+D,2s+D$ respectively | [`Basic.lean:281`](PolyCollatz/Basic.lean#L281), [`Duality.lean:515`](PolyCollatz/Duality.lean#L515) | Combine `polyQ_coeff_zero` and `reverse_polyQ` with (1.1) and the odd-input identities of Proposition 2.7(ii)–(iii). |
| Theorem A, eq. (1.2) | Exact $S_3$-stopping time of $Q(n, 2^k - 1)$ ($1 \le k \le n$) | [`PolyCollatz/ExactFormula.lean:93`](PolyCollatz/ExactFormula.lean#L93) | `stopTime_S3_polyQ_add`, `stopTime_S3_polyQ_two_pow_sub_one` (`:119`, $k\ge2$) |
| Theorem A, eqs. (1.3)–(1.5) | Exact $S_3, T_1, T$-stopping times of $P_n$ and $R_n$ ($n \ge 1$) | [`PolyCollatz/ExactFormula.lean:244`](PolyCollatz/ExactFormula.lean#L244) | `stopTime_S3_polyP_add` (`:244`), `stopTime_S3_polyP` (`:253`), `stopTime_T1_polyP` (`:264`), `stopTime_T_polyP_add` (`:279`), `stopTime_T_polyP` (`:293`), `stopTime_S3_polyR_add` (`:333`), `stopTime_S3_polyR` (`:347`), `stopTime_T1_polyR` (`:370`), `stopTime_T_polyR_add` (`:387`), `stopTime_T_polyR` (`:403`) |
| Proposition 1.3(i) | Mutual invertibility of $\Phi$ and $\Phi^{-1}$ | [`PolyCollatz/Duality.lean:571`](PolyCollatz/Duality.lean#L571) | `PhiInv_Phi`, `Phi_PhiInv` (`:606`) |
| Proposition 1.3(ii) | Piecewise equivalence for Inselmann's $\hat{T}$ (eq. 1.6) | [`PolyCollatz/Duality.lean:641`](PolyCollatz/Duality.lean#L641) | `That_eq_piecewise` (via `That` `:635`) |
| Proposition 1.3(iii) | $\hat{\tau}(f) = t_{\min}(f, T_1) - 1$ for odd $f\ne1$ and exact formula for $\hat{\tau}(P_n)$ | [`PolyCollatz/Duality.lean:687`](PolyCollatz/Duality.lean#L687) | `PhiInv_eq_T1_of_odd` (`:670`), `stopTime_That_eq_stopTime_T1_sub_one` (`:687`), `stopTime_That_polyP` ([`ExactFormula.lean:312`](PolyCollatz/ExactFormula.lean#L312)) |
| Theorem B(i) | Two-anchor discrete lower bounds ($d \ge 15$) | [`PolyCollatz/LowerBound.lean:100`](PolyCollatz/LowerBound.lean#L100) | `dyadic_lower_bound`, `superlinear_log2_lower_bound` (`:163`) |
| Theorem B(ii) | $t_{\min}(f,T)\ge d\ln d$ for $d\ge4095$ and $2t_{\min}(f,T_1)\ge d\ln d$ for $d\ge255$ | [`PolyCollatz/LowerBound.lean:224`](PolyCollatz/LowerBound.lean#L224) | `rosenperl_lower_bound`, `shortcut_superlinear_lower_bound` (`:252`) |
| Theorem B(iii) | Rosenperl's bound in base $2$ and all $b \ge 2$ ($d \ge 65535$) | [`PolyCollatz/LowerBound.lean:285`](PolyCollatz/LowerBound.lean#L285) | `six_anchor_log2_lower_bound`, `rosenperl_logb_lower_bound` (`:523`) |
| **Section 2** | | | |
| Proposition 2.1 | Universal truncation $S_3^{[t]}(f) = \operatorname{trunc}_{\deg S_3^{[t]}(f)}((x+1)^t f)$ | [`PolyCollatz/Truncation.lean:137`](PolyCollatz/Truncation.lean#L137) | `S3_iter_eq_trunc` |
| Lemma 2.2(i)–(ii) | Shift invariance and $2^\ell$-period-power collapse | [`PolyCollatz/Truncation.lean:186`](PolyCollatz/Truncation.lean#L186) | `S3_iter_X_pow_mul`, `one_add_X_pow_two_pow` (`:486`), `S3_period_power_collapse` (`:500`) |
| Lemma 2.3 | Gap Jump Lemma | [`PolyCollatz/Truncation.lean:222`](PolyCollatz/Truncation.lean#L222) | `S3_gap_jump`, `S3_gap_drop` (`:254`), `S3_gap_jump_of_coeff` (`:328`) |
| Corollary 2.4 | One-sided gap stay | [`PolyCollatz/Truncation.lean:299`](PolyCollatz/Truncation.lean#L299) | `S3_gap_stay_of_coeff` |
| Theorem 2.5 | Low-Term Invariance | [`PolyCollatz/Truncation.lean:389`](PolyCollatz/Truncation.lean#L389) | `S3_low_term_invariance` |
| Proposition 2.6 | Truncation monotonicity & $S_3$-stopping-time monotonicity | [`PolyCollatz/Truncation.lean:448`](PolyCollatz/Truncation.lean#L448) | `S3_trunc_monotone`, `stopTime_S3_le_of_trunc` ([`Duality.lean:77`](PolyCollatz/Duality.lean#L77)) |
| Proposition 2.7(i)–(iv) | Termination and reversal for odd inputs in (i)–(iii). For every $f\ne0$, (iv) gives termination under $T,T_1$ and $2t_{\min}(f,T_1)=t_{\min}(f,T)+\deg f$. | [`PolyCollatz/Duality.lean:33`](PolyCollatz/Duality.lean#L33) | `terminates_S3_of_odd` (`:33`), `rev_T3_eq_S3_rev` (`:244`), `stopTime_T3_eq_S3_rev` (`:285`), `stopTime_T_eq_two_mul_S3_add_natDegree` (`:451`), `stopTime_T1_eq_S3_add_natDegree` (`:455`), `terminates_T_of_ne_zero` (`:460`), `terminates_T1_of_ne_zero` (`:468`), `two_mul_stopTime_T1_eq_stopTime_T_add_natDegree` (`:507`) |
| **Section 3** | | | |
| Section 3.1 | Lucas's theorem mod 2 and geometric-series cancellation | [`PolyCollatz/LucasBlock.lean:282`](PolyCollatz/LucasBlock.lean#L282) | `submask_iff_testBit` (`:21`), `submask_block_iff` (`:170`), `coeff_one_add_X_pow` (`:282`), `one_add_X_pow_sub_mul_geom` (`:369`) |
| Proposition 3.1 | Carry-free $2^n$-block decomposition and $H$–$E$ relation | [`PolyCollatz/LucasBlock.lean:468`](PolyCollatz/LucasBlock.lean#L468) | `X_pow_mul_HBlock` (`:468`), `one_add_X_pow_mul_polyQ_blocks` (`:496`), `coeff_one_add_X_pow_mul_polyQ_block` (`:564`) |
| Lemma 3.2 | Block-Zero Shift Identity | [`PolyCollatz/BlockZero.lean:147`](PolyCollatz/BlockZero.lean#L147) | `blockZero_shift_identity` |
| Theorem 3.3 | Block-Zero Trajectory: base case $t_{\min}(Q(n, 1), S_3) = 2^{n+1}$ and exact degree at $(m+1)2^n$ | [`PolyCollatz/BlockZero.lean:220`](PolyCollatz/BlockZero.lean#L220) | `S3_polyQ_one_exact` (`:220`), `S3_polyQ_one_stopTime` (`:275`), `blockZero_natDegree` (`:477`) |
| Corollary 3.4 | Top Drop and Half-Power Reduction | [`PolyCollatz/BlockZero.lean:604`](PolyCollatz/BlockZero.lean#L604) | `top_drop_collapse` (`:604`), `half_power_orbit` (`:626`), `half_power_reduction` (`:663`) |
| **Section 4** | | | |
| Theorem 4.1 | Master Error-Block Identity | [`PolyCollatz/TailWindow.lean:74`](PolyCollatz/TailWindow.lean#L74) | `EBlock_decomp` (`:74`), `EBlock_mul_pow_d` (`:215`) |
| Corollary 4.2 | Exact $2$-monomial block formulas at $b = d$ | [`PolyCollatz/TailWindow.lean:254`](PolyCollatz/TailWindow.lean#L254) | `HBlock_mul_pow_d_C` (`:254`), `HBlock_mul_pow_d_C_sub_one_eq` (`:422`), `HBlock_mul_pow_d_C_sub_one_gt` (`:457`), `HBlock_mul_pow_d_C_sub_two_gt` (`:487`) |
| Lemma 4.3 | Deficit function and Phase 1 Drop ($b = 0 \to d$) | [`PolyCollatz/TailWindow.lean:573`](PolyCollatz/TailWindow.lean#L573) | `phase1_drop_to_d` (using `deficit` `:20`) |
| Theorem 4.4 | $3$-Monomial Trajectory ($d = R$) | [`PolyCollatz/TailMonomial.lean:335`](PolyCollatz/TailMonomial.lean#L335) | `G0_jump1_to_jump3` (`:335`), `three_monomial_trajectory` (`:469`) |
| Theorem 4.5 | $4$-Monomial Trajectory ($d > R$) | [`PolyCollatz/TailMonomial.lean:637`](PolyCollatz/TailMonomial.lean#L637) | `G1_jump1_to_jump3` (`:637`), `G1_geom_23` (`:788`), `G1_step_t4_to_t5` (`:827`), `G1_reach_t5` (`:977`), `four_monomial_trajectory` (`:1144`) |
| Lemma 4.6 | Single-Window Step ($a \to a + 1$) | [`PolyCollatz/TailWindow.lean:834`](PolyCollatz/TailWindow.lean#L834) | `tail_window_phase2_eq` (`:834`), `tail_window_phase2_gt` (`:993`), `tail_window_step` (`:1189`) |
| Theorem 4.7 | Tail-Window Collapse Theorem | [`PolyCollatz/TailWindow.lean:1261`](PolyCollatz/TailWindow.lean#L1261) | `tail_window_collapse` |
| **Section 5** | | | |
| Lemma 5.1 | Recurrence in $k$ and tail-window orbit chaining | [`PolyCollatz/ExactFormula.lean:44`](PolyCollatz/ExactFormula.lean#L44) | `tail_window_chain` (`:44`), `S3_iter_to_half` (`:57`), `stopTime_S3_polyQ_recurrence` (`:75`), `tail_window_orbit_to_half` (`:140`) |
| Definition 5.2 | Odd degree padding $\operatorname{padOdd}(d, g)$ | [`PolyCollatz/LowerBound.lean:45`](PolyCollatz/LowerBound.lean#L45) | `padOdd` |
| Lemma 5.3 | Properties of $\operatorname{padOdd}$ | [`PolyCollatz/LowerBound.lean:48`](PolyCollatz/LowerBound.lean#L48) | `padOdd_props` |
| Proposition 5.5 | Two-anchor dyadic lower bound ($d \ge 15$) | [`PolyCollatz/LowerBound.lean:100`](PolyCollatz/LowerBound.lean#L100) | `dyadic_lower_bound` (and `real_log_two_lt_seven_tenths` `:193`) |
| Proposition 5.6 | Six-anchor discrete $\log_2$ lower bound ($d \ge 65535$) | [`PolyCollatz/LowerBound.lean:285`](PolyCollatz/LowerBound.lean#L285) | `six_anchor_log2_lower_bound` |
| **Appendix A** | | | |
| Appendix A intro | Blockwise splitting criterion | [`PolyCollatz/LucasBlock.lean:170`](PolyCollatz/LucasBlock.lean#L170) | `submask_block_iff`, `submask_block_mul_add` ([`TailMonomial.lean:30`](PolyCollatz/TailMonomial.lean#L30)) |
| Lemma A.1 | Elementary submask and modular properties | [`PolyCollatz/LucasBlock.lean:36`](PolyCollatz/LucasBlock.lean#L36) | `submask_le` (`LucasBlock.lean:36`), `eq_zero_of_lt_and_submask_two_pow` ([`TailMonomial.lean:41`](PolyCollatz/TailMonomial.lean#L41)), `submask_mul_two_pow_add_one_mod` (`:57`), `sub_mod_two_pow_of_dvd` (`:68`), `submask_sub_lowest_bit` (`:84`) |
| Lemma A.2 | Top-block submask gap | [`PolyCollatz/TailMonomial.lean:106`](PolyCollatz/TailMonomial.lean#L106) | `submask_lt_top_block_le` (`:106`), `submask_second_top_block` (`:138`) |
| Lemma A.3 | Boundary submask test for Blocks $C - 1$ and $C - 2$ | [`PolyCollatz/TailWindow.lean:294`](PolyCollatz/TailWindow.lean#L294) | `submask_L_C_iff` (`:294`), `not_submask_L_C_succ` (`:366`) |
| Lemma A.4 | Phase 1 submask characterization | [`PolyCollatz/TailWindow.lean:525`](PolyCollatz/TailWindow.lean#L525) | `submask_phase1_iff` |
| Lemma A.5 | Gap-jump submask characterizations (Jump 1, Jump 2, Top-$2J$) | [`PolyCollatz/TailMonomial.lean:155`](PolyCollatz/TailMonomial.lean#L155) | `submask_jump1_iff` (`:155`), `submask_jump2_iff` (`:224`), `submask_top_2J_iff` (`:275`) |

---

## 4. The 29 Selected Declarations in the Axiom Audit (Paper Table 4)

Every theorem below is audited via `#print axioms` in [`PolyCollatz.lean`](PolyCollatz.lean#L17-L45) and depends exclusively on `[propext, Classical.choice, Quot.sound]`.

| # | Lean Theorem Identifier | Location | Paper Reference |
| :-: | :--- | :--- | :--- |
| 1 | `PolyCollatz.terminates_S3_of_odd` | [`PolyCollatz/Duality.lean:33`](PolyCollatz/Duality.lean#L33) | Proposition 2.7(i): universal $S_3$-termination for odd $f$ |
| 2 | `PolyCollatz.terminates_T_of_ne_zero` | [`PolyCollatz/Duality.lean:460`](PolyCollatz/Duality.lean#L460) | Proposition 2.7(iv): universal $T$-termination for $f \neq 0$ |
| 3 | `PolyCollatz.terminates_T1_of_ne_zero` | [`PolyCollatz/Duality.lean:468`](PolyCollatz/Duality.lean#L468) | Proposition 2.7(iv): universal $T_1$-termination for $f \neq 0$ |
| 4 | `PolyCollatz.stopTime_T_eq_two_mul_S3_add_natDegree` | [`PolyCollatz/Duality.lean:451`](PolyCollatz/Duality.lean#L451) | Proposition 2.7(iii) for odd $f$ gives $t_{\min}(f, T) = 2\,t_{\min}(\operatorname{rev}(f), S_3) + \deg f$ |
| 5 | `PolyCollatz.stopTime_T1_eq_S3_add_natDegree` | [`PolyCollatz/Duality.lean:455`](PolyCollatz/Duality.lean#L455) | Proposition 2.7(iii) for odd $f$ gives $t_{\min}(f, T_1) = t_{\min}(\operatorname{rev}(f), S_3) + \deg f$ |
| 6 | `PolyCollatz.two_mul_stopTime_T1_eq_stopTime_T_add_natDegree` | [`PolyCollatz/Duality.lean:507`](PolyCollatz/Duality.lean#L507) | Proposition 2.7(iv): $2\,t_{\min}(f, T_1) = t_{\min}(f, T) + \deg f$ ($f \neq 0$) |
| 7 | `PolyCollatz.That_eq_piecewise` | [`PolyCollatz/Duality.lean:641`](PolyCollatz/Duality.lean#L641) | Proposition 1.3(ii), eq. (1.6): piecewise formula for $\hat{T}$ |
| 8 | `PolyCollatz.stopTime_That_eq_stopTime_T1_sub_one` | [`PolyCollatz/Duality.lean:687`](PolyCollatz/Duality.lean#L687) | Proposition 1.3(iii): $\hat{\tau}(f) = t_{\min}(f, T_1) - 1$ (odd $f \neq 1$) |
| 9 | `PolyCollatz.stopTime_S3_polyQ_orbit_add` | [`PolyCollatz/ExactFormula.lean:168`](PolyCollatz/ExactFormula.lean#L168) | Theorem A, eq. (1.1), additive form ($1 \le \ell \le k \le n$) |
| 10 | `PolyCollatz.stopTime_S3_polyQ_orbit` | [`PolyCollatz/ExactFormula.lean:217`](PolyCollatz/ExactFormula.lean#L217) | Theorem A, eq. (1.1), direct `Nat` form ($k + \ell \ge 3$) |
| 11 | `PolyCollatz.stopTime_S3_polyQ_add` | [`PolyCollatz/ExactFormula.lean:93`](PolyCollatz/ExactFormula.lean#L93) | Theorem A, eq. (1.2), additive form ($1 \le k \le n$) |
| 12 | `PolyCollatz.stopTime_S3_polyQ_two_pow_sub_one` | [`PolyCollatz/ExactFormula.lean:119`](PolyCollatz/ExactFormula.lean#L119) | Theorem A, eq. (1.2), direct `Nat` form ($2 \le k \le n$) |
| 13 | `PolyCollatz.stopTime_S3_polyP_add` | [`PolyCollatz/ExactFormula.lean:244`](PolyCollatz/ExactFormula.lean#L244) | Theorem A, eq. (1.3) left, additive form ($n \ge 1$) |
| 14 | `PolyCollatz.stopTime_S3_polyP` | [`PolyCollatz/ExactFormula.lean:253`](PolyCollatz/ExactFormula.lean#L253) | Theorem A, eq. (1.3) left, direct `Nat` form ($n \ge 2$) |
| 15 | `PolyCollatz.stopTime_T1_polyP` | [`PolyCollatz/ExactFormula.lean:264`](PolyCollatz/ExactFormula.lean#L264) | Theorem A, eq. (1.4) left, direct full range ($n \ge 1$) |
| 16 | `PolyCollatz.stopTime_T_polyP_add` | [`PolyCollatz/ExactFormula.lean:279`](PolyCollatz/ExactFormula.lean#L279) | Theorem A, eq. (1.5) left, additive form ($n \ge 1$) |
| 17 | `PolyCollatz.stopTime_T_polyP` | [`PolyCollatz/ExactFormula.lean:293`](PolyCollatz/ExactFormula.lean#L293) | Theorem A, eq. (1.5) left, direct `Nat` form ($n \ge 2$) |
| 18 | `PolyCollatz.stopTime_That_polyP` | [`PolyCollatz/ExactFormula.lean:312`](PolyCollatz/ExactFormula.lean#L312) | Proposition 1.3(iii): $\hat{\tau}(P_n)$ ($n \ge 1$) |
| 19 | `PolyCollatz.stopTime_S3_polyR_add` | [`PolyCollatz/ExactFormula.lean:333`](PolyCollatz/ExactFormula.lean#L333) | Theorem A, eq. (1.3) right, additive form ($n \ge 1$) |
| 20 | `PolyCollatz.stopTime_S3_polyR` | [`PolyCollatz/ExactFormula.lean:347`](PolyCollatz/ExactFormula.lean#L347) | Theorem A, eq. (1.3) right, direct `Nat` form ($n \ge 2$) |
| 21 | `PolyCollatz.stopTime_T1_polyR` | [`PolyCollatz/ExactFormula.lean:370`](PolyCollatz/ExactFormula.lean#L370) | Theorem A, eq. (1.4) right, direct full range ($n \ge 1$) |
| 22 | `PolyCollatz.stopTime_T_polyR_add` | [`PolyCollatz/ExactFormula.lean:387`](PolyCollatz/ExactFormula.lean#L387) | Theorem A, eq. (1.5) right, additive form ($n \ge 1$) |
| 23 | `PolyCollatz.stopTime_T_polyR` | [`PolyCollatz/ExactFormula.lean:403`](PolyCollatz/ExactFormula.lean#L403) | Theorem A, eq. (1.5) right, direct `Nat` form ($n \ge 2$) |
| 24 | `PolyCollatz.dyadic_lower_bound` | [`PolyCollatz/LowerBound.lean:100`](PolyCollatz/LowerBound.lean#L100) | Proposition 5.5 & Theorem B(i): two-anchor $\log_4$ bound ($d \ge 15$) |
| 25 | `PolyCollatz.superlinear_log2_lower_bound` | [`PolyCollatz/LowerBound.lean:163`](PolyCollatz/LowerBound.lean#L163) | Theorem B(i): discrete $\log_2$ bound ($d \ge 15$) |
| 26 | `PolyCollatz.rosenperl_lower_bound` | [`PolyCollatz/LowerBound.lean:224`](PolyCollatz/LowerBound.lean#L224) | Theorem B(ii): $t_{\min}(f, T) \ge d \ln d$ ($d \ge 4095$) |
| 27 | `PolyCollatz.shortcut_superlinear_lower_bound` | [`PolyCollatz/LowerBound.lean:252`](PolyCollatz/LowerBound.lean#L252) | Theorem B(ii): $2\,t_{\min}(f, T_1) \ge d \ln d$ ($d \ge 255$) |
| 28 | `PolyCollatz.six_anchor_log2_lower_bound` | [`PolyCollatz/LowerBound.lean:285`](PolyCollatz/LowerBound.lean#L285) | Proposition 5.6 & Theorem B(iii): $t_{\min}(f, T) \ge d(\lfloor \log_2 d \rfloor + 1)$ ($d \ge 65535$) |
| 29 | `PolyCollatz.rosenperl_logb_lower_bound` | [`PolyCollatz/LowerBound.lean:523`](PolyCollatz/LowerBound.lean#L523) | Theorem B(iii): $\forall b \ge 2,\; d\log_b d < t_{\min}(f, T)$ ($d \ge 65535$) |

---

## 5. `Nat` Truncated Subtraction (`Nat` Monus) and Totalization Analysis

In Lean, subtraction on `Nat` truncates negative results to zero. For example, at $k=\ell=1$ the integer coefficient $k+\ell-3$ equals $-1$, whereas the corresponding `Nat` expression equals $0$. The additive form moves the potentially negative contribution to the other side of the equality. The boundary column evaluates the first row at $k=\ell=1$, the second at $k=1$ and the remaining rows at $n=1$.

| Mathematical Formula (valid over $\mathbb{Z}$ for $1 \le \ell \le k \le n$, $n \ge 1$) | Boundary value | Direct `Nat` Theorem & Hypothesis | Full-Range Theorem (`≥ 1`) |
| :--- | :---: | :--- | :--- |
| $t_{\min}(Q(n, 2^k - 2^{k-\ell}), S_3) = 2^n((k+\ell-3)2^k + 4)$ | $2^{n+1}$ | `stopTime_S3_polyQ_orbit` (`3 ≤ k + l`) | `stopTime_S3_polyQ_orbit_add` (`1 ≤ l ≤ k ≤ n`) |
| $t_{\min}(Q(n, 2^k - 1), S_3) = 2^n((2k - 3)2^k + 4)$ | $2^{n+1}$ | `stopTime_S3_polyQ_two_pow_sub_one` (`2 ≤ k ≤ n`) | `stopTime_S3_polyQ_add` (`1 ≤ k ≤ n`) |
| $t_{\min}(P_n, S_3) = (2n - 3)4^n + 4\cdot 2^n$ | $4$ | `stopTime_S3_polyP` (`2 ≤ n`) | `stopTime_S3_polyP_add` (`1 ≤ n`) |
| $t_{\min}(P_n, T_1) = (2n - 2)4^n + 4\cdot 2^n - 1$ | $7$ | `stopTime_T1_polyP` (`1 ≤ n`, no underflow) | Directly covers all $n \ge 1$ |
| $\hat{\tau}(P_n) = (2n - 2)4^n + 4\cdot 2^n - 2$ | $6$ | `stopTime_That_polyP` (`1 ≤ n`, no underflow) | Directly covers all $n \ge 1$ |
| $t_{\min}(P_n, T) = (4n - 5)4^n + 8\cdot 2^n - 1$ | $11$ | `stopTime_T_polyP` (`2 ≤ n`) | `stopTime_T_polyP_add` (`1 ≤ n`) |
| $t_{\min}(R_n, S_3) = (4n - 6)4^n + 8\cdot 2^n$ | $8$ | `stopTime_S3_polyR` (`2 ≤ n`) | `stopTime_S3_polyR_add` (`1 ≤ n`) |
| $t_{\min}(R_n, T_1) = (4n - 4)4^n + 7\cdot 2^n - 1$ | $13$ | `stopTime_T1_polyR` (`1 ≤ n`, no underflow) | Directly covers all $n \ge 1$ |
| $t_{\min}(R_n, T) = (8n - 10)4^n + 15\cdot 2^n - 1$ | $21$ | `stopTime_T_polyR` (`2 ≤ n`) | `stopTime_T_polyR_add` (`1 ≤ n`) |

**Termination in the audit.** The value `stopTime F f = 0` alone cannot distinguish an initial value of $1$ from failure to terminate. Items 4–5 and 8–29 explicitly include `Terminates`. For the identity in item 6, items 2–3 guarantee termination under $T$ and $T_1$ for every nonzero input. Item 1 gives $S_3$ termination for odd inputs, including the reversals in items 4–5. Item 7 is an operator identity.
