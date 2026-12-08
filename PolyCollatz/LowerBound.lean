import PolyCollatz.Basic
import PolyCollatz.Truncation
import PolyCollatz.Duality
import PolyCollatz.ExactFormula
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Odd Degree Padding and Super-Linear Lower Bounds (Rosenperl's Bound for Every Base `b ≥ 2`)

This module proves:
1. `padOdd d g`: for any odd `g ∈ 𝔽₂[X]` with `g.natDegree ≤ d`, constructs an odd polynomial
   of exact degree `d` satisfying:
   - `stopTime T  (padOdd d g) ≥ 2 * stopTime S3 g + d`,
   - `stopTime T1 (padOdd d g) ≥ stopTime S3 g + d`.
   Over all nonzero polynomials the even witness `X^(d - deg g) * g` already attains the same
   stopping times; `padOdd` upgrades the witness to an odd polynomial (proving lower bounds for
   both `σ(d)` and `σ_odd(d)`).
2. `dyadic_lower_bound`: for every `d ≥ 15`, letting `n = Nat.log 4 (d + 1)`, there exists an odd
   polynomial `f ∈ 𝔽₂[X]` of exact degree `d` such that
   `(2 * n - 2) * d ≤ stopTime T f` and `(2 * n - 1) * d ≤ 2 * stopTime T1 f`.
3. `superlinear_log2_lower_bound`: for every `d ≥ 15`, there exists an odd polynomial `f` of
   degree `d` terminating under `T` and `T1` with
   `d * (Nat.log 2 d - 3) ≤ stopTime T f` and `d * (Nat.log 2 d - 2) ≤ 2 * stopTime T1 f`.
4. `rosenperl_lower_bound` (`d ≥ 4095`) and `shortcut_superlinear_lower_bound` (`d ≥ 255`):
   natural-logarithm lower bounds `d * Real.log d ≤ stopTime T f` and
   `d * Real.log d ≤ 2 * stopTime T1 f` using the two-anchor covering `{P_n, R_n}`.
5. `six_anchor_log2_lower_bound` (`d ≥ 65535`): refining `[4^n - 1, 4^(n+1) - 1)` by four
   intermediate tail-window orbit anchors `Q(n + 1, 2^k - 2^(k - l))` alongside `P_n` and `R_n`
   yields `d * (Nat.log 2 d + 1) ≤ stopTime T f`.
6. `rosenperl_logb_lower_bound` (`d ≥ 65535`): establishes Rosenperl's empirical lower bound
   `d * Real.logb b d < stopTime T f` simultaneously for every logarithm base `b ≥ 2`
   (including base `2` and base `e`), with `2 * stopTime T1 f = stopTime T f + d` holding
   universally by `two_mul_stopTime_T1_eq_stopTime_T_add_natDegree`.
-/

open Polynomial

namespace PolyCollatz

/-! ### Odd degree-padding construction -/

/-- Given an odd polynomial `g ∈ 𝔽₂[X]` with `g.natDegree ≤ d`, `padOdd d g` is an odd polynomial
of exact degree `d` whose reversal equals `g` (if `d = g.natDegree`) or `X^d + g` (if `g.natDegree < d`). -/
noncomputable def padOdd (d : ℕ) (g : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if d = g.natDegree then g.reverse else (X ^ d + g).reverse

lemma padOdd_props {d : ℕ} {g : (ZMod 2)[X]} (hg : g.coeff 0 = 1) (hle : g.natDegree ≤ d) :
    (padOdd d g).natDegree = d ∧
    (padOdd d g).coeff 0 = 1 ∧
    Terminates T (padOdd d g) ∧
    Terminates T1 (padOdd d g) ∧
    2 * stopTime S3 g + d ≤ stopTime T (padOdd d g) ∧
    stopTime S3 g + d ≤ stopTime T1 (padOdd d g) := by
  unfold padOdd
  by_cases heq : d = g.natDegree
  · rw [ite_eq_left heq]
    have hg_ne : g ≠ 0 := ne_zero_of_coeff_zero_eq_one hg
    have hodd_rev : g.reverse.coeff 0 = 1 := reverse_coeff_zero_of_ne_zero hg_ne
    have hdeg_rev : g.reverse.natDegree = d := by
      rw [reverse_natDegree_of_odd hg, heq]
    obtain ⟨htermT, hT⟩ := stopTime_T_eq_two_mul_S3_add_natDegree hodd_rev
    obtain ⟨htermT1, hT1⟩ := stopTime_T1_eq_S3_add_natDegree hodd_rev
    rw [reverse_reverse_of_odd hg, hdeg_rev] at hT hT1
    exact ⟨hdeg_rev, hodd_rev, htermT, htermT1, le_of_eq hT.symm, le_of_eq hT1.symm⟩
  · rw [ite_eq_right heq]
    have hlt : g.natDegree < d := by omega
    set h : (ZMod 2)[X] := X ^ d + g
    have hh_odd : h.coeff 0 = 1 := by
      unfold h
      rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, hg]
    have hh_ne : h ≠ 0 := ne_zero_of_coeff_zero_eq_one hh_odd
    have hh_deg : h.natDegree = d := by
      unfold h; rw [add_comm]
      exact natDegree_add_X_pow_of_lt (Or.inr hlt)
    have hodd_rev : h.reverse.coeff 0 = 1 := reverse_coeff_zero_of_ne_zero hh_ne
    have hdeg_rev : h.reverse.natDegree = d := by
      rw [reverse_natDegree_of_odd hh_odd, hh_deg]
    have htrunc : trunc g.natDegree h = g := by
      unfold h
      rw [trunc_add, trunc_eq_self_of_natDegree_le le_rfl]
      have h0 : trunc g.natDegree ((X : (ZMod 2)[X]) ^ d) = 0 := by
        ext r; rw [coeff_trunc, coeff_zero]
        split_ifs with hr
        · rw [coeff_X_pow, ite_eq_right (by omega)]
        · rfl
      rw [h0, zero_add]
    have hmono : stopTime S3 g ≤ stopTime S3 h :=
      stopTime_S3_le_of_trunc hh_odd hg (by rw [hh_deg]; exact hle) htrunc
    obtain ⟨htermT, hT⟩ := stopTime_T_eq_two_mul_S3_add_natDegree hodd_rev
    obtain ⟨htermT1, hT1⟩ := stopTime_T1_eq_S3_add_natDegree hodd_rev
    rw [reverse_reverse_of_odd hh_odd, hdeg_rev] at hT hT1
    exact ⟨hdeg_rev, hodd_rev, htermT, htermT1, by omega, by omega⟩

/-! ### Two-Anchor Dyadic Covering Across All Degrees `d ≥ 15` -/

/-- For every `d ≥ 15`, with `n = Nat.log 4 (d + 1) ≥ 2`, there exists an odd polynomial `f`
of exact degree `d` achieving `(2 * n - 2) * d ≤ stopTime T f` and
`(2 * n - 1) * d ≤ 2 * stopTime T1 f`. -/
theorem dyadic_lower_bound {d : ℕ} (hd : 15 ≤ d) :
    ∃ f : (ZMod 2)[X],
      f.natDegree = d ∧
      f.coeff 0 = 1 ∧
      Terminates T f ∧
      Terminates T1 f ∧
      (2 * Nat.log 4 (d + 1) - 2) * d ≤ stopTime T f ∧
      (2 * Nat.log 4 (d + 1) - 1) * d ≤ 2 * stopTime T1 f := by
  set n := Nat.log 4 (d + 1)
  have hn2 : 2 ≤ n := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 4)
    norm_num; omega
  have hlow : 4 ^ n ≤ d + 1 := Nat.pow_log_le_self 4 (by omega)
  have hhigh : d + 1 < 4 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (d + 1)
  have h4n1 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ']
  have hsub_add1 : (2 * n - 3) * d + d = (2 * n - 2) * d := by
    have : (2 * n - 3) + 1 = 2 * n - 2 := by omega
    calc (2 * n - 3) * d + d = ((2 * n - 3) + 1) * d := by ring
      _ = (2 * n - 2) * d := by rw [this]
  have hsub_add2 : (2 * n - 3) * d + 2 * d = (2 * n - 1) * d := by
    have : (2 * n - 3) + 2 = 2 * n - 1 := by omega
    calc (2 * n - 3) * d + 2 * d = ((2 * n - 3) + 2) * d := by ring
      _ = (2 * n - 1) * d := by rw [this]
  by_cases hmid : d < (polyR n).natDegree
  · -- Range 1: `4^n - 1 ≤ d < deg(R_n) < 2 * 4^n`, use anchor `P_n`
    refine ⟨padOdd d (polyP n), ?_⟩
    have hle : (polyP n).natDegree ≤ d := by rw [polyP_natDegree]; omega
    obtain ⟨hdeg, hodd, hT_term, hT1_term, hT_ge, hT1_ge⟩ :=
      padOdd_props (polyQ_coeff_zero n _) hle
    have hS3 := (stopTime_S3_polyP hn2).2
    have hd_lt : d < 2 * 4 ^ n := by
      rw [polyR_natDegree_expanded] at hmid
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have hmul_le : (2 * n - 3) * d ≤ 2 * ((2 * n - 3) * 4 ^ n) := by
      have : (2 * n - 3) * d ≤ (2 * n - 3) * (2 * 4 ^ n) := Nat.mul_le_mul_left _ (le_of_lt hd_lt)
      linarith
    refine ⟨hdeg, hodd, hT_term, hT1_term, ?_, ?_⟩
    · change 2 * stopTime S3 (polyP n) + d ≤ stopTime T (padOdd d (polyP n)) at hT_ge
      rw [hS3] at hT_ge; omega
    · change stopTime S3 (polyP n) + d ≤ stopTime T1 (padOdd d (polyP n)) at hT1_ge
      rw [hS3] at hT1_ge; omega
  · -- Range 2: `deg(R_n) ≤ d < 4^(n + 1) - 1 < 4 * 4^n`, use anchor `R_n`
    push Not at hmid
    refine ⟨padOdd d (polyR n), ?_⟩
    obtain ⟨hdeg, hodd, hT_term, hT1_term, hT_ge, hT1_ge⟩ :=
      padOdd_props (polyQ_coeff_zero (n + 1) _) hmid
    have hS3 := (stopTime_S3_polyR hn2).2
    have hd_lt : d < 4 * 4 ^ n := by omega
    have hmul_le : (2 * n - 3) * d ≤ 2 * ((4 * n - 6) * 4 ^ n) := by
      have h1 : (2 * n - 3) * d ≤ (2 * n - 3) * (4 * 4 ^ n) := Nat.mul_le_mul_left _ (le_of_lt hd_lt)
      have h2 : 2 * (4 * n - 6) = 4 * (2 * n - 3) := by omega
      nlinarith
    refine ⟨hdeg, hodd, hT_term, hT1_term, ?_, ?_⟩
    · change 2 * stopTime S3 (polyR n) + d ≤ stopTime T (padOdd d (polyR n)) at hT_ge
      rw [hS3] at hT_ge; omega
    · change stopTime S3 (polyR n) + d ≤ stopTime T1 (padOdd d (polyR n)) at hT1_ge
      rw [hS3] at hT1_ge; omega

/-! ### Super-Linear `log₂` Lower Bound (All `d ≥ 15`) -/

/-- For every `d ≥ 15`, there exists an odd polynomial `f ∈ 𝔽₂[X]` of exact degree `d` with
`d * (Nat.log 2 d - 3) ≤ stopTime T f` and `d * (Nat.log 2 d - 2) ≤ 2 * stopTime T1 f`. -/
theorem superlinear_log2_lower_bound {d : ℕ} (hd : 15 ≤ d) :
    ∃ f : (ZMod 2)[X],
      f.natDegree = d ∧
      f.coeff 0 = 1 ∧
      Terminates T f ∧
      Terminates T1 f ∧
      d * (Nat.log 2 d - 3) ≤ stopTime T f ∧
      d * (Nat.log 2 d - 2) ≤ 2 * stopTime T1 f := by
  obtain ⟨f, hdeg, hodd, hT_term, hT1_term, hT_ge, hT1_ge⟩ := dyadic_lower_bound hd
  set n := Nat.log 4 (d + 1)
  have hlt4 : d + 1 < 4 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (d + 1)
  have hlt2 : d < 2 ^ (2 * n + 2) := by
    have h4eq : 4 ^ (n + 1) = 2 ^ (2 * n + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_add, mul_one]
    omega
  have hlog2_lt : Nat.log 2 d < 2 * n + 2 := Nat.log_lt_of_lt_pow (by omega) hlt2
  have hleT : Nat.log 2 d - 3 ≤ 2 * n - 2 := by omega
  have hleT1 : Nat.log 2 d - 2 ≤ 2 * n - 1 := by omega
  have hmulT : d * (Nat.log 2 d - 3) ≤ (2 * n - 2) * d := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right d hleT
  have hmulT1 : d * (Nat.log 2 d - 2) ≤ (2 * n - 1) * d := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right d hleT1
  exact ⟨f, hdeg, hodd, hT_term, hT1_term, le_trans hmulT hT_ge, le_trans hmulT1 hT1_ge⟩

/-! ### Natural-Logarithm Lower Bounds (`d ≥ 4095` for `T`, `d ≥ 255` for `T1`) -/

/-- Elementary rational upper bound `Real.log 2 < 7 / 10` proved via 4-term Taylor lower bound
for `Real.exp (7 / 10) > 2`. -/
lemma real_log_two_lt_seven_tenths : Real.log 2 < (7 : ℝ) / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (7 : ℝ) / 10) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  linarith

private lemma real_log_lt_two_n_add_two_mul {d : ℕ} (hd : 1 ≤ d) :
    Real.log (d : ℝ) < (2 * (Nat.log 4 (d + 1) : ℝ) + 2) * ((7 : ℝ) / 10) := by
  set n := Nat.log 4 (d + 1)
  have hlt4 : d + 1 < 4 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (d + 1)
  have hlt2 : (d : ℝ) < (2 : ℝ) ^ (2 * n + 2) := by
    have hnat : d < 2 ^ (2 * n + 2) := by
      have h4eq : 4 ^ (n + 1) = 2 ^ (2 * n + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_add, mul_one]
      omega
    exact_mod_cast hnat
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_lt : Real.log (d : ℝ) < (2 * (n : ℝ) + 2) * Real.log 2 := by
    have h1 : Real.log (d : ℝ) < Real.log ((2 : ℝ) ^ (2 * n + 2)) :=
      Real.log_lt_log hd_pos hlt2
    rw [Real.log_pow] at h1
    simpa [Nat.cast_add, Nat.cast_mul] using h1
  have hpos_coef : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have h3 : (2 * (n : ℝ) + 2) * Real.log 2 < (2 * (n : ℝ) + 2) * ((7 : ℝ) / 10) :=
    mul_lt_mul_of_pos_left real_log_two_lt_seven_tenths hpos_coef
  linarith

/-- **Natural-Logarithm Lower Bound for Standard Collatz `T`** (`d ≥ 4095`):
For every integer `d ≥ 4095`, there exists an odd polynomial `f ∈ 𝔽₂[X]` of exact degree `d`
such that `f` terminates under `T` and `d * Real.log d ≤ stopTime T f`. -/
theorem rosenperl_lower_bound :
    ∀ d ≥ 4095, ∃ f : (ZMod 2)[X],
      f.natDegree = d ∧
      f.coeff 0 = 1 ∧
      Terminates T f ∧
      (d : ℝ) * Real.log (d : ℝ) ≤ (stopTime T f : ℝ) := by
  intro d hd
  obtain ⟨f, hdeg, hodd, hT_term, _, hT_ge, _⟩ := dyadic_lower_bound (by omega : 15 ≤ d)
  set n := Nat.log 4 (d + 1)
  have hn6 : 6 ≤ n := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 4)
    norm_num; omega
  have hlog_lt := real_log_lt_two_n_add_two_mul (by omega : 1 ≤ d)
  have hn6_r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hcast : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hlog_le : Real.log (d : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by
    rw [hcast]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hmul : (d : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) * ((2 * n - 2 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le (le_of_lt hd_pos)
  have hreal_T : ((2 * n - 2 : ℕ) : ℝ) * (d : ℝ) ≤ (stopTime T f : ℝ) := by
    exact_mod_cast hT_ge
  exact ⟨f, hdeg, hodd, hT_term, by linarith⟩

/-- **Natural-Logarithm Lower Bound for Shortcut Collatz `T1`** (`d ≥ 255`):
For every `d ≥ 255`, there exists an odd polynomial `f ∈ 𝔽₂[X]` of exact degree `d` such that
`f` terminates under `T1` and `d * Real.log d ≤ 2 * stopTime T1 f`. -/
theorem shortcut_superlinear_lower_bound :
    ∀ d ≥ 255, ∃ f : (ZMod 2)[X],
      f.natDegree = d ∧
      f.coeff 0 = 1 ∧
      Terminates T1 f ∧
      (d : ℝ) * Real.log (d : ℝ) ≤ 2 * (stopTime T1 f : ℝ) := by
  intro d hd
  obtain ⟨f, hdeg, hodd, _, hT1_term, _, hT1_ge⟩ := dyadic_lower_bound (by omega : 15 ≤ d)
  set n := Nat.log 4 (d + 1)
  have hn4 : 4 ≤ n := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 4)
    norm_num; omega
  have hlog_lt := real_log_lt_two_n_add_two_mul (by omega : 1 ≤ d)
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hlog_le : Real.log (d : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := by
    rw [hcast]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hmul : (d : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) * ((2 * n - 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le (le_of_lt hd_pos)
  have hreal_T1 : ((2 * n - 1 : ℕ) : ℝ) * (d : ℝ) ≤ 2 * (stopTime T1 f : ℝ) := by
    exact_mod_cast hT1_ge
  exact ⟨f, hdeg, hodd, hT1_term, by linarith⟩

/-! ### Six-Anchor Refinement and Rosenperl's Bound for Every Logarithm Base `b ≥ 2` (`d ≥ 65535`) -/

/-- **Six-Anchor Discrete `log₂` Lower Bound** (`d ≥ 65535 = 4^8 - 1`):
Partitioning `[4^n - 1, 4^(n+1) - 1)` by the six self-reciprocal odd anchors
`P_n`, `Q(n+1, 2^n - 2^(n-2))`, `Q(n+1, 2^n - 2^(n-3))`,
`R_n`, `Q(n+1, 2^(n+1) - 2^(n-1))`, `Q(n+1, 2^(n+1) - 2^(n-2))`
yields an odd polynomial `f ∈ 𝔽₂[X]` of exact degree `d` satisfying
`d * (Nat.log 2 d + 1) ≤ stopTime T f`. -/
theorem six_anchor_log2_lower_bound {d : ℕ} (hd : 65535 ≤ d) :
    ∃ f : (ZMod 2)[X],
      f.natDegree = d ∧
      f.coeff 0 = 1 ∧
      Terminates T f ∧
      Terminates T1 f ∧
      d * (Nat.log 2 d + 1) ≤ stopTime T f := by
  set n := Nat.log 4 (d + 1)
  have hn8 : 8 ≤ n := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 4)
    norm_num; omega
  have hlow : 4 ^ n ≤ d + 1 := Nat.pow_log_le_self 4 (by omega)
  have hhigh : d + 1 < 4 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (d + 1)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn8
  have hn_eq : n = m + 8 := by omega
  set q := 2 ^ (n - 3)
  have hq32 : 32 ≤ q := by
    have : 2 ^ 5 ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [q] using this
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq32
  have hq_eq : q = r + 32 := by omega
  have h2n2 : 2 ^ (n - 2) = 2 * q := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  have h2n1 : 2 ^ (n - 1) = 4 * q := by
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
    change q * 2 ^ 2 = 4 * q; ring
  have h2n : 2 ^ n = 8 * q := by
    rw [show n = (n - 3) + 3 by omega, pow_add]
    change q * 2 ^ 3 = 8 * q; ring
  have h2n_succ : 2 ^ (n + 1) = 16 * q := by
    rw [pow_succ', h2n]; ring
  have h4n : 4 ^ n = 64 * q ^ 2 := by
    rw [← two_pow_mul_two_pow, h2n]; ring
  have h4n_succ : 4 ^ (n + 1) = 256 * q ^ 2 := by
    rw [pow_succ', h4n]; ring
  -- Define the four intermediate tail-window orbit anchors
  set A1 := polyQ (n + 1) (2 ^ n - 2 ^ (n - 2))
  set A2 := polyQ (n + 1) (2 ^ n - 2 ^ (n - 3))
  set A4 := polyQ (n + 1) (2 ^ (n + 1) - 2 ^ (n - 1))
  set A5 := polyQ (n + 1) (2 ^ (n + 1) - 2 ^ (n - 2))
  have hdeg_A1 : A1.natDegree = 96 * q ^ 2 + 6 * q := by
    change (polyQ (n + 1) (2 ^ n - 2 ^ (n - 2))).natDegree = _
    rw [polyQ_natDegree, h2n, h2n2, h2n_succ]
    have hsub : 8 * q - 2 * q = 6 * q := by omega
    rw [hsub]; ring
  have hdeg_A2 : A2.natDegree = 112 * q ^ 2 + 7 * q := by
    change (polyQ (n + 1) (2 ^ n - 2 ^ (n - 3))).natDegree = _
    rw [polyQ_natDegree, h2n, h2n_succ]
    have hsub : 8 * q - q = 7 * q := by omega
    rw [hsub]; ring
  have hdeg_A4 : A4.natDegree = 192 * q ^ 2 + 12 * q := by
    change (polyQ (n + 1) (2 ^ (n + 1) - 2 ^ (n - 1))).natDegree = _
    rw [polyQ_natDegree, h2n_succ, h2n1]
    have hsub : 16 * q - 4 * q = 12 * q := by omega
    rw [hsub]; ring
  have hdeg_A5 : A5.natDegree = 224 * q ^ 2 + 14 * q := by
    change (polyQ (n + 1) (2 ^ (n + 1) - 2 ^ (n - 2))).natDegree = _
    rw [polyQ_natDegree, h2n_succ, h2n2]
    have hsub : 16 * q - 2 * q = 14 * q := by omega
    rw [hsub]; ring
  -- Lower half: `d < deg(R_n) < 2 * 4^n = 2^(2n + 1)`
  by_cases hR : d < (polyR n).natDegree
  · have hd_lt_pow : d < 2 ^ (2 * n + 1) := by
      have hR_deg := polyR_natDegree_expanded n
      have hpow : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by
        rw [pow_succ', show (2 : ℕ) ^ (2 * n) = 4 ^ n by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]]
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have hlog_le : Nat.log 2 d + 1 ≤ 2 * n + 1 := by
      have hlt := Nat.log_lt_of_lt_pow (by omega) hd_lt_pow
      omega
    have htarget_le : d * (Nat.log 2 d + 1) ≤ (2 * n + 1) * d := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right d hlog_le
    by_cases h1 : d < A1.natDegree
    · -- Subinterval 1: `[4^n - 1, deg A1)`, anchor `P_n`
      refine ⟨padOdd d (polyP n), ?_⟩
      have hle : (polyP n).natDegree ≤ d := by rw [polyP_natDegree]; omega
      obtain ⟨hdeg, hodd, hT_term, hT1_term, hT_ge, _⟩ :=
        padOdd_props (polyQ_coeff_zero n _) hle
      have hS3 := (stopTime_S3_polyP (by omega : 2 ≤ n)).2
      rw [h4n, h2n] at hS3
      have h2n3 : 2 * n - 3 = 2 * m + 13 := by omega
      rw [h2n3] at hS3
      have hmul_d : 2 * n * d ≤ 2 * n * (96 * q ^ 2 + 6 * q) :=
        Nat.mul_le_mul_left _ (by omega)
      have hgap :
          2 * (m + 8) * (96 * (r + 32) ^ 2 + 6 * (r + 32)) +
            (r + 32) * (64 * m * r + 128 * r + 2036 * m + 4064) =
          2 * ((2 * m + 13) * (64 * (r + 32) ^ 2) + 4 * (8 * (r + 32))) := by ring
      have hineq : 2 * n * d ≤ 2 * stopTime S3 (polyP n) := by
        rw [hS3]
        have hstep : 2 * n * (96 * q ^ 2 + 6 * q) ≤
            2 * ((2 * m + 13) * (64 * q ^ 2) + 4 * (8 * q)) := by
          rw [hn_eq, hq_eq]; omega
        exact le_trans hmul_d hstep
      refine ⟨hdeg, hodd, hT_term, hT1_term, ?_⟩
      change 2 * stopTime S3 (polyP n) + d ≤ stopTime T (padOdd d (polyP n)) at hT_ge
      have hlin : (2 * n + 1) * d = 2 * n * d + d := by ring
      omega
    · push Not at h1
      by_cases h2 : d < A2.natDegree
      · -- Subinterval 2: `[deg A1, deg A2)`, anchor `A1 = Q(n+1, 2^n - 2^(n-2))`
        refine ⟨padOdd d A1, ?_⟩
        obtain ⟨hdeg, hodd, hT_term, hT1_term, hT_ge, _⟩ :=
          padOdd_props (polyQ_coeff_zero (n + 1) _) h1
        have hS3 := (stopTime_S3_polyQ_orbit (n := n + 1) (k := n) (l := 2)
          (by omega) (by omega) (by omega) (by omega)).2
        change stopTime S3 A1 = 2 ^ (n + 1) * ((n + 2 - 3) * 2 ^ n + 4) at hS3
        rw [h2n_succ, h2n, show n + 2 - 3 = m + 7 by omega] at hS3
        have hmul_d : 2 * n * d ≤ 2 * n * (112 * q ^ 2 + 7 * q) :=
          Nat.mul_le_mul_left _ (by omega)
        have hgap :
            2 * (m + 8) * (112 * (r + 32) ^ 2 + 7 * (r + 32)) +
              (r + 32) * (32 * m * r + 1010 * m + 16) =
            2 * (16 * (r + 32) * ((m + 7) * (8 * (r + 32)) + 4)) := by ring
        have hineq : 2 * n * d ≤ 2 * stopTime S3 A1 := by
          rw [hS3]
          have hstep : 2 * n * (112 * q ^ 2 + 7 * q) ≤
              2 * (16 * q * ((m + 7) * (8 * q) + 4)) := by
            rw [hn_eq, hq_eq]; omega
          exact le_trans hmul_d hstep
        refine ⟨hdeg, hodd, hT_term, hT1_term, ?_⟩
        change 2 * stopTime S3 A1 + d ≤ stopTime T (padOdd d A1) at hT_ge
        have hlin : (2 * n + 1) * d = 2 * n * d + d := by ring
        omega
      · -- Subinterval 3: `[deg A2, deg R_n)`, anchor `A2 = Q(n+1, 2^n - 2^(n-3))`
        push Not at h2
        refine ⟨padOdd d A2, ?_⟩
        obtain ⟨hdeg, hodd, hT_term, hT1_term, hT_ge, _⟩ :=
          padOdd_props (polyQ_coeff_zero (n + 1) _) h2
        have hS3 := (stopTime_S3_polyQ_orbit (n := n + 1) (k := n) (l := 3)
          (by omega) (by omega) (by omega) (by omega)).2
        change stopTime S3 A2 = 2 ^ (n + 1) * ((n + 3 - 3) * 2 ^ n + 4) at hS3
        rw [h2n_succ, h2n, show n + 3 - 3 = n by omega] at hS3
        have hd_lt : d < 128 * q ^ 2 := by
          rw [polyR_natDegree_expanded, h4n, h2n] at hR
          omega
        have hmul_d : 2 * n * d ≤ 2 * n * (128 * q ^ 2) :=
          Nat.mul_le_mul_left _ (le_of_lt hd_lt)
        have hgap : 2 * n * (128 * q ^ 2) + 128 * q = 2 * (16 * q * (n * (8 * q) + 4)) := by ring
        have hineq : 2 * n * d ≤ 2 * stopTime S3 A2 := by
          rw [hS3]; omega
        refine ⟨hdeg, hodd, hT_term, hT1_term, ?_⟩
        change 2 * stopTime S3 A2 + d ≤ stopTime T (padOdd d A2) at hT_ge
        have hlin : (2 * n + 1) * d = 2 * n * d + d := by ring
        omega
  · -- Upper half: `deg(R_n) ≤ d < 4^(n + 1) - 1 < 2^(2n + 2)`
    push Not at hR
    have hd_lt_pow : d < 2 ^ (2 * n + 2) := by
      have hpow : 4 ^ (n + 1) = 2 ^ (2 * n + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_add, mul_one]
      omega
    have hlog_le : Nat.log 2 d + 1 ≤ 2 * n + 2 := by
      have hlt := Nat.log_lt_of_lt_pow (by omega) hd_lt_pow
      omega
    have htarget_le : d * (Nat.log 2 d + 1) ≤ (2 * n + 2) * d := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right d hlog_le
    by_cases h4 : d < A4.natDegree
    · -- Subinterval 4: `[deg R_n, deg A4)`, anchor `R_n`
      refine ⟨padOdd d (polyR n), ?_⟩
      obtain ⟨hdeg, hodd, hT_term, hT1_term, hT_ge, _⟩ :=
        padOdd_props (polyQ_coeff_zero (n + 1) _) hR
      have hS3 := (stopTime_S3_polyR (by omega : 2 ≤ n)).2
      rw [h4n, h2n, show 4 * n - 6 = 4 * m + 26 by omega] at hS3
      have hmul_d : (2 * n + 1) * d ≤ (2 * n + 1) * (192 * q ^ 2 + 12 * q) :=
        Nat.mul_le_mul_left _ (by omega)
      have hgap :
          (2 * (m + 8) + 1) * (192 * (r + 32) ^ 2 + 12 * (r + 32)) +
            (r + 32) * (128 * m * r + 64 * r + 4072 * m + 1972) =
          2 * ((4 * m + 26) * (64 * (r + 32) ^ 2) + 8 * (8 * (r + 32))) := by ring
      have hineq : (2 * n + 1) * d ≤ 2 * stopTime S3 (polyR n) := by
        rw [hS3]
        have hstep : (2 * n + 1) * (192 * q ^ 2 + 12 * q) ≤
            2 * ((4 * m + 26) * (64 * q ^ 2) + 8 * (8 * q)) := by
          rw [hn_eq, hq_eq]; omega
        exact le_trans hmul_d hstep
      refine ⟨hdeg, hodd, hT_term, hT1_term, ?_⟩
      change 2 * stopTime S3 (polyR n) + d ≤ stopTime T (padOdd d (polyR n)) at hT_ge
      have hlin : (2 * n + 2) * d = (2 * n + 1) * d + d := by ring
      omega
    · push Not at h4
      by_cases h5 : d < A5.natDegree
      · -- Subinterval 5: `[deg A4, deg A5)`, anchor `A4 = Q(n+1, 2^(n+1) - 2^(n-1))`
        refine ⟨padOdd d A4, ?_⟩
        obtain ⟨hdeg, hodd, hT_term, hT1_term, hT_ge, _⟩ :=
          padOdd_props (polyQ_coeff_zero (n + 1) _) h4
        have hS3 := (stopTime_S3_polyQ_orbit (n := n + 1) (k := n + 1) (l := 2)
          (by omega) (by omega) (by omega) (by omega)).2
        rw [show n + 1 - 2 = n - 1 by omega] at hS3
        change stopTime S3 A4 = 2 ^ (n + 1) * ((n + 1 + 2 - 3) * 2 ^ (n + 1) + 4) at hS3
        rw [h2n_succ, show n + 1 + 2 - 3 = m + 8 by omega] at hS3
        have hmul_d : (2 * n + 1) * d ≤ (2 * n + 1) * (224 * q ^ 2 + 14 * q) :=
          Nat.mul_le_mul_left _ (by omega)
        have hgap :
            (2 * (m + 8) + 1) * (224 * (r + 32) ^ 2 + 14 * (r + 32)) +
              (r + 32) * (64 * m * r + 288 * r + 2020 * m + 9106) =
            2 * (16 * (r + 32) * ((m + 8) * (16 * (r + 32)) + 4)) := by ring
        have hineq : (2 * n + 1) * d ≤ 2 * stopTime S3 A4 := by
          rw [hS3]
          have hstep : (2 * n + 1) * (224 * q ^ 2 + 14 * q) ≤
              2 * (16 * q * ((m + 8) * (16 * q) + 4)) := by
            rw [hn_eq, hq_eq]; omega
          exact le_trans hmul_d hstep
        refine ⟨hdeg, hodd, hT_term, hT1_term, ?_⟩
        change 2 * stopTime S3 A4 + d ≤ stopTime T (padOdd d A4) at hT_ge
        have hlin : (2 * n + 2) * d = (2 * n + 1) * d + d := by ring
        omega
      · -- Subinterval 6: `[deg A5, 4^(n+1) - 1)`, anchor `A5 = Q(n+1, 2^(n+1) - 2^(n-2))`
        push Not at h5
        refine ⟨padOdd d A5, ?_⟩
        obtain ⟨hdeg, hodd, hT_term, hT1_term, hT_ge, _⟩ :=
          padOdd_props (polyQ_coeff_zero (n + 1) _) h5
        have hS3 := (stopTime_S3_polyQ_orbit (n := n + 1) (k := n + 1) (l := 3)
          (by omega) (by omega) (by omega) (by omega)).2
        rw [show n + 1 - 3 = n - 2 by omega] at hS3
        change stopTime S3 A5 = 2 ^ (n + 1) * ((n + 1 + 3 - 3) * 2 ^ (n + 1) + 4) at hS3
        rw [h2n_succ, show n + 1 + 3 - 3 = n + 1 by omega] at hS3
        have hd_lt : d < 256 * q ^ 2 := by omega
        have hmul_d : (2 * n + 1) * d ≤ (2 * n + 1) * (256 * q ^ 2) :=
          Nat.mul_le_mul_left _ (le_of_lt hd_lt)
        have hgap :
            (2 * n + 1) * (256 * q ^ 2) + 256 * q ^ 2 + 128 * q =
            2 * (16 * q * ((n + 1) * (16 * q) + 4)) := by ring
        have hineq : (2 * n + 1) * d ≤ 2 * stopTime S3 A5 := by
          rw [hS3]; omega
        refine ⟨hdeg, hodd, hT_term, hT1_term, ?_⟩
        change 2 * stopTime S3 A5 + d ≤ stopTime T (padOdd d A5) at hT_ge
        have hlin : (2 * n + 2) * d = (2 * n + 1) * d + d := by ring
        omega

/-- **Main Theorem (Rosenperl's Empirical Lower Bound for Every Logarithm Base `b ≥ 2`)**:
For every integer `d ≥ 65535 = 4^8 - 1`, there exists an odd polynomial `f ∈ 𝔽₂[X]` of exact
degree `d` that terminates under `T` and `T1` and satisfies
`d * log_b d < stopTime T f` simultaneously for every real base `b ≥ 2` (including `b = 2` and
`b = e`). -/
theorem rosenperl_logb_lower_bound :
    ∀ d ≥ 65535, ∃ f : (ZMod 2)[X],
      f.natDegree = d ∧
      f.coeff 0 = 1 ∧
      Terminates T f ∧
      Terminates T1 f ∧
      ∀ b : ℝ, 2 ≤ b → (d : ℝ) * Real.logb b (d : ℝ) < (stopTime T f : ℝ) := by
  intro d hd
  obtain ⟨f, hdeg, hodd, hT_term, hT1_term, hbound⟩ := six_anchor_log2_lower_bound hd
  refine ⟨f, hdeg, hodd, hT_term, hT1_term, ?_⟩
  intro b hb
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlt_nat : d < 2 ^ (Nat.log 2 d + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have hlt_real : (d : ℝ) < (2 : ℝ) ^ (Nat.log 2 d + 1) := by exact_mod_cast hlt_nat
  have hlog_d : Real.log (d : ℝ) < ((Nat.log 2 d + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h1 := Real.log_lt_log hd_pos hlt_real
    rwa [Real.log_pow] at h1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hb
  have hlogb_pos : (0 : ℝ) < Real.log b := lt_of_lt_of_le hlog2_pos hlog2_le
  have hlogb_lt : Real.logb b (d : ℝ) < ((Nat.log 2 d + 1 : ℕ) : ℝ) := by
    rw [Real.logb, div_lt_iff₀ hlogb_pos]
    have hnonneg : (0 : ℝ) ≤ ((Nat.log 2 d + 1 : ℕ) : ℝ) := by positivity
    have hmul_le : ((Nat.log 2 d + 1 : ℕ) : ℝ) * Real.log 2 ≤
        ((Nat.log 2 d + 1 : ℕ) : ℝ) * Real.log b :=
      mul_le_mul_of_nonneg_left hlog2_le hnonneg
    linarith
  have hreal_bound : (d : ℝ) * ((Nat.log 2 d + 1 : ℕ) : ℝ) ≤ (stopTime T f : ℝ) := by
    exact_mod_cast hbound
  have hstrict : (d : ℝ) * Real.logb b (d : ℝ) < (d : ℝ) * ((Nat.log 2 d + 1 : ℕ) : ℝ) :=
    mul_lt_mul_of_pos_left hlogb_lt hd_pos
  linarith

end PolyCollatz
