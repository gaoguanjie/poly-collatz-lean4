import PolyCollatz.Basic
import PolyCollatz.Truncation
import PolyCollatz.Duality
import PolyCollatz.LucasBlock

/-!
# Block-Zero Exact Trajectory, Top Drop, and Half-Power Reduction

This module proves:
1. `blockZero_shift_identity`: the characteristic-2 shift identity
   `X * (X + 1)^(t + 2^n - 1) * Q(n, m) + (X + 1)^t * Q(n, m) = (X + 1)^(t - 1) * (1 + X^((m+1)*(2^n+1)))`.
2. `S3_polyQ_one_stopTime`: exact base case `stopTime S3 (polyQ n 1) = 2 ^ (n + 1)` for `n ≥ 1`.
3. `blockZero_natDegree`: for `1 ≤ m < 2^n`,
   `(S3^[(m + 1) * 2^n] (polyQ n m)).natDegree = (m - 1) * (2^n + 1)`.
4. `top_drop_collapse`: for `1 ≤ k ≤ n`,
   `S3^[2 ^ (n + k)] (polyQ n (2 ^ k - 1)) = polyQ n (2 ^ k - 2)`.
5. `half_power_reduction`: for `2 ≤ k ≤ n`,
   `stopTime S3 (polyQ n (2 ^ (k - 1))) = 2 ^ (n + k - 1) + stopTime S3 (polyQ n (2 ^ (k - 1) - 1))`.
-/

open Polynomial

namespace PolyCollatz

/-- Truncating `Q(n, m)` at degree `m' * (2^n + 1)` yields `Q(n, m')` when `m' ≤ m`. -/
lemma trunc_polyQ {n m m' : ℕ} (h : m' ≤ m) :
    trunc (m' * (2 ^ n + 1)) (polyQ n m) = polyQ n m' := by
  have hq : 0 < 2 ^ n + 1 := by positivity
  ext r
  rw [coeff_trunc, polyQ_coeff, polyQ_coeff]
  by_cases hr : r ≤ m' * (2 ^ n + 1)
  · rw [ite_eq_left hr]
    have hdiv : r / (2 ^ n + 1) ≤ m' := Nat.div_le_of_le_mul (by rwa [mul_comm])
    have hdivm : r / (2 ^ n + 1) ≤ m := le_trans hdiv h
    by_cases hmod : r % (2 ^ n + 1) = 0
    · rw [ite_eq_left ⟨hmod, hdivm⟩, ite_eq_left ⟨hmod, hdiv⟩]
    · rw [ite_eq_right (fun hc => hmod hc.1), ite_eq_right (fun hc => hmod hc.1)]
  · rw [ite_eq_right hr]
    symm
    rw [ite_eq_right]
    rintro ⟨hmod, hdiv⟩
    have hdm := Nat.div_add_mod r (2 ^ n + 1)
    rw [hmod, add_zero] at hdm
    have hle : (2 ^ n + 1) * (r / (2 ^ n + 1)) ≤ (2 ^ n + 1) * m' :=
      Nat.mul_le_mul_left (2 ^ n + 1) hdiv
    rw [hdm, mul_comm] at hle
    exact hr hle

/-- For `0 ≤ i ≤ 2^n` (i.e., `i < 2^n + 1`), the degree of `S3^[i] (Q(n, m))` (`m ≥ 1`) stays constant at `m * (2^n + 1)`. -/
lemma S3_polyQ_stay_N {n m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi : i < 2 ^ n + 1) :
    (S3^[i] (polyQ n m)).natDegree = m * (2 ^ n + 1) := by
  have hq : 0 < 2 ^ n + 1 := by positivity
  have hle : 2 ^ n + 1 ≤ m * (2 ^ n + 1) := Nat.le_mul_of_pos_left (2 ^ n + 1) hm
  apply S3_gap_stay_of_coeff (polyQ_ne_zero n m) (polyQ_natDegree n m) hle _ i hi
  intro r hr1 hr2
  rw [polyQ_coeff, ite_eq_right]
  rintro ⟨hmod, _⟩
  have hdm := Nat.div_add_mod r (2 ^ n + 1)
  rw [hmod, add_zero] at hdm
  have hsub : m * (2 ^ n + 1) - (2 ^ n + 1) = (m - 1) * (2 ^ n + 1) := by
    rw [Nat.sub_mul, one_mul]
  rw [hsub] at hr1
  have h1 : (m - 1) * (2 ^ n + 1) < (2 ^ n + 1) * (r / (2 ^ n + 1)) := by omega
  have h2 : (2 ^ n + 1) * (r / (2 ^ n + 1)) < m * (2 ^ n + 1) := by omega
  have h3 : m - 1 < r / (2 ^ n + 1) := by nlinarith
  have h4 : r / (2 ^ n + 1) < m := by nlinarith
  omega

/-- Exact formula after `2^n + 1` steps:
`S3^[2^n + 1] (Q(n, m)) = 1 + (X + X^(2^n)) * Q(n, m - 1)` for `m ≥ 1`. -/
lemma S3_polyQ_step1 {n m : ℕ} (hm : 1 ≤ m) :
    S3^[2 ^ n + 1] (polyQ n m) = 1 + (X + X ^ (2 ^ n)) * polyQ n (m - 1) := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hq : 0 < 2 ^ n + 1 := by positivity
  have hle : 2 ^ n + 1 ≤ m * (2 ^ n + 1) := Nat.le_mul_of_pos_left (2 ^ n + 1) hm
  have hmq_pos : 1 ≤ m * (2 ^ n + 1) := by nlinarith
  have hsub_mq : m * (2 ^ n + 1) - (2 ^ n + 1) = (m - 1) * (2 ^ n + 1) := by
    rw [Nat.sub_mul, one_mul]
  have hjump := S3_gap_jump_of_coeff (f := polyQ n m) (D := m * (2 ^ n + 1)) (Δ := 2 ^ n + 1)
    (polyQ_ne_zero n m) (polyQ_natDegree n m) (by omega) hle ?_ ?_
  · rw [hjump.2.2]
    have hpow : (X + 1 : (ZMod 2)[X]) ^ (2 ^ n + 1) =
        (1 + X ^ (2 ^ n + 1)) + (X + X ^ (2 ^ n)) := by
      rw [pow_succ, one_add_X_pow_two_pow]
      ring
    have hsplitQ : polyQ n m = polyQ n (m - 1) + X ^ (m * (2 ^ n + 1)) := by
      unfold polyQ
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Finset.sum_range_succ]
      rw [← hm1]
    have hprod : (X + 1 : (ZMod 2)[X]) ^ (2 ^ n + 1) * polyQ n m =
        (1 + (X + X ^ (2 ^ n)) * polyQ n (m - 1)) +
        (X ^ ((m + 1) * (2 ^ n + 1)) + (X + X ^ (2 ^ n)) * X ^ (m * (2 ^ n + 1))) := by
      rw [hpow, add_mul, polyQ_mul_one_add_X_pow, hsplitQ, mul_add]
      ring
    rw [hprod, trunc_add]
    have hlow : trunc (m * (2 ^ n + 1) - 1) (1 + (X + X ^ (2 ^ n)) * polyQ n (m - 1)) =
        1 + (X + X ^ (2 ^ n)) * polyQ n (m - 1) := by
      apply trunc_eq_self_of_natDegree_le
      have h1 : (1 : (ZMod 2)[X]).natDegree ≤ m * (2 ^ n + 1) - 1 := by
        rw [natDegree_one]; omega
      have h2 : ((X + X ^ (2 ^ n)) * polyQ n (m - 1)).natDegree ≤ m * (2 ^ n + 1) - 1 := by
        have hXN : (X + (X : (ZMod 2)[X]) ^ (2 ^ n)).natDegree ≤ 2 ^ n := by
          apply le_trans (natDegree_add_le _ _)
          have hx : (X : (ZMod 2)[X]).natDegree = 1 := natDegree_X
          have hxp : ((X : (ZMod 2)[X]) ^ (2 ^ n)).natDegree = 2 ^ n := natDegree_X_pow _
          rw [hx, hxp]
          exact max_le hN le_rfl
        have hmul := natDegree_mul_le (p := X + (X : (ZMod 2)[X]) ^ (2 ^ n)) (q := polyQ n (m - 1))
        rw [polyQ_natDegree] at hmul
        have hmq : (m - 1) * (2 ^ n + 1) + 2 ^ n = m * (2 ^ n + 1) - 1 := by
          have : (m - 1) * (2 ^ n + 1) + (2 ^ n + 1) = m * (2 ^ n + 1) := by
            rw [← hsub_mq, Nat.sub_add_cancel hle]
          omega
        omega
      exact le_trans (natDegree_add_le _ _) (max_le h1 h2)
    have hhigh : trunc (m * (2 ^ n + 1) - 1)
        (X ^ ((m + 1) * (2 ^ n + 1)) + (X + X ^ (2 ^ n)) * X ^ (m * (2 ^ n + 1))) = 0 := by
      ext r
      rw [coeff_trunc, coeff_zero]
      split_ifs with hr
      · have hr_lt_m1 : r ≠ (m + 1) * (2 ^ n + 1) := by
          have : (m + 1) * (2 ^ n + 1) = m * (2 ^ n + 1) + (2 ^ n + 1) := by ring
          omega
        rw [coeff_add, coeff_X_pow, ite_eq_right hr_lt_m1, zero_add, add_mul, coeff_add]
        have hc1 : (X * (X : (ZMod 2)[X]) ^ (m * (2 ^ n + 1))).coeff r = 0 := by
          rw [mul_comm, coeff_X_pow_mul', ite_eq_right (by omega)]
        have hc2 : ((X : (ZMod 2)[X]) ^ (2 ^ n) * X ^ (m * (2 ^ n + 1))).coeff r = 0 := by
          rw [← pow_add, coeff_X_pow, ite_eq_right (by omega)]
        rw [hc1, hc2, add_zero]
      · rfl
    rw [hlow, hhigh, add_zero]
  · rw [hsub_mq, polyQ_coeff, ite_eq_left]
    exact ⟨Nat.mul_mod_left (m - 1) _, by rw [Nat.mul_div_cancel (m - 1) hq]; omega⟩
  · intro r hr1 hr2
    rw [hsub_mq] at hr1
    rw [polyQ_coeff, ite_eq_right]
    rintro ⟨hmod, _⟩
    have hdm := Nat.div_add_mod r (2 ^ n + 1)
    rw [hmod, add_zero] at hdm
    have h3 : m - 1 < r / (2 ^ n + 1) := by nlinarith
    have h4 : r / (2 ^ n + 1) < m := by nlinarith
    omega

/-- **Block-Zero Shift Identity**: for every `t ≥ 1`,
`X * (X + 1)^(t + 2^n - 1) * Q(n, m) + (X + 1)^t * Q(n, m) = (X + 1)^(t - 1) * (1 + X^((m+1)*(2^n+1)))`. -/
theorem blockZero_shift_identity (n m : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    X * (X + 1 : (ZMod 2)[X]) ^ (t + 2 ^ n - 1) * polyQ n m +
      (X + 1 : (ZMod 2)[X]) ^ t * polyQ n m =
    (X + 1 : (ZMod 2)[X]) ^ (t - 1) * (1 + X ^ ((m + 1) * (2 ^ n + 1))) := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hcore : (X + 1 : (ZMod 2)[X]) * (X * (X + 1) ^ (2 ^ n - 1) + 1) = 1 + X ^ (2 ^ n + 1) := by
    have h1 : (X + 1 : (ZMod 2)[X]) * (X * (X + 1) ^ (2 ^ n - 1) + 1) =
        X * ((X + 1) * (X + 1) ^ (2 ^ n - 1)) + (X + 1) := by ring
    rw [h1, ← pow_succ', Nat.sub_add_cancel hN, one_add_X_pow_two_pow]
    have h2 : X * ((X : (ZMod 2)[X]) ^ (2 ^ n) + 1) + (X + 1) =
        1 + X ^ (2 ^ n + 1) + (X + X) := by
      rw [pow_succ]; ring
    rw [h2, poly_add_self, add_zero]
  have hpow1 : t + 2 ^ n - 1 = (t - 1) + 1 + (2 ^ n - 1) := by omega
  have hpow2 : t = (t - 1) + 1 := by omega
  calc
    X * (X + 1 : (ZMod 2)[X]) ^ (t + 2 ^ n - 1) * polyQ n m + (X + 1) ^ t * polyQ n m
        = (X + 1) ^ (t - 1) * ((X + 1) * (X * (X + 1) ^ (2 ^ n - 1) + 1)) * polyQ n m := by
          rw [hpow1]
          conv_lhs => rhs; rw [hpow2]
          rw [pow_add, pow_add, pow_one]
          ring
    _ = (X + 1) ^ (t - 1) * (1 + X ^ ((m + 1) * (2 ^ n + 1))) := by
          rw [hcore, mul_assoc, polyQ_mul_one_add_X_pow]

lemma blockZero_shift_coeff {n m t r : ℕ} (ht : 1 ≤ t) (hr1 : 1 ≤ r)
    (hr_lt : r < (m + 1) * (2 ^ n + 1)) :
    ((X + 1 : (ZMod 2)[X]) ^ (t + 2 ^ n - 1) * polyQ n m).coeff (r - 1) +
      ((X + 1 : (ZMod 2)[X]) ^ t * polyQ n m).coeff r =
    ((X + 1 : (ZMod 2)[X]) ^ (t - 1)).coeff r := by
  have hid := congr_arg (fun p => p.coeff r) (blockZero_shift_identity n m ht)
  simp only [coeff_add] at hid
  have hX : (X * (X + 1 : (ZMod 2)[X]) ^ (t + 2 ^ n - 1) * polyQ n m).coeff r =
      ((X + 1 : (ZMod 2)[X]) ^ (t + 2 ^ n - 1) * polyQ n m).coeff (r - 1) := by
    rw [mul_assoc]
    have hr' : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr', coeff_X_mul]
  have hrhs : ((X + 1 : (ZMod 2)[X]) ^ (t - 1) * (1 + X ^ ((m + 1) * (2 ^ n + 1)))).coeff r =
      ((X + 1 : (ZMod 2)[X]) ^ (t - 1)).coeff r := by
    rw [mul_add, mul_one, coeff_add, mul_comm, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
  rw [hX, hrhs] at hid
  exact hid

lemma blockZero_shift_coeff_eq {n m t r : ℕ} (ht : 1 ≤ t) (htr : t ≤ r)
    (hr_lt : r < (m + 1) * (2 ^ n + 1)) :
    ((X + 1 : (ZMod 2)[X]) ^ (t + 2 ^ n - 1) * polyQ n m).coeff (r - 1) =
      ((X + 1 : (ZMod 2)[X]) ^ t * polyQ n m).coeff r := by
  have hsum := blockZero_shift_coeff ht (by omega) hr_lt
  have h0 : ((X + 1 : (ZMod 2)[X]) ^ (t - 1)).coeff r = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_pow, natDegree_X_add_one, mul_one]
    omega
  rw [h0] at hsum
  have := congr_arg (· + ((X + 1 : (ZMod 2)[X]) ^ t * polyQ n m).coeff r) hsum
  simpa [add_assoc] using this

lemma blockZero_shift_coeff_flip {n m t : ℕ} (ht : 2 ≤ t)
    (ht_lt : t - 1 < (m + 1) * (2 ^ n + 1)) :
    ((X + 1 : (ZMod 2)[X]) ^ (t + 2 ^ n - 1) * polyQ n m).coeff (t - 2) =
      ((X + 1 : (ZMod 2)[X]) ^ t * polyQ n m).coeff (t - 1) + 1 := by
  have hsum := blockZero_shift_coeff (n := n) (m := m) (t := t) (r := t - 1)
    (by omega) (by omega) ht_lt
  have h1 : ((X + 1 : (ZMod 2)[X]) ^ (t - 1)).coeff (t - 1) = 1 := by
    rw [coeff_one_add_X_pow, Nat.and_self, ite_eq_left rfl]
  rw [h1] at hsum
  have hsub : t - 1 - 1 = t - 2 := by omega
  rw [hsub] at hsum
  have hsum' := congr_arg (· + ((X + 1 : (ZMod 2)[X]) ^ t * polyQ n m).coeff (t - 1)) hsum
  rw [add_assoc, zmod2_add_self, add_zero, add_comm (1 : ZMod 2)] at hsum'
  exact hsum'

/-! ### Exact Base Case `m = 1`: `stopTime S3 (polyQ n 1) = 2 ^ (n + 1)` -/

theorem S3_polyQ_one_exact {n : ℕ} (hn : 1 ≤ n) :
    S3^[2 ^ (n + 1)] (polyQ n 1) = 1 ∧
    ∀ s < 2 ^ (n + 1), S3^[s] (polyQ n 1) ≠ 1 := by
  have hN2 : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  have hstep1 : S3^[2 ^ n + 1] (polyQ n 1) = 1 + X + X ^ (2 ^ n) := by
    have h := S3_polyQ_step1 (n := n) (m := 1) le_rfl
    simp only [Nat.sub_self, polyQ_zero, mul_one] at h
    rw [h]; ring
  have hdeg1 : (S3^[2 ^ n + 1] (polyQ n 1)).natDegree = 2 ^ n := by
    rw [hstep1]
    have hlt : (1 + X : (ZMod 2)[X]).natDegree < 2 ^ n := by
      rw [add_comm, natDegree_X_add_one]; omega
    exact natDegree_add_X_pow_of_lt (Or.inr hlt)
  have hjump2 := S3_gap_jump_of_coeff (f := S3^[2 ^ n + 1] (polyQ n 1))
    (D := 2 ^ n) (Δ := 2 ^ n - 1)
    (by intro h0; rw [h0, natDegree_zero] at hdeg1; omega) hdeg1 (by omega) (by omega) ?_ ?_
  · have h2N : 2 ^ (n + 1) = (2 ^ n - 1) + (2 ^ n + 1) := by rw [pow_succ]; omega
    have hreach : S3^[2 ^ (n + 1)] (polyQ n 1) = 1 := by
      rw [h2N, Function.iterate_add_apply, hjump2.2.2,
        S3_iter_eq_trunc (2 ^ n + 1) (polyQ n 1), hdeg1,
        trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add,
        show (2 ^ n - 1) + (2 ^ n + 1) = 2 ^ (n + 1) by omega, one_add_X_pow_two_pow]
      ext r
      rw [coeff_trunc]
      split_ifs with hr
      · rw [add_mul, one_mul, coeff_add, coeff_X_pow_mul',
          ite_eq_right (by rw [pow_succ]; omega), zero_add, polyQ_coeff, coeff_one]
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [ite_eq_right hr0, ite_eq_right]
          rintro ⟨hmod, _⟩
          have hlt : r < 2 ^ n + 1 := by omega
          rw [Nat.mod_eq_of_lt hlt] at hmod
          exact hr0 hmod
      · rw [coeff_one, ite_eq_right (by omega)]
    refine ⟨hreach, ?_⟩
    intro s hs heq
    have hdeg0 : (S3^[s] (polyQ n 1)).natDegree = 0 := by rw [heq, natDegree_one]
    by_cases hs1 : s < 2 ^ n + 1
    · have := S3_polyQ_stay_N (n := n) (m := 1) le_rfl hs1
      omega
    · have hi : s - (2 ^ n + 1) < 2 ^ n - 1 := by rw [pow_succ] at hs; omega
      have hseq : s = (s - (2 ^ n + 1)) + (2 ^ n + 1) := by omega
      have hds := hjump2.1 (s - (2 ^ n + 1)) hi
      rw [← Function.iterate_add_apply, ← hseq] at hds
      omega
  · rw [hstep1, show 2 ^ n - (2 ^ n - 1) = 1 by omega, coeff_add, coeff_add, coeff_one, coeff_X,
      coeff_X_pow]
    simp [show 1 ≠ 2 ^ n by omega]
  · intro r hr1 hr2
    rw [hstep1, coeff_add, coeff_add, coeff_one, coeff_X, coeff_X_pow]
    simp [show r ≠ 0 by omega, show 1 ≠ r by omega, show r ≠ 2 ^ n by omega]

theorem S3_polyQ_one_stopTime {n : ℕ} (hn : 1 ≤ n) :
    stopTime S3 (polyQ n 1) = 2 ^ (n + 1) :=
  stopTime_eq_of_spec (S3_polyQ_one_exact hn).1 (S3_polyQ_one_exact hn).2

/-! ### Exact Block-Zero Helpers & Main Theorem for `1 ≤ m < 2^n` -/

/-- Step 1 coefficient characterization for `2 ≤ m < 2^n`. -/
lemma blockZero_step1_spec {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < 2 ^ n) :
    (S3^[2 ^ n + 1] (polyQ n m)).natDegree = m * (2 ^ n + 1) - 1 ∧
    ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n + 1) * polyQ n m).coeff (m * (2 ^ n + 1) - 1) = 1 ∧
    ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n + 1) * polyQ n m).coeff
      (m * (2 ^ n + 1) - 1 - (2 ^ n - 1)) = 1 ∧
    ∀ r, m * (2 ^ n + 1) - 1 - (2 ^ n - 1) < r → r < m * (2 ^ n + 1) - 1 →
      ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n + 1) * polyQ n m).coeff r = 0 := by
  have hN4 : 4 ≤ 2 ^ n := by
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have : n ≤ 1 := by omega
      have : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
      omega
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
    simpa using this
  have hq_pos : 0 < 2 ^ n + 1 := by positivity
  have hstep := S3_polyQ_step1 (n := n) (m := m) (by omega)
  have hmq_split : (m - 1) * (2 ^ n + 1) + (2 ^ n + 1) = m * (2 ^ n + 1) := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  have hmq_split2 : (m - 2) * (2 ^ n + 1) + (2 ^ n + 1) = (m - 1) * (2 ^ n + 1) := by
    have hm1 : m - 1 - 1 = m - 2 := by omega
    rw [← hm1, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  have hsub_eq : m * (2 ^ n + 1) - 1 - (2 ^ n - 1) = (m - 1) * (2 ^ n + 1) + 1 := by omega
  have hcoeff_s1 : ∀ r, (m - 1) * (2 ^ n + 1) + 1 ≤ r → r ≤ m * (2 ^ n + 1) - 1 →
      (S3^[2 ^ n + 1] (polyQ n m)).coeff r =
        if r = m * (2 ^ n + 1) - 1 ∨ r = (m - 1) * (2 ^ n + 1) + 1 then 1 else 0 := by
    intro r hr1 hr2
    have hmq1_pos : 1 ≤ (m - 1) * (2 ^ n + 1) := by nlinarith
    rw [hstep, coeff_add, coeff_one, ite_eq_right (by omega), zero_add, add_mul, coeff_add]
    have hcX : (X * polyQ n (m - 1)).coeff r =
        if r = (m - 1) * (2 ^ n + 1) + 1 then 1 else 0 := by
      have hr' : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr', coeff_X_mul]
      rw [polyQ_coeff]
      by_cases hreq : r = (m - 1) * (2 ^ n + 1) + 1
      · rw [ite_eq_left hreq, ite_eq_left]
        have : r - 1 = (m - 1) * (2 ^ n + 1) := by omega
        rw [this]
        exact ⟨Nat.mul_mod_left (m - 1) _, by rw [Nat.mul_div_cancel (m - 1) hq_pos]⟩
      · rw [ite_eq_right hreq, ite_eq_right]
        rintro ⟨hmod, hdiv⟩
        have hdm := Nat.div_add_mod (r - 1) (2 ^ n + 1)
        rw [hmod, add_zero] at hdm
        have hle : (2 ^ n + 1) * ((r - 1) / (2 ^ n + 1)) ≤ (2 ^ n + 1) * (m - 1) :=
          Nat.mul_le_mul_left _ hdiv
        rw [hdm, mul_comm] at hle
        omega
    have hcXN : (X ^ (2 ^ n) * polyQ n (m - 1)).coeff r =
        if r = m * (2 ^ n + 1) - 1 then 1 else 0 := by
      have hgeN : 2 ^ n ≤ r := by
        have : 2 ^ n + 1 ≤ (m - 1) * (2 ^ n + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [coeff_X_pow_mul', ite_eq_left hgeN, polyQ_coeff]
      have hmq_eq : m * (2 ^ n + 1) - 1 - 2 ^ n = (m - 1) * (2 ^ n + 1) := by omega
      by_cases hreq : r = m * (2 ^ n + 1) - 1
      · rw [ite_eq_left hreq, hreq, hmq_eq, ite_eq_left]
        exact ⟨Nat.mul_mod_left (m - 1) _, by rw [Nat.mul_div_cancel (m - 1) hq_pos]⟩
      · rw [ite_eq_right hreq, ite_eq_right]
        rintro ⟨hmod, _⟩
        have hdm := Nat.div_add_mod (r - 2 ^ n) (2 ^ n + 1)
        rw [hmod, add_zero] at hdm
        have h1 : (m - 2) * (2 ^ n + 1) < (2 ^ n + 1) * ((r - 2 ^ n) / (2 ^ n + 1)) := by omega
        have h2 : (2 ^ n + 1) * ((r - 2 ^ n) / (2 ^ n + 1)) < (m - 1) * (2 ^ n + 1) := by omega
        have h3 : m - 2 < (r - 2 ^ n) / (2 ^ n + 1) := by nlinarith
        have h4 : (r - 2 ^ n) / (2 ^ n + 1) < m - 1 := by nlinarith
        omega
    rw [hcX, hcXN]
    have hne_end : (m - 1) * (2 ^ n + 1) + 1 ≠ m * (2 ^ n + 1) - 1 := by omega
    by_cases h1 : r = m * (2 ^ n + 1) - 1
    · rw [h1, ite_eq_right hne_end.symm, ite_eq_left rfl, ite_eq_left (Or.inl rfl), zero_add]
    · by_cases h2 : r = (m - 1) * (2 ^ n + 1) + 1
      · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left (Or.inr h2), add_zero]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by tauto), add_zero]
  have hdeg_s1 : (S3^[2 ^ n + 1] (polyQ n m)).natDegree = m * (2 ^ n + 1) - 1 := by
    apply le_antisymm
    · rw [hstep]
      have h1 : (1 : (ZMod 2)[X]).natDegree ≤ m * (2 ^ n + 1) - 1 := by
        rw [natDegree_one]; omega
      have hXN : (X + (X : (ZMod 2)[X]) ^ (2 ^ n)).natDegree ≤ 2 ^ n := by
        apply le_trans (natDegree_add_le _ _)
        have hx : (X : (ZMod 2)[X]).natDegree = 1 := natDegree_X
        have hxp : ((X : (ZMod 2)[X]) ^ (2 ^ n)).natDegree = 2 ^ n := natDegree_X_pow _
        rw [hx, hxp]
        exact max_le (by omega) le_rfl
      have h2 := natDegree_mul_le (p := X + (X : (ZMod 2)[X]) ^ (2 ^ n)) (q := polyQ n (m - 1))
      rw [polyQ_natDegree] at h2
      exact le_trans (natDegree_add_le _ _) (max_le h1 (by omega))
    · apply le_natDegree_of_ne_zero
      rw [hcoeff_s1 (m * (2 ^ n + 1) - 1) (by omega) le_rfl, ite_eq_left (Or.inl rfl)]
      exact one_ne_zero
  refine ⟨hdeg_s1, ?_, ?_, ?_⟩
  · have heq := congr_arg (fun p => p.coeff (m * (2 ^ n + 1) - 1))
      (S3_iter_eq_trunc (2 ^ n + 1) (polyQ n m))
    rw [hdeg_s1, coeff_trunc, ite_eq_left le_rfl] at heq
    rw [← heq, hcoeff_s1 (m * (2 ^ n + 1) - 1) (by omega) le_rfl, ite_eq_left (Or.inl rfl)]
  · have heq := congr_arg (fun p => p.coeff ((m - 1) * (2 ^ n + 1) + 1))
      (S3_iter_eq_trunc (2 ^ n + 1) (polyQ n m))
    rw [hdeg_s1, coeff_trunc, ite_eq_left (by omega)] at heq
    rw [hsub_eq, ← heq, hcoeff_s1 ((m - 1) * (2 ^ n + 1) + 1) le_rfl (by omega),
      ite_eq_left (Or.inr rfl)]
  · intro r hr1 hr2
    rw [hsub_eq] at hr1
    have heq := congr_arg (fun p => p.coeff r) (S3_iter_eq_trunc (2 ^ n + 1) (polyQ n m))
    rw [hdeg_s1, coeff_trunc, ite_eq_left (by omega)] at heq
    rw [← heq, hcoeff_s1 r (by omega) (by omega), ite_eq_right (by omega)]

/-- Inductive Block-Zero invariant for `1 ≤ i ≤ m` (when `2 ≤ m < 2^n`). -/
lemma blockZero_induct {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < 2 ^ n) :
    ∀ i, 1 ≤ i → i ≤ m →
      let ti := i * (2 ^ n - 1) + 2
      let Di := m * (2 ^ n + 1) - i
      (S3^[ti] (polyQ n m)).natDegree = Di ∧
      ((X + 1 : (ZMod 2)[X]) ^ ti * polyQ n m).coeff Di = 1 ∧
      ((X + 1 : (ZMod 2)[X]) ^ ti * polyQ n m).coeff (Di - (2 ^ n - 1)) = 1 ∧
      ∀ r, Di - (2 ^ n - 1) < r → r < Di →
        ((X + 1 : (ZMod 2)[X]) ^ ti * polyQ n m).coeff r = 0 := by
  have hN4 : 4 ≤ 2 ^ n := by
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have : n ≤ 1 := by omega
      have : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
      omega
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
    simpa using this
  intro i hi1 him
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only
      have ht1 : 1 * (2 ^ n - 1) + 2 = 2 ^ n + 1 := by omega
      rw [ht1]
      exact blockZero_step1_spec hm2 hmn
    · have hi1' : 1 ≤ i := by omega
      have hi_lt_m : i < m := by omega
      dsimp only at ih ⊢
      obtain ⟨hdeg_i, hc_top, hc_bot, hc_mid⟩ := ih hi1' (le_of_lt hi_lt_m)
      set ti := i * (2 ^ n - 1) + 2
      set Di := m * (2 ^ n + 1) - i
      have hti1 : (i + 1) * (2 ^ n - 1) + 2 = ti + (2 ^ n - 1) := by
        simp only [ti]; ring
      have hDi1 : m * (2 ^ n + 1) - (i + 1) = Di - 1 := by
        simp only [Di]; omega
      have hS3_ne : S3^[ti] (polyQ n m) ≠ 0 := S3_iter_ne_zero_of_odd (polyQ_coeff_zero n m) _
      have hDi_ge : 2 ^ n - 1 ≤ Di := by
        have hmq_ge : 2 * (2 ^ n + 1) ≤ m * (2 ^ n + 1) := Nat.mul_le_mul_right _ hm2
        omega
      have hjump := S3_gap_jump_of_coeff (f := S3^[ti] (polyQ n m)) (D := Di) (Δ := 2 ^ n - 1)
        hS3_ne hdeg_i (by omega) hDi_ge
        (by rw [S3_iter_eq_trunc ti (polyQ n m), hdeg_i, coeff_trunc, ite_eq_left (by omega)]
            exact hc_bot)
        (fun r hr1 hr2 => by
          rw [S3_iter_eq_trunc ti (polyQ n m), hdeg_i, coeff_trunc, ite_eq_left (by omega)]
          exact hc_mid r hr1 hr2)
      have htrunc_next : S3^[ti + (2 ^ n - 1)] (polyQ n m) =
          trunc (Di - 1) ((X + 1 : (ZMod 2)[X]) ^ (ti + (2 ^ n - 1)) * polyQ n m) := by
        rw [add_comm ti (2 ^ n - 1), Function.iterate_add_apply, hjump.2.2,
          S3_iter_eq_trunc ti (polyQ n m), hdeg_i,
          trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, add_comm]
      have hti_le_bot : ti ≤ Di - (2 ^ n - 1) := by
        have hmul1 : (i + 1) * (2 ^ n - 1) ≤ m * (2 ^ n - 1) :=
          Nat.mul_le_mul_right (2 ^ n - 1) (by omega)
        have hmq_id : m * (2 ^ n - 1) + 2 * m = m * (2 ^ n + 1) := by
          have : (2 ^ n - 1) + 2 = 2 ^ n + 1 := by omega
          calc m * (2 ^ n - 1) + 2 * m = m * ((2 ^ n - 1) + 2) := by ring
            _ = m * (2 ^ n + 1) := by rw [this]
        have hti_exp : ti + (2 ^ n - 1) = (i + 1) * (2 ^ n - 1) + 2 := by
          simp only [ti]; ring
        omega
      have hshift_all : ∀ r, Di - (2 ^ n - 1) ≤ r → r ≤ Di →
          ((X + 1 : (ZMod 2)[X]) ^ (ti + (2 ^ n - 1)) * polyQ n m).coeff (r - 1) =
            ((X + 1 : (ZMod 2)[X]) ^ ti * polyQ n m).coeff r := by
        intro r hr1 hr2
        have hpow_eq : ti + (2 ^ n - 1) = ti + 2 ^ n - 1 := by omega
        have hr_lt : r < (m + 1) * (2 ^ n + 1) := by
          have : (m + 1) * (2 ^ n + 1) = m * (2 ^ n + 1) + (2 ^ n + 1) := by ring
          omega
        rw [hpow_eq]
        exact blockZero_shift_coeff_eq (by omega) (by omega) hr_lt
      have hc_top' : ((X + 1 : (ZMod 2)[X]) ^ (ti + (2 ^ n - 1)) * polyQ n m).coeff (Di - 1) = 1 := by
        rw [hshift_all Di (by omega) le_rfl, hc_top]
      have hdeg_next : (S3^[ti + (2 ^ n - 1)] (polyQ n m)).natDegree = Di - 1 := by
        rw [htrunc_next]
        exact natDegree_eq_of_trunc_coeff le_rfl hc_top' (fun r hr1 hr2 => by omega)
      rw [hti1, hDi1]
      refine ⟨hdeg_next, hc_top', ?_, ?_⟩
      · have hsub_eq : Di - 1 - (2 ^ n - 1) = Di - (2 ^ n - 1) - 1 := by omega
        rw [hsub_eq, hshift_all (Di - (2 ^ n - 1)) le_rfl (by omega), hc_bot]
      · intro r hr1 hr2
        have hr_plus : r = (r + 1) - 1 := by omega
        rw [hr_plus, hshift_all (r + 1) (by omega) (by omega)]
        exact hc_mid (r + 1) (by omega) (by omega)

/-- Exact degree after `(m + 1) * 2^n` steps of `S3` on `Q(n, m)` for `1 ≤ m < 2^n`. -/
theorem blockZero_natDegree {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < 2 ^ n) :
    (S3^[(m + 1) * 2 ^ n] (polyQ n m)).natDegree = (m - 1) * (2 ^ n + 1) := by
  by_cases hm_eq : m = 1
  · subst hm_eq
    have hn1 : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this; simp at hmn
    have h2 : (1 + 1) * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
    rw [h2, (S3_polyQ_one_exact hn1).1, natDegree_one]
    simp
  · have hm2 : 2 ≤ m := by omega
    have hN4 : 4 ≤ 2 ^ n := by
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have : n ≤ 1 := by omega
        have : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
        omega
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
      simpa using this
    obtain ⟨hdeg_m, hc_top_m, hc_bot_m, hc_mid_m⟩ := blockZero_induct hm2 hmn m hm1 le_rfl
    set tm := m * (2 ^ n - 1) + 2
    set Dm := m * (2 ^ n + 1) - m
    have hDm_eq : Dm = m * 2 ^ n := by
      simp only [Dm]; rw [mul_add, mul_one]; omega
    have htm_eq : tm = m * 2 ^ n - m + 2 := by
      simp only [tm]; rw [Nat.mul_sub, mul_one]
    have hmN_ge : 2 * 2 ^ n ≤ m * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hm2
    have hS3m_ne : S3^[tm] (polyQ n m) ≠ 0 := S3_iter_ne_zero_of_odd (polyQ_coeff_zero n m) _
    have hjump_m := S3_gap_jump_of_coeff (f := S3^[tm] (polyQ n m)) (D := Dm) (Δ := 2 ^ n - 1)
      hS3m_ne hdeg_m (by omega) (by rw [hDm_eq]; omega)
      (by rw [S3_iter_eq_trunc tm (polyQ n m), hdeg_m, coeff_trunc, ite_eq_left (by omega)]
          exact hc_bot_m)
      (fun r hr1 hr2 => by
        rw [S3_iter_eq_trunc tm (polyQ n m), hdeg_m, coeff_trunc, ite_eq_left (by omega)]
        exact hc_mid_m r hr1 hr2)
    set tm1 := tm + (2 ^ n - 1)
    have htm1_pow : tm1 = tm + 2 ^ n - 1 := by omega
    have htrunc_m1 : S3^[tm1] (polyQ n m) =
        trunc (m * 2 ^ n - 1) ((X + 1 : (ZMod 2)[X]) ^ tm1 * polyQ n m) := by
      change S3^[tm + (2 ^ n - 1)] (polyQ n m) = _
      rw [add_comm tm (2 ^ n - 1), Function.iterate_add_apply, hjump_m.2.2, hDm_eq,
        S3_iter_eq_trunc tm (polyQ n m), hdeg_m, hDm_eq,
        trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, add_comm (2 ^ n - 1) tm]
    have hmq_big : m * 2 ^ n < (m + 1) * (2 ^ n + 1) := by nlinarith
    have hc_top_m1 : ((X + 1 : (ZMod 2)[X]) ^ tm1 * polyQ n m).coeff (m * 2 ^ n - 1) = 1 := by
      rw [htm1_pow, ← hDm_eq,
        blockZero_shift_coeff_eq (by omega) (by rw [hDm_eq, htm_eq]; omega) (by rw [hDm_eq]; omega),
        hc_top_m]
    have hdeg_m1 : (S3^[tm1] (polyQ n m)).natDegree = m * 2 ^ n - 1 := by
      rw [htrunc_m1]
      exact natDegree_eq_of_trunc_coeff le_rfl hc_top_m1 (fun r hr1 hr2 => by omega)
    have hc_next_m1 : ((X + 1 : (ZMod 2)[X]) ^ tm1 * polyQ n m).coeff ((m * 2 ^ n - 1) - (m - 1)) = 1 := by
      have hidx : (m * 2 ^ n - 1) - (m - 1) = tm - 2 := by rw [htm_eq]; omega
      rw [hidx, htm1_pow, blockZero_shift_coeff_flip (by omega) (by rw [htm_eq]; omega)]
      have h0 : ((X + 1 : (ZMod 2)[X]) ^ tm * polyQ n m).coeff (tm - 1) = 0 := by
        apply hc_mid_m (tm - 1) <;> rw [hDm_eq, htm_eq] <;> omega
      rw [h0, zero_add]
    have hc_mid_m1 : ∀ r, (m * 2 ^ n - 1) - (m - 1) < r → r < m * 2 ^ n - 1 →
        ((X + 1 : (ZMod 2)[X]) ^ tm1 * polyQ n m).coeff r = 0 := by
      intro r hr1 hr2
      have hr_plus : r = (r + 1) - 1 := by omega
      rw [hr_plus, htm1_pow, blockZero_shift_coeff_eq (by omega)
        (by rw [htm_eq]; omega) (by omega)]
      exact hc_mid_m (r + 1) (by rw [hDm_eq]; omega) (by rw [hDm_eq]; omega)
    have hS3m1_ne : S3^[tm1] (polyQ n m) ≠ 0 := S3_iter_ne_zero_of_odd (polyQ_coeff_zero n m) _
    have hjump_final := S3_gap_jump_of_coeff (f := S3^[tm1] (polyQ n m))
      (D := m * 2 ^ n - 1) (Δ := m - 1) hS3m1_ne hdeg_m1 (by omega) (by omega)
      (by rw [S3_iter_eq_trunc tm1 (polyQ n m), hdeg_m1, coeff_trunc, ite_eq_left (by omega)]
          exact hc_next_m1)
      (fun r hr1 hr2 => by
        rw [S3_iter_eq_trunc tm1 (polyQ n m), hdeg_m1, coeff_trunc, ite_eq_left (by omega)]
        exact hc_mid_m1 r hr1 hr2)
    have htot : (m + 1) * 2 ^ n = (m - 1) + tm1 := by
      have : (m + 1) * 2 ^ n = m * 2 ^ n + 2 ^ n := by ring
      omega
    have htrunc_final : S3^[(m + 1) * 2 ^ n] (polyQ n m) =
        trunc (m * 2 ^ n - 2) ((X + 1 : (ZMod 2)[X]) ^ ((m + 1) * 2 ^ n) * polyQ n m) := by
      rw [htot, Function.iterate_add_apply, hjump_final.2.2,
        S3_iter_eq_trunc tm1 (polyQ n m), hdeg_m1,
        trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← htot]
      congr 1
    rw [htrunc_final]
    have htarget_eq : (m - 1) * (2 ^ n + 1) = (m - 1) * 2 ^ n + (m - 1) := by ring
    have hm1N : (m - 1) * 2 ^ n + 2 ^ n = m * 2 ^ n := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by omega)]
    rw [htarget_eq]
    apply natDegree_eq_of_trunc_coeff (by omega)
    · have hb0 := coeff_one_add_X_pow_mul_polyQ_block (n := n) (a := m + 1) (b := 0)
        (m := m) (B := m - 1) (r := m - 1) hmn (Nat.zero_le _) (by omega)
      simp only [add_zero, pow_zero, one_mul] at hb0
      rw [hb0, ite_eq_left (by omega)]
      have hblk2 : (if 1 ≤ m - 1 ∧ m - 1 - 1 ≤ m + 1 + m then
          (HBlock (m + 1) m (m - 1 - 1)).coeff (2 ^ n + (m - 1)) else 0) = 0 := by
        split_ifs with h
        · apply coeff_eq_zero_of_natDegree_lt
          have := HBlock_natDegree_le (m + 1) m (m - 1 - 1)
          omega
        · rfl
      rw [hblk2, add_zero, HBlock_coeff_self (m + 1) (by omega)]
    · intro r hr1 hr2
      set r' := r - (m - 1) * 2 ^ n
      have hr_decomp : r = (m - 1) * 2 ^ n + r' := by omega
      have hr'_lt : r' < 2 ^ n := by omega
      rw [hr_decomp]
      have hb0 := coeff_one_add_X_pow_mul_polyQ_block (n := n) (a := m + 1) (b := 0)
        (m := m) (B := m - 1) (r := r') hmn (Nat.zero_le _) hr'_lt
      simp only [add_zero, pow_zero, one_mul] at hb0
      rw [hb0]
      have h1 : (if m - 1 ≤ m + 1 + m then (HBlock (m + 1) m (m - 1)).coeff r' else 0) = 0 := by
        rw [ite_eq_left (by omega)]
        apply coeff_eq_zero_of_natDegree_lt
        rw [HBlock_natDegree_of_le (m + 1) (by omega)]
        omega
      have h2 : (if 1 ≤ m - 1 ∧ m - 1 - 1 ≤ m + 1 + m then
          (HBlock (m + 1) m (m - 1 - 1)).coeff (2 ^ n + r') else 0) = 0 := by
        split_ifs with h
        · apply coeff_eq_zero_of_natDegree_lt
          have := HBlock_natDegree_le (m + 1) m (m - 1 - 1)
          omega
        · rfl
      rw [h1, h2, add_zero]

/-! ### Corollaries: Top Drop and Half-Power Reduction -/

/-- **Top Drop Collapse**: For `1 ≤ k ≤ n`,
`S3^[2^(n + k)] (Q(n, 2^k - 1)) = Q(n, 2^k - 2)`. -/
theorem top_drop_collapse {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    S3^[2 ^ (n + k)] (polyQ n (2 ^ k - 1)) = polyQ n (2 ^ k - 2) := by
  have h2k : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    simpa using this
  have h2kn : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  have hm1 : 1 ≤ 2 ^ k - 1 := by omega
  have hmn : 2 ^ k - 1 < 2 ^ n := by omega
  have hsteps : (2 ^ k - 1 + 1) * 2 ^ n = 2 ^ (n + k) := by
    rw [Nat.sub_add_cancel (by omega), pow_add, mul_comm]
  have hdeg_lt : (polyQ n (2 ^ k - 1)).natDegree < 2 ^ (n + k) := by
    rw [polyQ_natDegree, Nat.sub_mul, one_mul, mul_add, mul_one, pow_add, mul_comm (2 ^ n)]
    have hmul_ge : 2 ^ n + 1 ≤ 2 ^ k * 2 ^ n := by nlinarith
    omega
  have hdeg_after : (S3^[2 ^ (n + k)] (polyQ n (2 ^ k - 1))).natDegree =
      (2 ^ k - 2) * (2 ^ n + 1) := by
    rw [← hsteps, blockZero_natDegree hm1 hmn, show 2 ^ k - 1 - 1 = 2 ^ k - 2 by omega]
  rw [S3_period_power_collapse hdeg_lt, hdeg_after]
  exact trunc_polyQ (by omega)

/-- **Half-Power Reduction (Orbit Level)**: For `2 ≤ k ≤ n`,
`S3^[(2^(k-1) + 1) * 2^n] (Q(n, 2^(k-1))) = S3^[2^n] (Q(n, 2^(k-1) - 1))`. -/
theorem half_power_orbit {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    S3^[(2 ^ (k - 1) + 1) * 2 ^ n] (polyQ n (2 ^ (k - 1))) =
      S3^[2 ^ n] (polyQ n (2 ^ (k - 1) - 1)) := by
  have hm2 : 2 ≤ 2 ^ (k - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hmn : 2 ^ (k - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  have hdeg_lhs : (S3^[(2 ^ (k - 1) + 1) * 2 ^ n] (polyQ n (2 ^ (k - 1)))).natDegree =
      (2 ^ (k - 1) - 1) * (2 ^ n + 1) :=
    blockZero_natDegree (by omega) hmn
  have hdeg_rhs : (S3^[2 ^ n] (polyQ n (2 ^ (k - 1) - 1))).natDegree =
      (2 ^ (k - 1) - 1) * (2 ^ n + 1) :=
    S3_polyQ_stay_N (by omega) (Nat.lt_succ_self _)
  rw [S3_iter_eq_trunc ((2 ^ (k - 1) + 1) * 2 ^ n) (polyQ n (2 ^ (k - 1))), hdeg_lhs,
    S3_iter_eq_trunc (2 ^ n) (polyQ n (2 ^ (k - 1) - 1)), hdeg_rhs]
  have hexp : (2 ^ (k - 1) + 1) * 2 ^ n = 2 ^ (n + (k - 1)) + 2 ^ n := by
    rw [add_mul, one_mul, pow_add, mul_comm (2 ^ n)]
  rw [hexp, pow_add, one_add_X_pow_two_pow]
  have hbound : (2 ^ (k - 1) - 1) * (2 ^ n + 1) < 2 ^ (n + (k - 1)) := by
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, pow_add, mul_comm (2 ^ n)]
    have hmul_ge : 2 ^ n + 1 ≤ 2 ^ (k - 1) * 2 ^ n := by nlinarith
    omega
  have hkill : trunc ((2 ^ (k - 1) - 1) * (2 ^ n + 1))
      ((X ^ (2 ^ (n + (k - 1))) + 1) * (X + 1) ^ (2 ^ n) * polyQ n (2 ^ (k - 1))) =
      trunc ((2 ^ (k - 1) - 1) * (2 ^ n + 1)) ((X + 1) ^ (2 ^ n) * polyQ n (2 ^ (k - 1))) := by
    ext r
    rw [coeff_trunc, coeff_trunc]
    split_ifs with hr
    · rw [add_mul, one_mul, add_mul, coeff_add, mul_assoc, coeff_X_pow_mul',
        ite_eq_right (by omega), zero_add]
    · rfl
  rw [mul_assoc, ← mul_assoc (X ^ (2 ^ (n + (k - 1))) + 1), hkill,
    ← trunc_mul_trunc ((2 ^ (k - 1) - 1) * (2 ^ n + 1)) ((X + 1) ^ (2 ^ n)) (polyQ n (2 ^ (k - 1))),
    trunc_polyQ (by omega)]

/-- **Half-Power Reduction (Stopping Time)**: For `2 ≤ k ≤ n`,
`stopTime S3 (Q(n, 2^(k-1))) = 2^(n + k - 1) + stopTime S3 (Q(n, 2^(k-1) - 1))`. -/
theorem half_power_reduction {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    stopTime S3 (polyQ n (2 ^ (k - 1))) =
      2 ^ (n + k - 1) + stopTime S3 (polyQ n (2 ^ (k - 1) - 1)) := by
  have hm2 : 2 ≤ 2 ^ (k - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have htarget_odd : (S3^[2 ^ n] (polyQ n (2 ^ (k - 1) - 1))).coeff 0 = 1 :=
    S3_iter_coeff_zero_of_odd (polyQ_coeff_zero n _) _
  have hdeg_target : (S3^[2 ^ n] (polyQ n (2 ^ (k - 1) - 1))).natDegree =
      (2 ^ (k - 1) - 1) * (2 ^ n + 1) :=
    S3_polyQ_stay_N (by omega) (Nat.lt_succ_self _)
  have htarget_pos : 0 < (S3^[2 ^ n] (polyQ n (2 ^ (k - 1) - 1))).natDegree := by
    rw [hdeg_target]
    exact Nat.mul_pos (by omega) (by positivity)
  have horb := half_power_orbit hk2 hkn
  have hmin1 : ∀ s < (2 ^ (k - 1) + 1) * 2 ^ n, S3^[s] (polyQ n (2 ^ (k - 1))) ≠ 1 := by
    intro s hs heq
    have hle := S3_iter_natDegree_antitone (le_of_lt hs) (polyQ n (2 ^ (k - 1)))
    rw [horb, heq, natDegree_one] at hle
    omega
  have hmin2 : ∀ s < 2 ^ n, S3^[s] (polyQ n (2 ^ (k - 1) - 1)) ≠ 1 := by
    intro s hs heq
    have hle := S3_iter_natDegree_antitone (le_of_lt hs) (polyQ n (2 ^ (k - 1) - 1))
    rw [heq, natDegree_one] at hle
    omega
  have h1 := (stopTime_iterate_add horb hmin1 (terminates_S3 htarget_odd)).2
  have h2 := (stopTime_iterate_add (k := 2 ^ n) rfl hmin2 (terminates_S3 htarget_odd)).2
  have hpow : 2 ^ (k - 1) * 2 ^ n = 2 ^ (n + k - 1) := by
    have heq : n + k - 1 = (k - 1) + n := by omega
    rw [heq, pow_add]
  have hsum : (2 ^ (k - 1) + 1) * 2 ^ n = 2 ^ (n + k - 1) + 2 ^ n := by
    rw [add_mul, one_mul, hpow]
  rw [h1, h2, hsum]
  omega

end PolyCollatz
