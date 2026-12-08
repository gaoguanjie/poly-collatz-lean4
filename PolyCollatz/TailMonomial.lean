import PolyCollatz.Basic
import PolyCollatz.Truncation
import PolyCollatz.LucasBlock

/-!
# Exact `S3` Trajectories for the 3- and 4-Monomial Tail Polynomials

This module proves the two standalone finite-monomial trajectory theorems used in Phase 2
(`b = d → N`) of `TailWindow`:

1. `three_monomial_trajectory` (`d = R`):
   For `r + 1 ≤ j`, `j + 2 ≤ k`, `k ≤ n`, with `N = 2^n, K = 2^k, J = 2^j, R = 2^r`,
   `(S3^[N - R] (X^(N - R + 1) + X^(K - 2*J + R) + 1)).natDegree = K - 2 * J`.

2. `four_monomial_trajectory` (`d > R`):
   For `1 ≤ r`, `r + 1 ≤ j`, `j + 2 ≤ k`, `k ≤ n`,
   let `G1 = X^(2*N - K + 2*J - 2*R + 2) + X^(N + 1) + X^(N - K + 2*J - 2*R + 1) + 1`.
   Then for all `t` with `N - 2 * R + 1 ≤ t ≤ N - R - 1`,
   `(S3^[t] G1).natDegree = N - 2 * R`.
-/

open Polynomial

namespace PolyCollatz

/-! ### Reusable Bitwise Submask Helpers -/

/-- Block-aligned submask equivalence: `(A₁ * 2^r + B₁) ⪯ (A₂ * 2^r + B₂)` iff `A₁ ⪯ A₂ ∧ B₁ ⪯ B₂`
whenever `B₁, B₂ < 2^r`. -/
lemma submask_block_mul_add {A₁ B₁ A₂ B₂ r : ℕ} (hB₁ : B₁ < 2 ^ r) (hB₂ : B₂ < 2 ^ r) :
    (A₁ * 2 ^ r + B₁) &&& (A₂ * 2 ^ r + B₂) = A₁ * 2 ^ r + B₁ ↔
      A₁ &&& A₂ = A₁ ∧ B₁ &&& B₂ = B₁ := by
  have hdiv : (A₁ * 2 ^ r + B₁) / 2 ^ r = A₁ := by
    rw [mul_comm A₁ (2 ^ r), Nat.mul_add_div (by positivity : 0 < 2 ^ r),
      Nat.div_eq_of_lt hB₁, add_zero]
  have hmod : (A₁ * 2 ^ r + B₁) % 2 ^ r = B₁ := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hB₁]
  rw [submask_block_iff hB₂, hdiv, hmod]

/-- Any submask `< 2^s` of `2^s` must equal `0`. -/
lemma eq_zero_of_lt_and_submask_two_pow {x s : ℕ} (hlt : x < 2 ^ s) (hx : x &&& 2 ^ s = x) :
    x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  cases hxi : x.testBit i with
  | false => rfl
  | true =>
    have hi := submask_iff_testBit.mp hx i hxi
    rw [Nat.testBit_two_pow] at hi
    simp only [decide_eq_true_eq] at hi
    have hge := Nat.ge_two_pow_of_testBit hxi
    rw [← hi] at hge
    omega

/-- If `M = 2^s` (`s ≥ 1`) divides `A`, then `u &&& (A + 1) = u` implies `u % 2^s ∈ {0, 1}`. -/
lemma submask_mul_two_pow_add_one_mod {u c s : ℕ} (hs : 1 ≤ s)
    (h : u &&& (c * 2 ^ s + 1) = u) :
    u % 2 ^ s = 0 ∨ u % 2 ^ s = 1 := by
  have h2s : 2 ≤ 2 ^ s := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    simpa using this
  have hblk := (submask_block_iff (u := u) (A := c) (B := 1) (r := s) (by omega)).mp h
  have hle := submask_le hblk.2
  omega

/-- If `2^s ∣ A`, `2^s ≤ A`, and `0 < x < 2^s`, then `(A - x) % 2^s = 2^s - x`. -/
lemma sub_mod_two_pow_of_dvd {A x s : ℕ} (hdvd : 2 ^ s ∣ A) (hx0 : 0 < x)
    (hxlt : x < 2 ^ s) (hA : 2 ^ s ≤ A) :
    (A - x) % 2 ^ s = 2 ^ s - x := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc1 : 1 ≤ c := by
    by_contra h0
    have : c = 0 := by omega
    subst this; simp at hA
  have hdecomp : 2 ^ s * c - x = (c - 1) * 2 ^ s + (2 ^ s - x) := by
    have : 2 ^ s * c = (c - 1) * 2 ^ s + 2 ^ s := by
      rw [Nat.sub_mul, one_mul, mul_comm, Nat.sub_add_cancel (by nlinarith)]
    omega
  rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Lowest-bit subtraction: if `s < t` and `2^t ∣ A`, then
`A + (2^t - 2^s) - 2^s ⪯ A + (2^t - 2^s)`. -/
lemma submask_sub_lowest_bit {A t s : ℕ} (hst : s < t) (hdvd : 2 ^ t ∣ A) :
    (A + (2 ^ t - 2 ^ s) - 2 ^ s) &&& (A + (2 ^ t - 2 ^ s)) = A + (2 ^ t - 2 ^ s) - 2 ^ s := by
  obtain ⟨c, rfl⟩ := hdvd
  have h2st : 2 * 2 ^ s ≤ 2 ^ t := by
    have : 2 ^ (s + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hst
    simpa [pow_succ'] using this
  have h1 : 2 ^ t * c + (2 ^ t - 2 ^ s) - 2 ^ s = c * 2 ^ t + (2 ^ t - 2 * 2 ^ s) := by
    rw [mul_comm]; omega
  have h2 : 2 ^ t * c + (2 ^ t - 2 ^ s) = c * 2 ^ t + (2 ^ t - 2 ^ s) := by rw [mul_comm]
  have hlt1 : 2 ^ t - 2 ^ s < 2 ^ t := by
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
  have hlt2 : 2 ^ t - 2 * 2 ^ s < 2 ^ t := by
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
  rw [h1, h2, submask_block_mul_add hlt2 hlt1]
  refine ⟨Nat.and_self c, ?_⟩
  rw [submask_two_pow_sub_two_pow (le_of_lt hst)]
  refine ⟨hlt2, ?_⟩
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_sub (Nat.pow_dvd_pow 2 (le_of_lt hst)) (dvd_mul_left (2 ^ s) 2))

/-- Submask of `(2^n - 2^k) + B` (`B < 2^k`) that is strictly less than `2^n - 2^k`
is at most `(2^n - 2 * 2^k) + B` (and forces `2^k < 2^n`). -/
lemma submask_lt_top_block_le {u n k B : ℕ} (hkn : k ≤ n) (hB : B < 2 ^ k)
    (hmask : u &&& ((2 ^ n - 2 ^ k) + B) = u) (hlt : u < 2 ^ n - 2 ^ k) :
    2 ^ k < 2 ^ n ∧ u ≤ (2 ^ n - 2 * 2 ^ k) + B := by
  have hkn_lt : 2 ^ k < 2 ^ n := by
    have hle : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
    omega
  refine ⟨hkn_lt, ?_⟩
  have hdecomp : 2 ^ n - 2 ^ k = (2 ^ (n - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hkn]
  rw [hdecomp, submask_block_iff hB] at hmask
  have hdiv_lt : u / 2 ^ k < 2 ^ (n - k) - 1 := by
    by_contra hge
    push Not at hge
    have hmul : (2 ^ (n - k) - 1) * 2 ^ k ≤ (u / 2 ^ k) * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) hge
    have hdm : u / 2 ^ k * 2 ^ k + u % 2 ^ k = u := by
      have := Nat.div_add_mod u (2 ^ k); rw [mul_comm] at this; exact this
    rw [← hdecomp] at hmul
    omega
  have hmod_le : u % 2 ^ k ≤ B := submask_le hmask.2
  have hdm : u / 2 ^ k * 2 ^ k + u % 2 ^ k = u := by
    have := Nat.div_add_mod u (2 ^ k); rw [mul_comm] at this; exact this
  have hmul_le : u / 2 ^ k * 2 ^ k ≤ 2 ^ n - 2 * 2 ^ k := by
    have hle1 : u / 2 ^ k ≤ 2 ^ (n - k) - 2 := by omega
    have hmul1 : u / 2 ^ k * 2 ^ k ≤ (2 ^ (n - k) - 2) * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) hle1
    have heq2 : (2 ^ (n - k) - 2) * 2 ^ k = 2 ^ n - 2 * 2 ^ k := by
      rw [Nat.sub_mul, ← pow_add, Nat.sub_add_cancel hkn]
    omega
  omega

/-- When `k < n` and `B < 2^k`, `(2^n - 2*2^k) + B ⪯ (2^n - 2^k) + B`. -/
lemma submask_second_top_block {n k B : ℕ} (hkn : k < n) (hB : B < 2 ^ k) :
    ((2 ^ n - 2 * 2 ^ k) + B) &&& ((2 ^ n - 2 ^ k) + B) = (2 ^ n - 2 * 2 ^ k) + B := by
  have hdecomp1 : 2 ^ n - 2 ^ k = (2 ^ (n - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hkn)]
  have hdecomp2 : 2 ^ n - 2 * 2 ^ k = (2 ^ (n - k) - 2) * 2 ^ k := by
    rw [Nat.sub_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hkn)]
  rw [hdecomp1, hdecomp2, submask_block_mul_add hB hB]
  refine ⟨?_, Nat.and_self B⟩
  rw [submask_two_pow_sub_one]
  have hpos : 2 ≤ 2 ^ (n - k) := by
    have : 2 ^ 1 ≤ 2 ^ (n - k) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  omega

/-- Shared submask lemma for Jump 1 → Jump 2:
For `t1 = (2^n - 2^k) + (2^(j+1) - 2^(r+1)) + 1` (with `r + 1 ≤ j`, `j + 2 ≤ k ≤ n`)
and `u ∈ [t1 - 2*2^r, t1 - 1]`, `u ⪯ t1` iff `u = t1 - 1` or `u = t1 - 2*2^r`. -/
lemma submask_jump1_iff {n k j r u : ℕ}
    (hrj : r + 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n)
    (hu1 : 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1 - 2 * 2 ^ r ≤ u)
    (hu2 : u ≤ 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r) :
    u &&& (2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1) = u ↔
      u = 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r ∨
      u = 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1 - 2 * 2 ^ r := by
  have hR1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  set A := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r with hA_def
  have hA_eq : A = (2 ^ n - 2 ^ k) + (2 ^ (j + 1) - 2 ^ (r + 1)) := by
    rw [hA_def, pow_succ', pow_succ']; omega
  have h2R_dvd : 2 ^ (r + 1) ∣ A := by
    rw [hA_eq]
    exact Nat.dvd_add
      (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega)))
      (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) (dvd_refl _))
  have hA_ge : 2 ^ (r + 1) ≤ A := by rw [pow_succ']; omega
  constructor
  · intro hmask
    by_contra hne
    have ⟨c, hc⟩ := h2R_dvd
    have hA1 : A + 1 = c * 2 ^ (r + 1) + 1 := by rw [hc, mul_comm]
    rw [hA1] at hmask
    have hmod := submask_mul_two_pow_add_one_mod (by omega) hmask
    have hx0 : 0 < A - u := by omega
    have hxlt : A - u < 2 ^ (r + 1) := by rw [pow_succ']; omega
    have hmod_val := sub_mod_two_pow_of_dvd h2R_dvd hx0 hxlt hA_ge
    have hu_eq : A - (A - u) = u := by omega
    rw [hu_eq] at hmod_val
    rw [pow_succ'] at hmod_val
    rcases hmod with h0 | h1
    · rw [pow_succ'] at h0; omega
    · rw [pow_succ'] at h1; omega
  · rintro (rfl | rfl)
    · have ⟨c, hc⟩ := h2R_dvd
      have hA0 : A = c * 2 ^ (r + 1) + 0 := by rw [add_zero, hc, mul_comm]
      have hA1 : A + 1 = c * 2 ^ (r + 1) + 1 := by rw [hc, mul_comm]
      rw [hA1, hA0, submask_block_mul_add (by positivity) (by rw [pow_succ']; omega)]
      exact ⟨Nat.and_self c, Nat.zero_and 1⟩
    · have hNK_dvd : 2 ^ (j + 1) ∣ 2 ^ n - 2 ^ k :=
        Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
      have hsub_low := submask_sub_lowest_bit (A := 2 ^ n - 2 ^ k) (t := j + 1) (s := r + 1)
        (by omega) hNK_dvd
      rw [← hA_eq, pow_succ'] at hsub_low
      have heven : 2 ∣ A := dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ r + 1 by omega)) h2R_dvd
      obtain ⟨q, hq⟩ := heven
      have hA1 : A + 1 = q * 2 ^ 1 + 1 := by rw [pow_one, hq, mul_comm]
      have hA_sub : A + 1 - 2 * 2 ^ r = (q - 2 ^ r) * 2 ^ 1 + 1 := by
        have : 2 ^ r ≤ q := by omega
        rw [pow_one, Nat.sub_mul]; omega
      have hA0 : A = q * 2 ^ 1 + 0 := by rw [pow_one, add_zero, hq, mul_comm]
      have hA_sub0 : A - 2 * 2 ^ r = (q - 2 ^ r) * 2 ^ 1 + 0 := by
        have : 2 ^ r ≤ q := by omega
        rw [pow_one, add_zero, Nat.sub_mul]; omega
      rw [hA_sub0, hA0, submask_block_mul_add (r := 1) (by decide) (by decide)] at hsub_low
      rw [hA_sub, hA1, submask_block_mul_add (r := 1) (by decide) (by decide)]
      exact ⟨hsub_low.1, rfl⟩

/-- Shared submask lemma for Jump 2 → Jump 3:
For `t2 = (2^n - 2^k) + 2^(j+1)` (with `j + 2 ≤ k ≤ n`) and
`2^n - 2*2^k + 2^(j+1) < u < t2`, `u ⪯ t2` iff `u = 2^n - 2^k`. -/
lemma submask_jump2_iff {n k j u : ℕ}
    (hjk : j + 2 ≤ k) (hkn : k ≤ n)
    (hu1 : 2 ^ n - 2 ^ k < u + 2 ^ k - 2 * 2 ^ j)
    (hu2 : u < 2 ^ n - 2 ^ k + 2 * 2 ^ j) :
    u &&& (2 ^ n - 2 ^ k + 2 * 2 ^ j) = u ↔ u = 2 ^ n - 2 ^ k := by
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  have hdecomp : 2 ^ n - 2 ^ k = (2 ^ (n - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hkn]
  constructor
  · intro hmask
    by_contra hne
    by_cases hlt : u < 2 ^ n - 2 ^ k
    · have hk_lt_n : k < n := by
        by_contra h
        have : k = n := by omega
        subst this; omega
      have h2K : 2 * 2 ^ k ≤ 2 ^ n := by
        have : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk_lt_n
        simpa [pow_succ'] using this
      have hbound := submask_lt_top_block_le (n := n) (k := k) (B := 2 * 2 ^ j) hkn
        (by omega) hmask hlt
      omega
    · have hmask' : u &&& ((2 ^ (n - k) - 1) * 2 ^ k + 2 * 2 ^ j) = u := by
        rwa [← hdecomp]
      have hmask_blk := (submask_block_iff (r := k) (by omega)).mp hmask'
      have hNK_dvd : 2 ^ k ∣ 2 ^ n - 2 ^ k :=
        Nat.dvd_sub (Nat.pow_dvd_pow 2 hkn) (dvd_refl _)
      obtain ⟨c, hc⟩ := hNK_dvd
      have hsplit : u = c * 2 ^ k + (u - (2 ^ n - 2 ^ k)) := by rw [mul_comm, ← hc]; omega
      have hmod : u % 2 ^ k = u - (2 ^ n - 2 ^ k) := by
        conv_lhs => rw [hsplit]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hmod_sub : (u - (2 ^ n - 2 ^ k)) &&& (2 ^ (j + 1)) = u - (2 ^ n - 2 ^ k) := by
        rw [pow_succ', ← hmod]; exact hmask_blk.2
      have h0 := eq_zero_of_lt_and_submask_two_pow (s := j + 1) (by rw [pow_succ']; omega) hmod_sub
      omega
  · rintro rfl
    have h0 : 2 ^ n - 2 ^ k = (2 ^ (n - k) - 1) * 2 ^ k + 0 := by rw [add_zero, hdecomp]
    conv_lhs => rhs; rw [hdecomp]
    conv_lhs => lhs; rw [h0]
    conv_rhs => rw [h0]
    rw [submask_block_mul_add (r := k) (by positivity) (by omega)]
    exact ⟨Nat.and_self _, Nat.zero_and _⟩

/-- Shared submask lemma for `(2^n - 2^(j+1)) + 2^s` (`s ≤ j`, `j + 2 ≤ n`):
for `2^n - 2*2^(j+1) + 2^s < v < 2^n - 2^(j+1) + 2^s`, `v ⪯ (2^n - 2^(j+1)) + 2^s` iff
`v = 2^n - 2^(j+1)`. -/
lemma submask_top_2J_iff {n j s v : ℕ}
    (hsj : s ≤ j) (hjn : j + 2 ≤ n)
    (hv1 : 2 ^ n - 4 * 2 ^ j + 2 ^ s < v)
    (hv2 : v < 2 ^ n - 2 * 2 ^ j + 2 ^ s) :
    v &&& (2 ^ n - 2 * 2 ^ j + 2 ^ s) = v ↔ v = 2 ^ n - 2 * 2 ^ j := by
  have h2J : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
  have h4JN : 4 * 2 ^ j ≤ 2 ^ n := by
    have : 2 ^ (j + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hjn
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hs_le : 2 ^ s ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hsj
  have hdecomp : 2 ^ n - 2 * 2 ^ j = (2 ^ (n - (j + 1)) - 1) * 2 ^ (j + 1) := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (by omega), h2J]
  constructor
  · intro hmask
    by_contra hne
    by_cases hlt : v < 2 ^ n - 2 * 2 ^ j
    · have hbound := submask_lt_top_block_le (n := n) (k := j + 1) (B := 2 ^ s) (by omega)
        (by rw [h2J]; omega) (by rw [h2J]; exact hmask) (by rw [h2J]; exact hlt)
      rw [h2J] at hbound
      omega
    · have hmask' : v &&& ((2 ^ (n - (j + 1)) - 1) * 2 ^ (j + 1) + 2 ^ s) = v := by
        rwa [← hdecomp]
      have hmask_blk := (submask_block_iff (r := j + 1) (by rw [h2J]; omega)).mp hmask'
      have hdvd : 2 ^ (j + 1) ∣ 2 ^ n - 2 * 2 ^ j := by
        rw [← h2J]; exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) (dvd_refl _)
      obtain ⟨c, hc⟩ := hdvd
      have hsplit : v = c * 2 ^ (j + 1) + (v - (2 ^ n - 2 * 2 ^ j)) := by
        rw [mul_comm, ← hc]; omega
      have hmod : v % 2 ^ (j + 1) = v - (2 ^ n - 2 * 2 ^ j) := by
        conv_lhs => rw [hsplit]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [h2J]; omega)]
      have hmod_sub : (v - (2 ^ n - 2 * 2 ^ j)) &&& 2 ^ s = v - (2 ^ n - 2 * 2 ^ j) := by
        rw [← hmod]; exact hmask_blk.2
      have h0 := eq_zero_of_lt_and_submask_two_pow (s := s) (by omega) hmod_sub
      omega
  · rintro rfl
    have h0 : 2 ^ n - 2 * 2 ^ j = (2 ^ (n - (j + 1)) - 1) * 2 ^ (j + 1) + 0 := by
      rw [add_zero, hdecomp]
    conv_lhs => rhs; rw [hdecomp]
    conv_lhs => lhs; rw [h0]
    conv_rhs => rw [h0]
    rw [submask_block_mul_add (r := j + 1) (by positivity) (by rw [h2J]; omega)]
    exact ⟨Nat.and_self _, Nat.zero_and _⟩

/-- Helper: once degree drops strictly below `e1`, `X^e1` drops out of `trunc D ((X+1)^t * (X^e1 + H))`. -/
lemma trunc_mul_add_X_pow_of_lt {D t e1 : ℕ} {H : (ZMod 2)[X]} (hD : D < e1) :
    trunc D ((X + 1 : (ZMod 2)[X]) ^ t * (X ^ e1 + H)) =
      trunc D ((X + 1 : (ZMod 2)[X]) ^ t * H) := by
  rw [mul_add, trunc_add]
  have h0 : trunc D ((X + 1 : (ZMod 2)[X]) ^ t * X ^ e1) = 0 := by
    ext v
    rw [coeff_trunc, coeff_zero]
    split_ifs with hv
    · rw [mul_comm, coeff_X_pow_mul', ite_eq_right (by omega)]
    · rfl
  rw [h0, zero_add]

/-! ### Part 1: 3-Monomial Trajectory (`d = R`) — Modularized by Jump -/

lemma G0_jump1_to_jump3 {n k j r : ℕ}
    (hrj : r + 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n) :
    let G0 : (ZMod 2)[X] := X ^ (2 ^ n - 2 ^ r + 1) + X ^ (2 ^ k - 2 * 2 ^ j + 2 ^ r) + 1
    let H0 : (ZMod 2)[X] := X ^ (2 ^ k - 2 * 2 ^ j + 2 ^ r) + 1
    S3^[2 ^ n - 2 * 2 ^ j + 2 ^ r] G0 =
      trunc (2 ^ n - 2 * 2 ^ j + 2 ^ r - 1)
        ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ j + 2 ^ r) * H0) := by
  have hR1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  dsimp only
  set e1 := 2 ^ n - 2 ^ r + 1
  set e2 := 2 ^ k - 2 * 2 ^ j + 2 ^ r
  set H0 : (ZMod 2)[X] := X ^ e2 + 1
  set G0 : (ZMod 2)[X] := X ^ e1 + H0
  have hG0_assoc : X ^ e1 + X ^ e2 + 1 = G0 := by simp [G0, H0, add_assoc]
  rw [hG0_assoc]
  have hH0_deg : H0.natDegree = e2 := by
    unfold H0
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow e2
    · rw [natDegree_one, natDegree_X_pow]; omega
  have hH0_ne : H0 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hH0_deg; omega
  -- Jump 1: `t = 0 → t1 = 2^n - 2^k + 2*2^j - 2*2^r + 1`.
  set t1 := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
  have hj1 := S3_gap_drop (D := e1) hH0_ne (by rw [hH0_deg]; omega)
  have ht1_eq : e1 - H0.natDegree = t1 := by rw [hH0_deg]; omega
  rw [ht1_eq] at hj1
  have hS_t1 : S3^[t1] G0 = trunc (2 ^ n - 2 ^ r) ((X + 1 : (ZMod 2)[X]) ^ t1 * H0) := by
    rw [hj1.2, show e1 - 1 = 2 ^ n - 2 ^ r by omega]
    exact trunc_mul_add_X_pow_of_lt (by omega)
  have hc_t1 : ∀ v, 2 ^ n - 3 * 2 ^ r + 1 ≤ v → v ≤ 2 ^ n - 2 ^ r →
      ((X + 1 : (ZMod 2)[X]) ^ t1 * H0).coeff v =
        if v = 2 ^ n - 2 ^ r ∨ v = 2 ^ n - 3 * 2 ^ r + 1 then 1 else 0 := by
    intro v hv1 hv2
    unfold H0
    rw [mul_add, mul_one, coeff_add]
    have h1_0 : ((X + 1 : (ZMod 2)[X]) ^ t1).coeff v = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow, natDegree_X_add_one, mul_one]; omega
    rw [h1_0, add_zero, mul_comm, coeff_X_pow_mul', ite_eq_left (by omega), coeff_one_add_X_pow]
    have hiff := submask_jump1_iff hrj hjk hkn (u := v - e2) (by omega) (by omega)
    have hiff_v : (v - e2) &&& t1 = v - e2 ↔
        v = 2 ^ n - 2 ^ r ∨ v = 2 ^ n - 3 * 2 ^ r + 1 := by
      rw [show t1 = 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1 from rfl, hiff]
      omega
    by_cases hp : v = 2 ^ n - 2 ^ r ∨ v = 2 ^ n - 3 * 2 ^ r + 1
    · rw [ite_eq_left (hiff_v.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp (hiff_v.mp h)), ite_eq_right hp]
  have hdeg_t1 : (S3^[t1] G0).natDegree = 2 ^ n - 2 ^ r := by
    rw [hS_t1]
    exact natDegree_eq_of_trunc_coeff le_rfl
      (by rw [hc_t1 _ (by omega) le_rfl, ite_eq_left (Or.inl rfl)])
      (fun v hv1 hv2 => by omega)
  -- Jump 2: `t1 → t2 = 2^n - 2^k + 2*2^j`.
  set t2 := 2 ^ n - 2 ^ k + 2 * 2 ^ j
  have hS_t1_ne : S3^[t1] G0 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg_t1; omega
  have hj2 := S3_gap_jump_of_coeff (f := S3^[t1] G0) (D := 2 ^ n - 2 ^ r) (Δ := 2 * 2 ^ r - 1)
    hS_t1_ne hdeg_t1 (by omega) (by omega)
    (by
      rw [hS_t1, coeff_trunc, ite_eq_left (by omega),
        show 2 ^ n - 2 ^ r - (2 * 2 ^ r - 1) = 2 ^ n - 3 * 2 ^ r + 1 by omega,
        hc_t1 _ le_rfl (by omega), ite_eq_left (Or.inr rfl)])
    (fun v hv1 hv2 => by
      rw [hS_t1, coeff_trunc, ite_eq_left (by omega),
        hc_t1 v (by omega) (by omega), ite_eq_right (by omega)])
  have ht2_sum : t2 = (2 * 2 ^ r - 1) + t1 := by omega
  have hS_t2 : S3^[t2] G0 = trunc (2 ^ n - 2 ^ r - 1) ((X + 1 : (ZMod 2)[X]) ^ t2 * H0) := by
    rw [ht2_sum, Function.iterate_add_apply, hj2.2.2,
      S3_iter_eq_trunc t1 G0, hdeg_t1,
      trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← ht2_sum]
    exact trunc_mul_add_X_pow_of_lt (by omega)
  have hc_t2 : ∀ v, t2 ≤ v → v ≤ 2 ^ n - 2 ^ r - 1 →
      ((X + 1 : (ZMod 2)[X]) ^ t2 * H0).coeff v =
        if v = 2 ^ n - 2 * 2 ^ j + 2 ^ r ∨ v = t2 then 1 else 0 := by
    intro v hv1 hv2
    unfold H0
    rw [mul_add, mul_one, coeff_add, mul_comm, coeff_X_pow_mul']
    have h1_val : ((X + 1 : (ZMod 2)[X]) ^ t2).coeff v = if v = t2 then 1 else 0 := by
      by_cases hvt : v = t2
      · rw [hvt, ite_eq_left rfl, coeff_one_add_X_pow, Nat.and_self, ite_eq_left rfl]
      · rw [ite_eq_right hvt]
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_pow, natDegree_X_add_one, mul_one]; omega
    have h2_val : (if e2 ≤ v then ((X + 1 : (ZMod 2)[X]) ^ t2).coeff (v - e2) else 0) =
        if v = 2 ^ n - 2 * 2 ^ j + 2 ^ r then 1 else 0 := by
      by_cases he2v : e2 ≤ v
      · rw [ite_eq_left he2v, coeff_one_add_X_pow]
        have hiff := submask_jump2_iff hjk hkn (u := v - e2) (by omega) (by omega)
        have hiff_v : (v - e2) &&& t2 = v - e2 ↔ v = 2 ^ n - 2 * 2 ^ j + 2 ^ r := by
          rw [show t2 = 2 ^ n - 2 ^ k + 2 * 2 ^ j from rfl, hiff]; omega
        by_cases hp : v = 2 ^ n - 2 * 2 ^ j + 2 ^ r
        · rw [ite_eq_left (hiff_v.mpr hp), ite_eq_left hp]
        · rw [ite_eq_right (fun h => hp (hiff_v.mp h)), ite_eq_right hp]
      · rw [ite_eq_right he2v, ite_eq_right (by omega)]
    rw [h1_val, h2_val]
    have hne : 2 ^ n - 2 * 2 ^ j + 2 ^ r ≠ t2 := by omega
    by_cases h1 : v = 2 ^ n - 2 * 2 ^ j + 2 ^ r
    · rw [h1, ite_eq_left rfl, ite_eq_right hne, ite_eq_left (Or.inl rfl), add_zero]
    · by_cases h2 : v = t2
      · rw [h2, ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_left (Or.inr rfl), zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), add_zero]
  have hdeg_t2 : (S3^[t2] G0).natDegree = 2 ^ n - 2 * 2 ^ j + 2 ^ r := by
    rw [hS_t2]
    exact natDegree_eq_of_trunc_coeff (by omega)
      (by rw [hc_t2 _ (by omega) (by omega), ite_eq_left (Or.inl rfl)])
      (fun v hv1 hv2 => by rw [hc_t2 v (by omega) hv2, ite_eq_right (by omega)])
  -- Jump 3: `t2 → t3 = 2^n - 2*2^j + 2^r`.
  set t3 := 2 ^ n - 2 * 2 ^ j + 2 ^ r
  have hS_t2_ne : S3^[t2] G0 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg_t2; omega
  have hj3 := S3_gap_jump_of_coeff (f := S3^[t2] G0)
    (D := 2 ^ n - 2 * 2 ^ j + 2 ^ r) (Δ := 2 ^ k - 4 * 2 ^ j + 2 ^ r)
    hS_t2_ne hdeg_t2 (by omega) (by omega)
    (by
      rw [hS_t2, coeff_trunc, ite_eq_left (by omega),
        show 2 ^ n - 2 * 2 ^ j + 2 ^ r - (2 ^ k - 4 * 2 ^ j + 2 ^ r) = t2 by omega,
        hc_t2 t2 le_rfl (by omega), ite_eq_left (Or.inr rfl)])
    (fun v hv1 hv2 => by
      rw [hS_t2, coeff_trunc, ite_eq_left (by omega),
        hc_t2 v (by omega) (by omega), ite_eq_right (by omega)])
  have ht3_sum : t3 = (2 ^ k - 4 * 2 ^ j + 2 ^ r) + t2 := by omega
  rw [ht3_sum, Function.iterate_add_apply, hj3.2.2,
    S3_iter_eq_trunc t2 G0, hdeg_t2,
    trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← ht3_sum]
  exact trunc_mul_add_X_pow_of_lt (by omega)

/-- **3-Monomial Trajectory (`d = R`)**:
`(S3^[2^n - 2^r] (X^(2^n - 2^r + 1) + X^(2^k - 2*2^j + 2^r) + 1)).natDegree = 2^k - 2*2^j`. -/
theorem three_monomial_trajectory {n k j r : ℕ}
    (hrj : r + 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n) :
    (S3^[2 ^ n - 2 ^ r]
      ((X : (ZMod 2)[X]) ^ (2 ^ n - 2 ^ r + 1) + X ^ (2 ^ k - 2 * 2 ^ j + 2 ^ r) + 1)).natDegree =
    2 ^ k - 2 * 2 ^ j := by
  have hR1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  set e1 := 2 ^ n - 2 ^ r + 1
  set e2 := 2 ^ k - 2 * 2 ^ j + 2 ^ r
  set t3 := 2 ^ n - 2 * 2 ^ j + 2 ^ r
  set H0 : (ZMod 2)[X] := X ^ e2 + 1
  set G0 : (ZMod 2)[X] := X ^ e1 + X ^ e2 + 1
  have hS_t3 : S3^[t3] G0 = trunc (t3 - 1) ((X + 1 : (ZMod 2)[X]) ^ t3 * H0) :=
    G0_jump1_to_jump3 hrj hjk hkn
  have hc_t3_one : ∀ v, 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r ≤ v → v ≤ t3 - 1 →
      ((X + 1 : (ZMod 2)[X]) ^ t3).coeff v = if v = 2 ^ n - 2 * 2 ^ j then 1 else 0 := by
    intro v hv1 hv2
    rw [coeff_one_add_X_pow]
    have hiff := submask_top_2J_iff (n := n) (j := j) (s := r) (v := v)
      (by omega) (by omega) (by omega) (by omega)
    by_cases hp : v = 2 ^ n - 2 * 2 ^ j
    · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
  by_cases hKN_eq : 2 ^ k = 2 ^ n
  · -- Case `K = N`: stay constant from `t3` to `2^n - 2^r`!
    have hc_t3 : ∀ v, 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r ≤ v → v ≤ t3 - 1 →
        ((X + 1 : (ZMod 2)[X]) ^ t3 * H0).coeff v = if v = 2 ^ n - 2 * 2 ^ j then 1 else 0 := by
      intro v hv1 hv2
      unfold H0
      rw [mul_add, mul_one, coeff_add, mul_comm, coeff_X_pow_mul',
        ite_eq_right (by omega), zero_add]
      exact hc_t3_one v hv1 hv2
    have hdeg_t3 : (S3^[t3] G0).natDegree = 2 ^ n - 2 * 2 ^ j := by
      rw [hS_t3]
      exact natDegree_eq_of_trunc_coeff (by omega)
        (by rw [hc_t3 _ (by omega) (by omega), ite_eq_left rfl])
        (fun v hv1 hv2 => by rw [hc_t3 v (by omega) hv2, ite_eq_right (by omega)])
    have hstay := S3_gap_stay_of_coeff (f := S3^[t3] G0)
      (D := 2 ^ n - 2 * 2 ^ j) (Δ := 2 * 2 ^ j - 2 * 2 ^ r + 1)
      (by intro h0; rw [h0, natDegree_zero] at hdeg_t3; omega) hdeg_t3 (by omega)
      (fun v hv1 hv2 => by
        rw [hS_t3, coeff_trunc, ite_eq_left (by omega),
          hc_t3 v (by omega) (by omega), ite_eq_right (by omega)])
      (2 * 2 ^ j - 2 * 2 ^ r) (by omega)
    have hsum : 2 ^ n - 2 ^ r = (2 * 2 ^ j - 2 * 2 ^ r) + t3 := by omega
    rw [hsum, Function.iterate_add_apply, hstay, hKN_eq]
  · -- Case `K < N`: one final jump of `2*2^j - 2*2^r` to `2^n - 2^r`, then geometric series!
    have hk_lt_n : k < n := by
      by_contra h
      have : k = n := by omega
      subst this; exact hKN_eq rfl
    have h2K_le : 2 * 2 ^ k ≤ 2 ^ n := by
      have : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk_lt_n
      simpa [pow_succ'] using this
    have ht3_split : t3 = (2 ^ n - 2 ^ k) + e2 := by omega
    have hc_t3 : ∀ v, 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r ≤ v → v ≤ t3 - 1 →
        ((X + 1 : (ZMod 2)[X]) ^ t3 * H0).coeff v =
          if v = 2 ^ n - 2 * 2 ^ j ∨ v = 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r then 1 else 0 := by
      intro v hv1 hv2
      unfold H0
      rw [mul_add, mul_one, coeff_add, hc_t3_one v hv1 hv2, mul_comm, coeff_X_pow_mul']
      have hterm2 : (if e2 ≤ v then ((X + 1 : (ZMod 2)[X]) ^ t3).coeff (v - e2) else 0) =
          if v = 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r then 1 else 0 := by
        by_cases he2v : e2 ≤ v
        · rw [ite_eq_left he2v, coeff_one_add_X_pow]
          by_cases hv_bot : v = 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r
          · rw [hv_bot, ite_eq_left rfl,
              show 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r - e2 = (2 ^ n - 2 * 2 ^ k) + e2 by omega,
              ht3_split, ite_eq_left (submask_second_top_block hk_lt_n (by omega))]
          · rw [ite_eq_right hv_bot, ite_eq_right]
            intro hmask
            rw [ht3_split] at hmask
            have hbound := submask_lt_top_block_le (n := n) (k := k) (B := e2)
              hkn (by omega) hmask (by omega)
            omega
        · rw [ite_eq_right he2v, ite_eq_right (by omega)]
      rw [hterm2]
      have hne : 2 ^ n - 2 * 2 ^ j ≠ 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r := by omega
      by_cases h1 : v = 2 ^ n - 2 * 2 ^ j
      · rw [h1, ite_eq_right hne, ite_eq_left rfl, ite_eq_left (Or.inl rfl), zero_add]
      · by_cases h2 : v = 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r
        · rw [h2, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left (Or.inr rfl), add_zero]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), add_zero]
    have hdeg_t3 : (S3^[t3] G0).natDegree = 2 ^ n - 2 * 2 ^ j := by
      rw [hS_t3]
      exact natDegree_eq_of_trunc_coeff (by omega)
        (by rw [hc_t3 _ (by omega) (by omega), ite_eq_left (Or.inl rfl)])
        (fun v hv1 hv2 => by rw [hc_t3 v (by omega) hv2, ite_eq_right (by omega)])
    have hS_t3_ne : S3^[t3] G0 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg_t3; omega
    have hj4 := S3_gap_jump_of_coeff (f := S3^[t3] G0)
      (D := 2 ^ n - 2 * 2 ^ j) (Δ := 2 * 2 ^ j - 2 * 2 ^ r)
      hS_t3_ne hdeg_t3 (by omega) (by omega)
      (by
        rw [hS_t3, coeff_trunc, ite_eq_left (by omega),
          show 2 ^ n - 2 * 2 ^ j - (2 * 2 ^ j - 2 * 2 ^ r) = 2 ^ n - 4 * 2 ^ j + 2 * 2 ^ r by omega,
          hc_t3 _ le_rfl (by omega), ite_eq_left (Or.inr rfl)])
      (fun v hv1 hv2 => by
        rw [hS_t3, coeff_trunc, ite_eq_left (by omega),
          hc_t3 v (by omega) (by omega), ite_eq_right (by omega)])
    have htot : 2 ^ n - 2 ^ r = (2 * 2 ^ j - 2 * 2 ^ r) + t3 := by omega
    have hS_final : S3^[2 ^ n - 2 ^ r] G0 =
        trunc (2 ^ n - 2 * 2 ^ j - 1) ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 ^ r) * H0) := by
      rw [htot, Function.iterate_add_apply, hj4.2.2,
        S3_iter_eq_trunc t3 G0, hdeg_t3,
        trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← htot]
      have hG0_assoc : G0 = X ^ e1 + H0 := by simp [G0, H0, add_assoc]
      rw [hG0_assoc]
      exact trunc_mul_add_X_pow_of_lt (by omega)
    set c := (2 ^ k - 2 * 2 ^ j) / 2 ^ r + 1
    have hR_dvd : 2 ^ r ∣ 2 ^ k - 2 * 2 ^ j := by
      have h1 : 2 ^ r ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      have h2 : 2 ^ r ∣ 2 ^ (j + 1) := Nat.pow_dvd_pow 2 (by omega)
      rw [pow_succ'] at h2
      exact Nat.dvd_sub h1 h2
    have hcR : c * 2 ^ r = e2 := by
      have hdiv : (2 ^ k - 2 * 2 ^ j) / 2 ^ r * 2 ^ r = 2 ^ k - 2 * 2 ^ j :=
        Nat.div_mul_cancel hR_dvd
      simp only [c, add_mul, one_mul, hdiv, e2]
    have hgeom : (X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 ^ r) * H0 =
        (1 + X ^ (2 ^ n)) * (∑ i ∈ Finset.range c, (X : (ZMod 2)[X]) ^ (i * 2 ^ r)) := by
      unfold H0
      rw [add_comm (X ^ e2) 1, ← hcR]
      exact one_add_X_pow_sub_mul_geom (by omega)
    rw [hS_final, hgeom]
    set S : (ZMod 2)[X] := ∑ i ∈ Finset.range c, (X : (ZMod 2)[X]) ^ (i * 2 ^ r)
    have hS_deg : S.natDegree = 2 ^ k - 2 * 2 ^ j := by
      have hc1 : c - 1 = (2 ^ k - 2 * 2 ^ j) / 2 ^ r := Nat.add_sub_cancel _ 1
      have hc1_lt : c - 1 < c := by simp only [c]; omega
      have htop_idx : (c - 1) * 2 ^ r = 2 ^ k - 2 * 2 ^ j := by
        rw [hc1, Nat.div_mul_cancel hR_dvd]
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro v hv
        rw [coeff_finset_sum_poly]
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [coeff_X_pow, ite_eq_right]
        have hi_le : i * 2 ^ r ≤ (c - 1) * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) (by omega)
        omega
      · apply le_natDegree_of_ne_zero
        rw [coeff_finset_sum_poly, Finset.sum_eq_single (c - 1)]
        · rw [coeff_X_pow, ite_eq_left htop_idx.symm]; exact one_ne_zero
        · intro i _ hne
          rw [coeff_X_pow, ite_eq_right]
          intro heq
          exact hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 ^ r) (by omega))
        · intro hnot; exact absurd (Finset.mem_range.mpr hc1_lt) hnot
    have htrunc_eq : trunc (2 ^ n - 2 * 2 ^ j - 1) ((1 + X ^ (2 ^ n)) * S) = S := by
      rw [add_mul, one_mul, trunc_add,
        trunc_eq_self_of_natDegree_le (by rw [hS_deg]; omega)]
      have h2 : trunc (2 ^ n - 2 * 2 ^ j - 1) (X ^ (2 ^ n) * S) = 0 := by
        ext v; rw [coeff_trunc, coeff_zero]
        split_ifs with hv
        · rw [coeff_X_pow_mul', ite_eq_right (by omega)]
        · rfl
      rw [h2, add_zero]
    rw [htrunc_eq, hS_deg]

/-! ### Part 2: 4-Monomial Trajectory (`d > R`) — Modularized by Jump -/

lemma G1_jump1_to_jump3 {n k j r : ℕ}
    (hr1 : 1 ≤ r) (hrj : r + 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n) :
    let e1 := 2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2
    let e2 := 2 ^ n + 1
    let e3 := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
    let H1 : (ZMod 2)[X] := X ^ e2 + X ^ e3 + 1
    let G1 : (ZMod 2)[X] := X ^ e1 + H1
    S3^[2 ^ n - 2 * 2 ^ j + 2 * 2 ^ r] G1 =
      trunc (2 * 2 ^ n - 2 ^ k) ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ j + 2 * 2 ^ r) * H1) := by
  have hR2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
    simpa using this
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  dsimp only
  set e1 := 2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2
  set e2 := 2 ^ n + 1
  set e3 := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
  set H1 : (ZMod 2)[X] := X ^ e2 + X ^ e3 + 1
  set G1 : (ZMod 2)[X] := X ^ e1 + H1
  have hH1_deg : H1.natDegree = e2 := by
    unfold H1
    have hlow : ((X : (ZMod 2)[X]) ^ e3 + 1).natDegree < e2 := by
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      have h1 : ((X : (ZMod 2)[X]) ^ e3).natDegree = e3 := natDegree_X_pow e3
      rw [h1, natDegree_one]
      exact max_lt (by omega) (by omega)
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by simpa using hlow), natDegree_X_pow]
  have hH1_ne : H1 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hH1_deg; omega
  -- Jump 1: `t = 0 → t1 = e3`.
  set t1 := e3
  set D1 := 2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
  have hj1 := S3_gap_drop (D := e1) hH1_ne (by rw [hH1_deg]; omega)
  have ht1_eq : e1 - H1.natDegree = t1 := by rw [hH1_deg]; omega
  rw [ht1_eq] at hj1
  have hS_t1 : S3^[t1] G1 = trunc D1 ((X + 1 : (ZMod 2)[X]) ^ t1 * H1) := by
    rw [hj1.2, show e1 - 1 = D1 by omega]
    exact trunc_mul_add_X_pow_of_lt (by omega)
  have hc_t1 : ∀ v, D1 - (2 * 2 ^ r - 1) ≤ v → v ≤ D1 →
      ((X + 1 : (ZMod 2)[X]) ^ t1 * H1).coeff v =
        if v = D1 ∨ v = D1 - (2 * 2 ^ r - 1) then 1 else 0 := by
    intro v hv1 hv2
    unfold H1
    rw [mul_add, mul_add, mul_one, coeff_add, coeff_add]
    have hlow1 : ((X + 1 : (ZMod 2)[X]) ^ t1 * X ^ e3).coeff v = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have := natDegree_mul_le (p := (X + 1 : (ZMod 2)[X]) ^ t1) (q := (X : (ZMod 2)[X]) ^ e3)
      have hxp : ((X : (ZMod 2)[X]) ^ e3).natDegree = e3 := natDegree_X_pow e3
      rw [natDegree_pow, natDegree_X_add_one, mul_one, hxp] at this
      omega
    have hlow2 : ((X + 1 : (ZMod 2)[X]) ^ t1).coeff v = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow, natDegree_X_add_one, mul_one]; omega
    rw [hlow1, hlow2, add_zero, add_zero, mul_comm, coeff_X_pow_mul', ite_eq_left (by omega),
      coeff_one_add_X_pow]
    have hiff := submask_jump1_iff hrj hjk hkn (u := v - e2) (by omega) (by omega)
    have hiff_v : (v - e2) &&& t1 = v - e2 ↔ v = D1 ∨ v = D1 - (2 * 2 ^ r - 1) := by
      rw [show t1 = 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1 from rfl, hiff]
      omega
    by_cases hp : v = D1 ∨ v = D1 - (2 * 2 ^ r - 1)
    · rw [ite_eq_left (hiff_v.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp (hiff_v.mp h)), ite_eq_right hp]
  have hdeg_t1 : (S3^[t1] G1).natDegree = D1 := by
    rw [hS_t1]
    exact natDegree_eq_of_trunc_coeff le_rfl
      (by rw [hc_t1 D1 (by omega) le_rfl, ite_eq_left (Or.inl rfl)])
      (fun v hv1 hv2 => by omega)
  -- Jump 2: `t1 → t2 = 2^n - 2^k + 2*2^j`.
  set t2 := 2 ^ n - 2 ^ k + 2 * 2 ^ j
  have hS_t1_ne : S3^[t1] G1 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg_t1; omega
  have hj2 := S3_gap_jump_of_coeff (f := S3^[t1] G1) (D := D1) (Δ := 2 * 2 ^ r - 1)
    hS_t1_ne hdeg_t1 (by omega) (by omega)
    (by
      rw [hS_t1, coeff_trunc, ite_eq_left (by omega),
        hc_t1 (D1 - (2 * 2 ^ r - 1)) le_rfl (by omega), ite_eq_left (Or.inr rfl)])
    (fun v hv1 hv2 => by
      rw [hS_t1, coeff_trunc, ite_eq_left (by omega),
        hc_t1 v (by omega) (by omega), ite_eq_right (by omega)])
  have ht2_sum : t2 = (2 * 2 ^ r - 1) + t1 := by omega
  have hS_t2 : S3^[t2] G1 = trunc (D1 - 1) ((X + 1 : (ZMod 2)[X]) ^ t2 * H1) := by
    rw [ht2_sum, Function.iterate_add_apply, hj2.2.2,
      S3_iter_eq_trunc t1 G1, hdeg_t1,
      trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← ht2_sum]
    exact trunc_mul_add_X_pow_of_lt (by omega)
  set D2 := 2 * 2 ^ n - 2 ^ k + 1
  set bot2 := t2 + e3
  have hc_t2 : ∀ v, bot2 ≤ v → v ≤ D1 - 1 →
      ((X + 1 : (ZMod 2)[X]) ^ t2 * H1).coeff v = if v = D2 ∨ v = bot2 then 1 else 0 := by
    intro v hv1 hv2
    unfold H1
    rw [mul_add, mul_add, mul_one, coeff_add, coeff_add]
    have hlow1 : ((X + 1 : (ZMod 2)[X]) ^ t2).coeff v = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow, natDegree_X_add_one, mul_one]; omega
    have hterm3 : ((X + 1 : (ZMod 2)[X]) ^ t2 * X ^ e3).coeff v = if v = bot2 then 1 else 0 := by
      rw [mul_comm, coeff_X_pow_mul', ite_eq_left (by omega)]
      by_cases hvb : v = bot2
      · rw [hvb, ite_eq_left rfl, show bot2 - e3 = t2 by omega,
          coeff_one_add_X_pow, Nat.and_self, ite_eq_left rfl]
      · rw [ite_eq_right hvb]
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_pow, natDegree_X_add_one, mul_one]; omega
    have hterm2 : ((X + 1 : (ZMod 2)[X]) ^ t2 * X ^ e2).coeff v = if v = D2 then 1 else 0 := by
      rw [mul_comm, coeff_X_pow_mul']
      by_cases he2v : e2 ≤ v
      · rw [ite_eq_left he2v, coeff_one_add_X_pow]
        have hiff := submask_jump2_iff hjk hkn (u := v - e2) (by omega) (by omega)
        have hiff_v : (v - e2) &&& t2 = v - e2 ↔ v = D2 := by
          rw [show t2 = 2 ^ n - 2 ^ k + 2 * 2 ^ j from rfl, hiff]; omega
        by_cases hp : v = D2
        · rw [ite_eq_left (hiff_v.mpr hp), ite_eq_left hp]
        · rw [ite_eq_right (fun h => hp (hiff_v.mp h)), ite_eq_right hp]
      · rw [ite_eq_right he2v, ite_eq_right (by omega)]
    rw [hlow1, add_zero, hterm2, hterm3]
    have hne : D2 ≠ bot2 := by omega
    by_cases h1 : v = D2
    · rw [h1, ite_eq_left rfl, ite_eq_right hne, ite_eq_left (Or.inl rfl), add_zero]
    · by_cases h2 : v = bot2
      · rw [h2, ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_left (Or.inr rfl), zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), add_zero]
  have hdeg_t2 : (S3^[t2] G1).natDegree = D2 := by
    rw [hS_t2]
    exact natDegree_eq_of_trunc_coeff (by omega)
      (by rw [hc_t2 D2 (by omega) (by omega), ite_eq_left (Or.inl rfl)])
      (fun v hv1 hv2 => by rw [hc_t2 v (by omega) hv2, ite_eq_right (by omega)])
  -- Jump 3: `t2 → t3 = 2^n - 2*2^j + 2*2^r`.
  set t3 := 2 ^ n - 2 * 2 ^ j + 2 * 2 ^ r
  have hS_t2_ne : S3^[t2] G1 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg_t2; omega
  have hj3 := S3_gap_jump_of_coeff (f := S3^[t2] G1) (D := D2) (Δ := 2 ^ k - 4 * 2 ^ j + 2 * 2 ^ r)
    hS_t2_ne hdeg_t2 (by omega) (by omega)
    (by
      rw [hS_t2, coeff_trunc, ite_eq_left (by omega),
        show D2 - (2 ^ k - 4 * 2 ^ j + 2 * 2 ^ r) = bot2 by omega,
        hc_t2 bot2 le_rfl (by omega), ite_eq_left (Or.inr rfl)])
    (fun v hv1 hv2 => by
      rw [hS_t2, coeff_trunc, ite_eq_left (by omega),
        hc_t2 v (by omega) (by omega), ite_eq_right (by omega)])
  have ht3_sum : t3 = (2 ^ k - 4 * 2 ^ j + 2 * 2 ^ r) + t2 := by omega
  rw [ht3_sum, Function.iterate_add_apply, hj3.2.2,
    S3_iter_eq_trunc t2 G1, hdeg_t2,
    trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← ht3_sum,
    show D2 - 1 = 2 * 2 ^ n - 2 ^ k by omega]
  exact trunc_mul_add_X_pow_of_lt (by omega)

/-- Geometric series identity for `G1`'s middle two terms `X^e2 + X^e3` at `t = 2^n - 2*2^r`. -/
lemma G1_geom_23 {n k j r : ℕ}
    (_hr1 : 1 ≤ r) (hrj : r + 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n) :
    let e2 := 2 ^ n + 1
    let e3 := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
    let cg := (2 ^ k - 2 * 2 ^ j) / (2 * 2 ^ r) + 1
    (X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r) * (X ^ e2 + X ^ e3) =
      X ^ e3 * ((1 + X ^ (2 ^ n)) *
        ∑ i ∈ Finset.range cg, (X : (ZMod 2)[X]) ^ (i * (2 * 2 ^ r))) := by
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  dsimp only
  set e2 := 2 ^ n + 1
  set e3 := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
  set cg := (2 ^ k - 2 * 2 ^ j) / (2 * 2 ^ r) + 1
  have h2R_dvd : 2 * 2 ^ r ∣ 2 ^ k - 2 * 2 ^ j := by
    have h1 : 2 ^ (r + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ (r + 1) ∣ 2 ^ (j + 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [pow_succ'] at h1
    rw [pow_succ', pow_succ'] at h2
    exact Nat.dvd_sub h1 h2
  have hcg_mul : cg * (2 * 2 ^ r) = 2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r := by
    simp only [cg, add_mul, one_mul, Nat.div_mul_cancel h2R_dvd]
  have hfac : (X : (ZMod 2)[X]) ^ e2 + X ^ e3 = X ^ e3 * (1 + X ^ (cg * (2 * 2 ^ r))) := by
    rw [mul_add, mul_one, ← pow_add, hcg_mul,
      show e3 + (2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r) = e2 by omega, add_comm]
  rw [hfac, ← mul_assoc, mul_comm ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r)) (X ^ e3), mul_assoc]
  congr 1
  have h2R_pow : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']
  rw [h2R_pow]
  exact one_add_X_pow_sub_mul_geom (by omega)

/-- Stepping from `t = 2^n - 2*2^r` (with truncation bound `M ∈ [2^n - 2*2^r + 1, e3 + 2^n)`)
to `t5 = 2^n - 2*2^r + 1`. -/
lemma G1_step_t4_to_t5 {n k j r M : ℕ}
    (hr1 : 1 ≤ r) (hrj : r + 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n)
    (hM1 : 2 ^ n - 2 * 2 ^ r + 1 ≤ M)
    (hM2 : M < 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1 + 2 ^ n)
    (hSt4 : S3^[2 ^ n - 2 * 2 ^ r]
        ((X : (ZMod 2)[X]) ^ (2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2) +
          (X ^ (2 ^ n + 1) + X ^ (2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1) + 1)) =
      trunc M ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r) *
        (X ^ (2 ^ n + 1) + X ^ (2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1) + 1))) :
    S3^[2 ^ n - 2 * 2 ^ r + 1]
        ((X : (ZMod 2)[X]) ^ (2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2) +
          (X ^ (2 ^ n + 1) + X ^ (2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1) + 1)) =
      trunc (2 ^ n - 2 * 2 ^ r) ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r + 1) *
        (X ^ (2 ^ n + 1) + X ^ (2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1) + 1)) := by
  have hR2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
    simpa using this
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  set e1 := 2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2
  set e2 := 2 ^ n + 1
  set e3 := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
  set H1 : (ZMod 2)[X] := X ^ e2 + X ^ e3 + 1
  set G1 : (ZMod 2)[X] := X ^ e1 + H1
  set cg := (2 ^ k - 2 * 2 ^ j) / (2 * 2 ^ r) + 1
  set S_sum : (ZMod 2)[X] := ∑ i ∈ Finset.range cg, (X : (ZMod 2)[X]) ^ (i * (2 * 2 ^ r))
  have h2R_dvd : 2 * 2 ^ r ∣ 2 ^ k - 2 * 2 ^ j := by
    have h1 : 2 ^ (r + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ (r + 1) ∣ 2 ^ (j + 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [pow_succ'] at h1
    rw [pow_succ', pow_succ'] at h2
    exact Nat.dvd_sub h1 h2
  have hcg1_mul : (cg - 1) * (2 * 2 ^ r) = 2 ^ k - 2 * 2 ^ j := by
    have : cg - 1 = (2 ^ k - 2 * 2 ^ j) / (2 * 2 ^ r) := Nat.add_sub_cancel _ 1
    rw [this, Nat.div_mul_cancel h2R_dvd]
  have hH1_prod : (X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r) * H1 =
      X ^ e3 * S_sum + X ^ (e3 + 2 ^ n) * S_sum + (X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r) := by
    have : H1 = (X ^ e2 + X ^ e3) + 1 := rfl
    rw [this, mul_add, mul_one, G1_geom_23 hr1 hrj hjk hkn, add_mul, one_mul, mul_add,
      ← mul_assoc, ← pow_add]
  have hS_coeff : ∀ v, (X ^ e3 * S_sum).coeff v =
      if e3 ≤ v ∧ (v - e3) % (2 * 2 ^ r) = 0 ∧ (v - e3) / (2 * 2 ^ r) < cg then 1 else 0 := by
    intro v
    rw [coeff_X_pow_mul']
    by_cases he3v : e3 ≤ v
    · rw [ite_eq_left he3v, coeff_finset_sum_poly]
      set q0 := v - e3
      by_cases hcond : q0 % (2 * 2 ^ r) = 0 ∧ q0 / (2 * 2 ^ r) < cg
      · rw [ite_eq_left ⟨he3v, hcond.1, hcond.2⟩]
        rw [Finset.sum_eq_single (q0 / (2 * 2 ^ r))]
        · have heq : q0 = q0 / (2 * 2 ^ r) * (2 * 2 ^ r) := by
            have hdm := Nat.div_add_mod q0 (2 * 2 ^ r)
            rw [hcond.1, add_zero, mul_comm] at hdm; exact hdm.symm
          rw [coeff_X_pow, ite_eq_left heq]
        · intro i _ hne
          rw [coeff_X_pow, ite_eq_right]
          intro heq
          exact hne (by rw [heq, Nat.mul_div_cancel i (by omega)])
        · intro hnot; exact absurd (Finset.mem_range.mpr hcond.2) hnot
      · rw [ite_eq_right (fun (h : e3 ≤ v ∧ q0 % (2 * 2 ^ r) = 0 ∧ q0 / (2 * 2 ^ r) < cg) =>
            hcond ⟨h.2.1, h.2.2⟩)]
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [coeff_X_pow, ite_eq_right]
        intro heq
        apply hcond
        exact ⟨by rw [heq, Nat.mul_mod_left],
          by rw [heq, Nat.mul_div_cancel i (by omega)]; exact hi⟩
    · rw [ite_eq_right he3v, ite_eq_right (fun h => he3v h.1)]
  have hc_top : ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r) * H1).coeff
      (2 ^ n - 2 * 2 ^ r + 1) = 1 := by
    rw [hH1_prod, coeff_add, coeff_add, hS_coeff]
    have hsub : 2 ^ n - 2 * 2 ^ r + 1 - e3 = (cg - 1) * (2 * 2 ^ r) := by omega
    have h1 : (if e3 ≤ 2 ^ n - 2 * 2 ^ r + 1 ∧
        (2 ^ n - 2 * 2 ^ r + 1 - e3) % (2 * 2 ^ r) = 0 ∧
        (2 ^ n - 2 * 2 ^ r + 1 - e3) / (2 * 2 ^ r) < cg then (1 : ZMod 2) else 0) = 1 := by
      rw [ite_eq_left]
      rw [hsub]
      exact ⟨by omega, Nat.mul_mod_left _ _,
        by rw [Nat.mul_div_cancel _ (by omega)]; exact Nat.sub_lt (Nat.add_pos_right _ Nat.one_pos) Nat.one_pos⟩
    have h2 : (X ^ (e3 + 2 ^ n) * S_sum).coeff (2 ^ n - 2 * 2 ^ r + 1) = 0 := by
      rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    have h3 : ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r)).coeff (2 ^ n - 2 * 2 ^ r + 1) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow, natDegree_X_add_one, mul_one]; omega
    rw [h1, h2, h3, add_zero, add_zero]
  have hc_hi : ∀ v, 2 ^ n - 2 * 2 ^ r + 1 < v → v ≤ M →
      ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r) * H1).coeff v = 0 := by
    intro v hv1 hv2
    rw [hH1_prod, coeff_add, coeff_add, hS_coeff]
    have h1 : (if e3 ≤ v ∧ (v - e3) % (2 * 2 ^ r) = 0 ∧ (v - e3) / (2 * 2 ^ r) < cg
        then (1 : ZMod 2) else 0) = 0 := by
      rw [ite_eq_right]
      rintro ⟨_, hmod, hdiv⟩
      have hdm := Nat.div_add_mod (v - e3) (2 * 2 ^ r)
      rw [hmod, add_zero] at hdm
      have hmul : (v - e3) / (2 * 2 ^ r) * (2 * 2 ^ r) ≤ (cg - 1) * (2 * 2 ^ r) :=
        Nat.mul_le_mul_right (2 * 2 ^ r) (by omega)
      rw [mul_comm] at hdm
      omega
    have h2 : (X ^ (e3 + 2 ^ n) * S_sum).coeff v = 0 := by
      rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    have h3 : ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r)).coeff v = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow, natDegree_X_add_one, mul_one]; omega
    rw [h1, h2, h3, add_zero, add_zero]
  have hc_next : ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r) * H1).coeff
      (2 ^ n - 2 * 2 ^ r) = 1 := by
    rw [hH1_prod, coeff_add, coeff_add, hS_coeff]
    have h1 : (if e3 ≤ 2 ^ n - 2 * 2 ^ r ∧
        (2 ^ n - 2 * 2 ^ r - e3) % (2 * 2 ^ r) = 0 ∧
        (2 ^ n - 2 * 2 ^ r - e3) / (2 * 2 ^ r) < cg then (1 : ZMod 2) else 0) = 0 := by
      rw [ite_eq_right]
      rintro ⟨he3, hmod, _⟩
      have hmod1 : (2 ^ n - 2 * 2 ^ r - e3 + 1) % (2 * 2 ^ r) = 0 := by
        have : 2 ^ n - 2 * 2 ^ r - e3 + 1 = (cg - 1) * (2 * 2 ^ r) := by omega
        rw [this, Nat.mul_mod_left]
      have hadd := Nat.add_mod (2 ^ n - 2 * 2 ^ r - e3) 1 (2 * 2 ^ r)
      rw [hmod, Nat.mod_eq_of_lt (by omega : 1 < 2 * 2 ^ r), zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < 2 * 2 ^ r)] at hadd
      omega
    have h2 : (X ^ (e3 + 2 ^ n) * S_sum).coeff (2 ^ n - 2 * 2 ^ r) = 0 := by
      rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    have h3 : ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r)).coeff (2 ^ n - 2 * 2 ^ r) = 1 := by
      rw [coeff_one_add_X_pow, Nat.and_self, ite_eq_left rfl]
    rw [h1, h2, h3, zero_add, zero_add]
  have hdeg_t4 : (S3^[2 ^ n - 2 * 2 ^ r] G1).natDegree = 2 ^ n - 2 * 2 ^ r + 1 := by
    rw [hSt4]
    exact natDegree_eq_of_trunc_coeff hM1 hc_top hc_hi
  have hne_t4 : S3^[2 ^ n - 2 * 2 ^ r] G1 ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg_t4; omega
  have hj := S3_gap_jump_of_coeff (f := S3^[2 ^ n - 2 * 2 ^ r] G1)
    (D := 2 ^ n - 2 * 2 ^ r + 1) (Δ := 1) hne_t4 hdeg_t4 le_rfl (by omega)
    (by rw [hSt4, coeff_trunc, ite_eq_left (by omega), Nat.add_sub_cancel]; exact hc_next)
    (fun v hv1 hv2 => by omega)
  have ht5_eq : 2 ^ n - 2 * 2 ^ r + 1 = 1 + (2 ^ n - 2 * 2 ^ r) := by omega
  rw [ht5_eq, Function.iterate_add_apply, hj.2.2,
    S3_iter_eq_trunc (2 ^ n - 2 * 2 ^ r) G1, hdeg_t4,
    trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← ht5_eq,
    Nat.add_sub_cancel]
  exact trunc_mul_add_X_pow_of_lt (by omega)

/-- Reach `t5 = 2^n - 2*2^r + 1` from `t3 = 2^n - 2*2^j + 2*2^r` in all subcases. -/
lemma G1_reach_t5 {n k j r : ℕ}
    (hr1 : 1 ≤ r) (hrj : r + 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n) :
    let e1 := 2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2
    let e2 := 2 ^ n + 1
    let e3 := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
    let H1 : (ZMod 2)[X] := X ^ e2 + X ^ e3 + 1
    let G1 : (ZMod 2)[X] := X ^ e1 + H1
    S3^[2 ^ n - 2 * 2 ^ r + 1] G1 =
      trunc (2 ^ n - 2 * 2 ^ r) ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r + 1) * H1) := by
  have hR2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
    simpa using this
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  dsimp only
  set e1 := 2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2
  set e2 := 2 ^ n + 1
  set e3 := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
  set H1 : (ZMod 2)[X] := X ^ e2 + X ^ e3 + 1
  set G1 : (ZMod 2)[X] := X ^ e1 + H1
  set t3 := 2 ^ n - 2 * 2 ^ j + 2 * 2 ^ r
  have hS_t3 : S3^[t3] G1 = trunc (2 * 2 ^ n - 2 ^ k) ((X + 1 : (ZMod 2)[X]) ^ t3 * H1) :=
    G1_jump1_to_jump3 hr1 hrj hjk hkn
  by_cases h2RJ_eq : 2 * 2 ^ r = 2 ^ j
  · have ht3_eq : t3 = 2 ^ n - 2 * 2 ^ r := by omega
    rw [ht3_eq] at hS_t3
    exact G1_step_t4_to_t5 hr1 hrj hjk hkn (by omega) (by omega) hS_t3
  · have h4RJ : 4 * 2 ^ r ≤ 2 ^ j := by
      have hr_lt : r + 1 < j := by
        by_contra h
        have : r + 1 = j := by omega
        have : 2 * 2 ^ r = 2 ^ j := by rw [← this, pow_succ']
        exact h2RJ_eq this
      have : 2 ^ (r + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
      omega
    set D3 := 2 * 2 ^ n - 2 ^ k - 2 * 2 ^ r + 1
    have hc_t3_e3 : ∀ v, 2 * 2 ^ n - 2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r ≤ v →
        v ≤ 2 * 2 ^ n - 2 ^ k →
        ((X + 1 : (ZMod 2)[X]) ^ t3 * X ^ e3).coeff v = if v = D3 then 1 else 0 := by
      intro v hv1 hv2
      rw [mul_comm, coeff_X_pow_mul', ite_eq_left (by omega), coeff_one_add_X_pow]
      have hiff := submask_top_2J_iff (n := n) (j := j) (s := r + 1) (v := v - e3)
        (by omega) (by omega) (by rw [pow_succ']; omega) (by rw [pow_succ']; omega)
      have hiff_v : (v - e3) &&& t3 = v - e3 ↔ v = D3 := by
        rw [show t3 = 2 ^ n - 2 * 2 ^ j + 2 ^ (r + 1) by rw [pow_succ'], hiff]; omega
      by_cases hp : v = D3
      · rw [ite_eq_left (hiff_v.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp (hiff_v.mp h)), ite_eq_right hp]
    by_cases hKN_eq : 2 ^ k = 2 ^ n
    · -- Subcase `K = N` and `2*R < J`: jump straight from `t3` to `t5`!
      have hc_KN : ∀ v, t3 ≤ v → v ≤ 2 * 2 ^ n - 2 ^ k →
          ((X + 1 : (ZMod 2)[X]) ^ t3 * H1).coeff v = if v = D3 ∨ v = t3 then 1 else 0 := by
        intro v hv1 hv2
        unfold H1
        rw [mul_add, mul_add, mul_one, coeff_add, coeff_add]
        have h2_0 : ((X + 1 : (ZMod 2)[X]) ^ t3 * X ^ e2).coeff v = 0 := by
          rw [mul_comm, coeff_X_pow_mul', ite_eq_right (by omega)]
        have h3_v := hc_t3_e3 v (by omega) hv2
        have h1_v : ((X + 1 : (ZMod 2)[X]) ^ t3).coeff v = if v = t3 then 1 else 0 := by
          by_cases hvt : v = t3
          · rw [hvt, ite_eq_left rfl, coeff_one_add_X_pow, Nat.and_self, ite_eq_left rfl]
          · rw [ite_eq_right hvt]
            apply coeff_eq_zero_of_natDegree_lt
            rw [natDegree_pow, natDegree_X_add_one, mul_one]; omega
        rw [h2_0, zero_add, h3_v, h1_v]
        have hne : D3 ≠ t3 := by omega
        by_cases h1 : v = D3
        · rw [h1, ite_eq_left rfl, ite_eq_right hne, ite_eq_left (Or.inl rfl), add_zero]
        · by_cases h2 : v = t3
          · rw [h2, ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_left (Or.inr rfl), zero_add]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), add_zero]
      have hdeg_t3 : (S3^[t3] G1).natDegree = D3 := by
        rw [hS_t3]
        exact natDegree_eq_of_trunc_coeff (by omega)
          (by rw [hc_KN D3 (by omega) (by omega), ite_eq_left (Or.inl rfl)])
          (fun v hv1 hv2 => by rw [hc_KN v (by omega) hv2, ite_eq_right (by omega)])
      have hne_t3 : S3^[t3] G1 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg_t3; omega
      have hj := S3_gap_jump_of_coeff (f := S3^[t3] G1) (D := D3) (Δ := 2 * 2 ^ j - 4 * 2 ^ r + 1)
        hne_t3 hdeg_t3 (by omega) (by omega)
        (by
          rw [hS_t3, coeff_trunc, ite_eq_left (by omega),
            show D3 - (2 * 2 ^ j - 4 * 2 ^ r + 1) = t3 by omega,
            hc_KN t3 le_rfl (by omega), ite_eq_left (Or.inr rfl)])
        (fun v hv1 hv2 => by
          rw [hS_t3, coeff_trunc, ite_eq_left (by omega),
            hc_KN v (by omega) (by omega), ite_eq_right (by omega)])
      have ht5_sum : 2 ^ n - 2 * 2 ^ r + 1 = (2 * 2 ^ j - 4 * 2 ^ r + 1) + t3 := by omega
      rw [ht5_sum, Function.iterate_add_apply, hj.2.2,
        S3_iter_eq_trunc t3 G1, hdeg_t3,
        trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← ht5_sum,
        show D3 - 1 = 2 ^ n - 2 * 2 ^ r by omega]
      exact trunc_mul_add_X_pow_of_lt (by omega)
    · -- Subcase `K < N` and `2*R < J`: jump from `t3` to `2^n - 2*2^r`, then `G1_step_t4_to_t5`!
      have hk_lt_n : k < n := by
        by_contra h
        have : k = n := by omega
        subst this; exact hKN_eq rfl
      have h2K_le : 2 * 2 ^ k ≤ 2 ^ n := by
        have : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk_lt_n
        simpa [pow_succ'] using this
      set bot3 := 2 * 2 ^ n - 2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r + 1
      have ht3_split : t3 = (2 ^ n - 2 ^ k) + (2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r) := by omega
      have hc_lt : ∀ v, bot3 ≤ v → v ≤ 2 * 2 ^ n - 2 ^ k →
          ((X + 1 : (ZMod 2)[X]) ^ t3 * H1).coeff v = if v = D3 ∨ v = bot3 then 1 else 0 := by
        intro v hv1 hv2
        unfold H1
        rw [mul_add, mul_add, mul_one, coeff_add, coeff_add]
        have h1_0 : ((X + 1 : (ZMod 2)[X]) ^ t3).coeff v = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [natDegree_pow, natDegree_X_add_one, mul_one]; omega
        have h3_v := hc_t3_e3 v (by omega) hv2
        have h2_v : ((X + 1 : (ZMod 2)[X]) ^ t3 * X ^ e2).coeff v = if v = bot3 then 1 else 0 := by
          rw [mul_comm, coeff_X_pow_mul']
          by_cases he2v : e2 ≤ v
          · rw [ite_eq_left he2v, coeff_one_add_X_pow]
            by_cases hvb : v = bot3
            · rw [hvb, ite_eq_left rfl,
                show bot3 - e2 = (2 ^ n - 2 * 2 ^ k) + (2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r) by omega,
                ht3_split, ite_eq_left (submask_second_top_block hk_lt_n (by omega))]
            · rw [ite_eq_right hvb, ite_eq_right]
              intro hmask
              rw [ht3_split] at hmask
              have hbound := submask_lt_top_block_le (n := n) (k := k)
                (B := 2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r) hkn (by omega) hmask (by omega)
              omega
          · rw [ite_eq_right he2v, ite_eq_right (by omega)]
        rw [h1_0, add_zero, h2_v, h3_v]
        have hne : D3 ≠ bot3 := by omega
        by_cases h1 : v = D3
        · rw [h1, ite_eq_right hne, ite_eq_left rfl, ite_eq_left (Or.inl rfl), zero_add]
        · by_cases h2 : v = bot3
          · rw [h2, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left (Or.inr rfl), add_zero]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), add_zero]
      have hdeg_t3 : (S3^[t3] G1).natDegree = D3 := by
        rw [hS_t3]
        exact natDegree_eq_of_trunc_coeff (by omega)
          (by rw [hc_lt D3 (by omega) (by omega), ite_eq_left (Or.inl rfl)])
          (fun v hv1 hv2 => by rw [hc_lt v (by omega) hv2, ite_eq_right (by omega)])
      have hne_t3 : S3^[t3] G1 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg_t3; omega
      have hj4 := S3_gap_jump_of_coeff (f := S3^[t3] G1) (D := D3) (Δ := 2 * 2 ^ j - 4 * 2 ^ r)
        hne_t3 hdeg_t3 (by omega) (by omega)
        (by
          rw [hS_t3, coeff_trunc, ite_eq_left (by omega),
            show D3 - (2 * 2 ^ j - 4 * 2 ^ r) = bot3 by omega,
            hc_lt bot3 le_rfl (by omega), ite_eq_left (Or.inr rfl)])
        (fun v hv1 hv2 => by
          rw [hS_t3, coeff_trunc, ite_eq_left (by omega),
            hc_lt v (by omega) (by omega), ite_eq_right (by omega)])
      have ht4_sum : 2 ^ n - 2 * 2 ^ r = (2 * 2 ^ j - 4 * 2 ^ r) + t3 := by omega
      have hS_t4 : S3^[2 ^ n - 2 * 2 ^ r] G1 =
          trunc (D3 - 1) ((X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r) * H1) := by
        rw [ht4_sum, Function.iterate_add_apply, hj4.2.2,
          S3_iter_eq_trunc t3 G1, hdeg_t3,
          trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← ht4_sum]
        exact trunc_mul_add_X_pow_of_lt (by omega)
      exact G1_step_t4_to_t5 hr1 hrj hjk hkn (by omega) (by omega) hS_t4

/-- **4-Monomial Trajectory (`d > R`)**:
For every `t` with `2^n - 2*2^r + 1 ≤ t ≤ 2^n - 2^r - 1`,
`(S3^[t] G1).natDegree = 2^n - 2*2^r`. -/
theorem four_monomial_trajectory {n k j r : ℕ}
    (hr1 : 1 ≤ r) (hrj : r + 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n) :
    ∀ t, 2 ^ n - 2 * 2 ^ r + 1 ≤ t → t ≤ 2 ^ n - 2 ^ r - 1 →
      (S3^[t]
        ((X : (ZMod 2)[X]) ^ (2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2) +
          X ^ (2 ^ n + 1) + X ^ (2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1) + 1)).natDegree =
      2 ^ n - 2 * 2 ^ r := by
  have hR2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
    simpa using this
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  set e1 := 2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2
  set e2 := 2 ^ n + 1
  set e3 := 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1
  set H1 : (ZMod 2)[X] := X ^ e2 + X ^ e3 + 1
  set G1 : (ZMod 2)[X] := X ^ e1 + H1
  set t5 := 2 ^ n - 2 * 2 ^ r + 1
  have hG1_assoc : (X : (ZMod 2)[X]) ^ e1 + X ^ e2 + X ^ e3 + 1 = G1 := by
    simp [G1, H1, add_assoc]
  have hS_t5 : S3^[t5] G1 = trunc (2 ^ n - 2 * 2 ^ r) ((X + 1 : (ZMod 2)[X]) ^ t5 * H1) :=
    G1_reach_t5 hr1 hrj hjk hkn
  set cg := (2 ^ k - 2 * 2 ^ j) / (2 * 2 ^ r) + 1
  set S_sum : (ZMod 2)[X] := ∑ i ∈ Finset.range cg, (X : (ZMod 2)[X]) ^ (i * (2 * 2 ^ r))
  have h2R_dvd : 2 * 2 ^ r ∣ 2 ^ k - 2 * 2 ^ j := by
    have h1 : 2 ^ (r + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ (r + 1) ∣ 2 ^ (j + 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [pow_succ'] at h1
    rw [pow_succ', pow_succ'] at h2
    exact Nat.dvd_sub h1 h2
  have hcg1_mul : (cg - 1) * (2 * 2 ^ r) = 2 ^ k - 2 * 2 ^ j := by
    have : cg - 1 = (2 ^ k - 2 * 2 ^ j) / (2 * 2 ^ r) := Nat.add_sub_cancel _ 1
    rw [this, Nat.div_mul_cancel h2R_dvd]
  have hH1_t5 : (X + 1 : (ZMod 2)[X]) ^ t5 * H1 =
      (X + 1) * (X ^ e3 * S_sum) + (X + 1) * (X ^ (e3 + 2 ^ n) * S_sum) +
      (X + 1 : (ZMod 2)[X]) ^ t5 := by
    have ht5_pow : (X + 1 : (ZMod 2)[X]) ^ t5 = (X + 1) * (X + 1) ^ (2 ^ n - 2 * 2 ^ r) := by
      have : t5 = (2 ^ n - 2 * 2 ^ r) + 1 := rfl
      rw [this, pow_succ']
    have hgeom : (X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 * 2 ^ r) * (X ^ e2 + X ^ e3) =
        X ^ e3 * S_sum + X ^ (e3 + 2 ^ n) * S_sum := by
      rw [G1_geom_23 hr1 hrj hjk hkn, add_mul, one_mul, mul_add, ← mul_assoc, ← pow_add]
    calc (X + 1 : (ZMod 2)[X]) ^ t5 * H1
        = (X + 1) * ((X + 1) ^ (2 ^ n - 2 * 2 ^ r) * (X ^ e2 + X ^ e3)) +
            (X + 1 : (ZMod 2)[X]) ^ t5 := by
          rw [ht5_pow]; simp only [H1]; ring
      _ = (X + 1) * (X ^ e3 * S_sum + X ^ (e3 + 2 ^ n) * S_sum) +
            (X + 1 : (ZMod 2)[X]) ^ t5 := by
          rw [hgeom]
      _ = (X + 1) * (X ^ e3 * S_sum) + (X + 1) * (X ^ (e3 + 2 ^ n) * S_sum) +
            (X + 1 : (ZMod 2)[X]) ^ t5 := by
          ring
  have hcoeff_t5 : ∀ v, 2 ^ n - 4 * 2 ^ r + 2 < v → v ≤ 2 ^ n - 2 * 2 ^ r →
      ((X + 1 : (ZMod 2)[X]) ^ t5 * H1).coeff v = if v = 2 ^ n - 2 * 2 ^ r then 1 else 0 := by
    intro v hv1 hv2
    rw [hH1_t5, coeff_add, coeff_add]
    have hpart2 : ((X + 1 : (ZMod 2)[X]) * (X ^ (e3 + 2 ^ n) * S_sum)).coeff v = 0 := by
      rw [mul_comm (X + 1), mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]
    have hpart1 : ((X + 1 : (ZMod 2)[X]) * (X ^ e3 * S_sum)).coeff v = 0 := by
      have hS0 : ∀ w, 2 ^ n - 4 * 2 ^ r + 1 < w → w ≤ 2 ^ n - 2 * 2 ^ r →
          (X ^ e3 * S_sum).coeff w = 0 := by
        intro w hw1 hw2
        rw [coeff_X_pow_mul']
        split_ifs with he3w
        · rw [coeff_finset_sum_poly]
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_range] at hi
          rw [coeff_X_pow, ite_eq_right]
          intro heq
          by_cases hi_top : i = cg - 1
          · rw [hi_top, hcg1_mul] at heq; omega
          · have hc2 : 1 ≤ cg - 1 := by
              have : 1 ≤ (2 ^ k - 2 * 2 ^ j) / (2 * 2 ^ r) := Nat.div_pos (by omega) (by omega)
              simp only [cg]; omega
            have hmul : i * (2 * 2 ^ r) ≤ (cg - 2) * (2 * 2 ^ r) :=
              Nat.mul_le_mul_right (2 * 2 ^ r) (by omega)
            have hcg2 : (cg - 2) * (2 * 2 ^ r) + 2 * 2 ^ r = (cg - 1) * (2 * 2 ^ r) := by
              calc (cg - 2) * (2 * 2 ^ r) + 2 * 2 ^ r
                  = (cg - 2 + 1) * (2 * 2 ^ r) := by ring
                _ = (cg - 1) * (2 * 2 ^ r) := by rw [show cg - 2 + 1 = cg - 1 by omega]
            omega
        · rfl
      rw [add_mul, one_mul, coeff_add]
      have hX : (X * (X ^ e3 * S_sum)).coeff v = (X ^ e3 * S_sum).coeff (v - 1) := by
        have : v = (v - 1) + 1 := by omega
        conv_lhs => rw [this, coeff_X_mul]
      rw [hX, hS0 (v - 1) (by omega) (by omega), hS0 v (by omega) hv2, add_zero]
    have hpart3 : ((X + 1 : (ZMod 2)[X]) ^ t5).coeff v =
        if v = 2 ^ n - 2 * 2 ^ r then 1 else 0 := by
      rw [coeff_one_add_X_pow]
      have h2R_eq : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']
      have hN2R : 2 ^ n - 2 * 2 ^ r = (2 ^ (n - (r + 1)) - 1) * 2 ^ (r + 1) := by
        rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (by omega), h2R_eq]
      by_cases hv_top : v = 2 ^ n - 2 * 2 ^ r
      · rw [hv_top, ite_eq_left rfl, ite_eq_left]
        have h0 : 2 ^ n - 2 * 2 ^ r = (2 ^ (n - (r + 1)) - 1) * 2 ^ (r + 1) + 0 := by
          rw [add_zero, hN2R]
        have h1 : t5 = (2 ^ (n - (r + 1)) - 1) * 2 ^ (r + 1) + 1 := by simp only [t5, hN2R]
        rw [h0, h1, submask_block_mul_add (by positivity) (by rw [← h2R_eq]; omega)]
        exact ⟨Nat.and_self _, Nat.zero_and _⟩
      · rw [ite_eq_right hv_top, ite_eq_right]
        intro hmask
        have h1 : t5 = (2 ^ (n - (r + 1)) - 1) * 2 ^ (r + 1) + 1 := by simp only [t5, hN2R]
        rw [h1] at hmask
        have hmod := submask_mul_two_pow_add_one_mod (by omega) hmask
        have hdvd : 2 ^ (r + 1) ∣ 2 ^ n - 2 * 2 ^ r := by
          rw [h2R_eq]
          exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) (dvd_refl _)
        have hmod_val := sub_mod_two_pow_of_dvd hdvd (x := (2 ^ n - 2 * 2 ^ r) - v)
          (by omega) (by rw [← h2R_eq]; omega) (by rw [← h2R_eq]; omega)
        have hv_eq : (2 ^ n - 2 * 2 ^ r) - ((2 ^ n - 2 * 2 ^ r) - v) = v := by omega
        rw [hv_eq, ← h2R_eq] at hmod_val
        rcases hmod with h0 | h1'
        · rw [← h2R_eq] at h0; omega
        · rw [← h2R_eq] at h1'; omega
    rw [hpart1, hpart2, zero_add, zero_add, hpart3]
  have hdeg_t5 : (S3^[t5] G1).natDegree = 2 ^ n - 2 * 2 ^ r := by
    rw [hS_t5]
    exact natDegree_eq_of_trunc_coeff le_rfl
      (by rw [hcoeff_t5 _ (by omega) le_rfl, ite_eq_left rfl])
      (fun v hv1 hv2 => by omega)
  intro t ht1 ht2
  rw [hG1_assoc]
  have hstay := S3_gap_stay_of_coeff (f := S3^[t5] G1)
    (D := 2 ^ n - 2 * 2 ^ r) (Δ := 2 * 2 ^ r - 2)
    (by intro h0; rw [h0, natDegree_zero] at hdeg_t5; omega) hdeg_t5 (by omega)
    (fun v hv1 hv2 => by
      rw [hS_t5, coeff_trunc, ite_eq_left (by omega),
        hcoeff_t5 v (by omega) (by omega), ite_eq_right (by omega)])
    (t - t5) (by omega)
  have ht_eq : t = (t - t5) + t5 := by omega
  rw [ht_eq, Function.iterate_add_apply]
  exact hstay

end PolyCollatz
