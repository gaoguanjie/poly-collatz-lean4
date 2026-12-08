import PolyCollatz.Basic
import PolyCollatz.Truncation
import PolyCollatz.Duality
import PolyCollatz.BlockZero
import PolyCollatz.TailWindow

/-!
# Exact Closed-Form Stopping Times for `Q(n, 2^k - 2^(k - l))`, `Q(n, 2^k - 1)`, `P_n`, and `R_n`

This module telescopes `top_drop_collapse`, `tail_window_collapse`, and `half_power_reduction`
to obtain exact closed-form stopping times (each explicitly conjoined with `Terminates`) under
`S3`, the shortcut Collatz map `T1`, the standard Collatz map `T`, and Inselmann's conjugated
map `That`:

- For all `1 ≤ k ≤ n`:
  `Terminates S3 (polyQ n (2^k - 1))` and
  `stopTime S3 (polyQ n (2^k - 1)) + 3 * 2^(n + k) = 2 * k * 2^(n + k) + 4 * 2^n`.
- More generally, for all intermediate tail-window orbit polynomials `Q(n, 2^k - 2^(k - l))`
  (`1 ≤ l ≤ k ≤ n`):
  `Terminates S3 (polyQ n (2^k - 2^(k - l)))` and
  `stopTime S3 (polyQ n (2^k - 2^(k - l))) + 3 * 2^(n + k) = (k + l) * 2^(n + k) + 4 * 2^n`,
  giving `2^n * ((k + l - 3) * 2^k + 4)` whenever `3 ≤ k + l`.
- For Inselmann's family `P_n = Q(n, 2^n - 1)` of degree `4^n - 1` (`arXiv:2401.12781v2`, Remark 3.8):
  - `stopTime_S3_polyP_add` (`n ≥ 1`): `stopTime S3 (polyP n) + 3 * 4^n = 2 * n * 4^n + 4 * 2^n`
  - `stopTime_S3_polyP` (`n ≥ 2`): `stopTime S3 (polyP n) = (2 * n - 3) * 4^n + 4 * 2^n`
  - `stopTime_T1_polyP` (`n ≥ 1`): `stopTime T1 (polyP n) = (2 * n - 2) * 4^n + 4 * 2^n - 1`
  - `stopTime_T_polyP_add` (`n ≥ 1`): `stopTime T (polyP n) + 5 * 4^n + 1 = 4 * n * 4^n + 8 * 2^n`
  - `stopTime_T_polyP` (`n ≥ 2`): `stopTime T (polyP n) = (4 * n - 5) * 4^n + 8 * 2^n - 1`
  - `stopTime_That_polyP` (`n ≥ 1`): `stopTime That (polyP n) = (2 * n - 2) * 4^n + 4 * 2^n - 2`
- For the half-scale anchor `R_n = Q(n + 1, 2^n - 1)` of degree `(2^n - 1) * (2^(n+1) + 1)`:
  - `stopTime_S3_polyR_add` (`n ≥ 1`): `stopTime S3 (polyR n) + 6 * 4^n = 4 * n * 4^n + 8 * 2^n`
  - `stopTime_S3_polyR` (`n ≥ 2`): `stopTime S3 (polyR n) = (4 * n - 6) * 4^n + 8 * 2^n`
  - `stopTime_T1_polyR` (`n ≥ 1`): `stopTime T1 (polyR n) = (4 * n - 4) * 4^n + 7 * 2^n - 1`
  - `stopTime_T_polyR_add` (`n ≥ 1`): `stopTime T (polyR n) + 10 * 4^n + 1 = 8 * n * 4^n + 15 * 2^n`
  - `stopTime_T_polyR` (`n ≥ 2`): `stopTime T (polyR n) = (8 * n - 10) * 4^n + 15 * 2^n - 1`
-/

open Polynomial

namespace PolyCollatz

/-- Chaining `tail_window_collapse` for `j = 1, 2, ..., k - 2` (reaching exponent `2^(k - 1)`):
for `2 ≤ k ≤ n`, `S3^[(k - 2) * 2^(n + k)] (Q(n, 2^k - 2)) = Q(n, 2^(k - 1))`. -/
lemma tail_window_chain {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∀ s ≤ k - 2,
      S3^[s * 2 ^ (n + k)] (polyQ n (2 ^ k - 2)) = polyQ n (2 ^ k - 2 ^ (s + 1)) := by
  intro s hs
  induction s with
  | zero => simp
  | succ s ih =>
    have hprev := ih (by omega)
    have hstep := tail_window_collapse (n := n) (k := k) (j := s + 1) (by omega) (by omega) hkn
    have hmul : (s + 1) * 2 ^ (n + k) = 2 ^ (n + k) + s * 2 ^ (n + k) := by ring
    rw [hmul, Function.iterate_add_apply, hprev, hstep]

/-- Reaching `Q(n, 2^(k-1))` from `Q(n, 2^k - 1)` in exactly `(k - 1) * 2^(n + k)` steps of `S3`. -/
lemma S3_iter_to_half {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    S3^[(k - 1) * 2 ^ (n + k)] (polyQ n (2 ^ k - 1)) = polyQ n (2 ^ (k - 1)) := by
  have h1 := top_drop_collapse (n := n) (k := k) (by omega) hkn
  have h2 := tail_window_chain hk2 hkn (k - 2) le_rfl
  have hpow : 2 ^ k - 2 ^ (k - 2 + 1) = 2 ^ (k - 1) := by
    have heq : k - 2 + 1 = k - 1 := by omega
    rw [heq]
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ']
    omega
  rw [hpow] at h2
  have hsum : (k - 1) * 2 ^ (n + k) = (k - 2) * 2 ^ (n + k) + 2 ^ (n + k) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, add_mul, one_mul]
  rw [hsum, Function.iterate_add_apply, h1, h2]

/-- Exact stopping-time recurrence for `Q(n, 2^k - 1)` under `S3` (`2 ≤ k ≤ n`). -/
theorem stopTime_S3_polyQ_recurrence {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    stopTime S3 (polyQ n (2 ^ k - 1)) =
      (k - 1) * 2 ^ (n + k) + 2 ^ (n + k - 1) + stopTime S3 (polyQ n (2 ^ (k - 1) - 1)) := by
  have horb := S3_iter_to_half hk2 hkn
  have hdeg_pos : 0 < (polyQ n (2 ^ (k - 1))).natDegree := by
    rw [polyQ_natDegree]
    exact Nat.mul_pos (by positivity) (by positivity)
  have hmin : ∀ s < (k - 1) * 2 ^ (n + k), S3^[s] (polyQ n (2 ^ k - 1)) ≠ 1 := by
    intro s hs heq
    have hle := S3_iter_natDegree_antitone (le_of_lt hs) (polyQ n (2 ^ k - 1))
    rw [horb, heq, natDegree_one] at hle
    omega
  have hadd := (stopTime_iterate_add horb hmin (terminates_S3 (polyQ_coeff_zero n _))).2
  rw [hadd, half_power_reduction hk2 hkn, add_assoc]

/-- **Universal Exact Formula for `Q(n, 2^k - 1)` under `S3`** (subtraction-free, valid for all `1 ≤ k ≤ n`):
`Terminates S3 (Q(n, 2^k - 1))` and
`stopTime S3 (Q(n, 2^k - 1)) + 3 * 2^(n + k) = 2 * k * 2^(n + k) + 4 * 2^n`. -/
theorem stopTime_S3_polyQ_add {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Terminates S3 (polyQ n (2 ^ k - 1)) ∧
    stopTime S3 (polyQ n (2 ^ k - 1)) + 3 * 2 ^ (n + k) =
      2 * k * 2 ^ (n + k) + 4 * 2 ^ n := by
  refine ⟨terminates_S3 (polyQ_coeff_zero n _), ?_⟩
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hn1 : 1 ≤ n := by omega
      have h1 : 2 ^ 1 - 1 = 1 := rfl
      rw [h1, S3_polyQ_one_stopTime hn1, pow_succ]
      ring
    · have hk1' : 1 ≤ k := by omega
      have hih := ih hk1' (by omega)
      have hrec := stopTime_S3_polyQ_recurrence (n := n) (k := k + 1) (by omega) hkn
      have hsub : k + 1 - 1 = k := by omega
      have hsub_nk : n + (k + 1) - 1 = n + k := by omega
      rw [hsub, hsub_nk] at hrec
      have hpow : 2 ^ (n + (k + 1)) = 2 * 2 ^ (n + k) := by
        rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ']
      rw [hrec, hpow]
      linarith

/-- Explicit closed form for `stopTime S3 (Q(n, 2^k - 1))` for all `2 ≤ k ≤ n`. -/
theorem stopTime_S3_polyQ_two_pow_sub_one {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Terminates S3 (polyQ n (2 ^ k - 1)) ∧
    stopTime S3 (polyQ n (2 ^ k - 1)) = 2 ^ n * ((2 * k - 3) * 2 ^ k + 4) := by
  obtain ⟨hterm, hadd⟩ := stopTime_S3_polyQ_add (by omega) hkn
  refine ⟨hterm, ?_⟩
  have hpow : 2 ^ (n + k) = 2 ^ n * 2 ^ k := pow_add 2 n k
  rw [hpow] at hadd
  have hsub : (2 * k - 3) * 2 ^ k + 3 * 2 ^ k = 2 * k * 2 ^ k := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have hsub' : 2 ^ n * ((2 * k - 3) * 2 ^ k + 4) + 3 * (2 ^ n * 2 ^ k) =
      2 * k * (2 ^ n * 2 ^ k) + 4 * 2 ^ n := by
    calc 2 ^ n * ((2 * k - 3) * 2 ^ k + 4) + 3 * (2 ^ n * 2 ^ k)
        = 2 ^ n * ((2 * k - 3) * 2 ^ k + 3 * 2 ^ k) + 4 * 2 ^ n := by ring
      _ = 2 ^ n * (2 * k * 2 ^ k) + 4 * 2 ^ n := by rw [hsub]
      _ = 2 * k * (2 ^ n * 2 ^ k) + 4 * 2 ^ n := by ring
  omega

/-! ### Exact Closed-Form Stopping Times for All Tail-Window Orbit Polynomials `Q(n, 2^k - 2^(k - l))` -/

/-- Chaining `tail_window_collapse` from `Q(n, 2^k - 2^(k - 1 - s))` to `Q(n, 2^(k - 1))`
in `s * 2^(n + k)` steps for `2 ≤ k ≤ n` and `s ≤ k - 2`. -/
lemma tail_window_orbit_to_half {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∀ s ≤ k - 2,
      S3^[s * 2 ^ (n + k)] (polyQ n (2 ^ k - 2 ^ (k - 1 - s))) = polyQ n (2 ^ (k - 1)) := by
  intro s hs
  induction s with
  | zero =>
    simp only [zero_mul, Function.iterate_zero, id_eq, Nat.sub_zero]
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ']
    have hsub : 2 ^ k - 2 ^ (k - 1) = 2 ^ (k - 1) := by omega
    rw [hsub]
  | succ s ih =>
    have hprev := ih (by omega)
    set j := k - 1 - (s + 1)
    have hj1 : 1 ≤ j := by omega
    have hjk : j + 2 ≤ k := by omega
    have hj_succ : j + 1 = k - 1 - s := by omega
    have hstep := tail_window_collapse (n := n) (k := k) (j := j) hj1 hjk hkn
    rw [hj_succ] at hstep
    have hmul : (s + 1) * 2 ^ (n + k) = s * 2 ^ (n + k) + 2 ^ (n + k) := by ring
    rw [hmul, Function.iterate_add_apply, hstep, hprev]

/-- **Three-Parameter Exact Orbit Formula** (subtraction-free, valid for all `1 ≤ l ≤ k ≤ n`):
`Terminates S3 (Q(n, 2^k - 2^(k - l)))` and
`stopTime S3 (Q(n, 2^k - 2^(k - l))) + 3 * 2^(n + k) = (k + l) * 2^(n + k) + 4 * 2^n`.
Specializes to `stopTime_S3_polyQ_add` at `l = k`, and covers all intermediate tail-window
anchors `Q(n, 2^k - 2^(k - l))` for `1 ≤ l ≤ k - 1`. -/
theorem stopTime_S3_polyQ_orbit_add {n k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (hkn : k ≤ n) :
    Terminates S3 (polyQ n (2 ^ k - 2 ^ (k - l))) ∧
    stopTime S3 (polyQ n (2 ^ k - 2 ^ (k - l))) + 3 * 2 ^ (n + k) =
      (k + l) * 2 ^ (n + k) + 4 * 2 ^ n := by
  refine ⟨terminates_S3 (polyQ_coeff_zero n _), ?_⟩
  by_cases hlk_eq : l = k
  · subst hlk_eq
    rw [Nat.sub_self, pow_zero]
    have h := (stopTime_S3_polyQ_add hl1 hkn).2
    have h2 : l + l = 2 * l := by ring
    rw [h2]; exact h
  · have hk2 : 2 ≤ k := by omega
    have hs_le : l - 1 ≤ k - 2 := by omega
    have hexp : k - 1 - (l - 1) = k - l := by omega
    have horb := tail_window_orbit_to_half hk2 hkn (l - 1) hs_le
    rw [hexp] at horb
    have hdeg_pos : 0 < (polyQ n (2 ^ (k - 1))).natDegree := by
      rw [polyQ_natDegree]
      exact Nat.mul_pos (by positivity) (by positivity)
    have hmin : ∀ s < (l - 1) * 2 ^ (n + k), S3^[s] (polyQ n (2 ^ k - 2 ^ (k - l))) ≠ 1 := by
      intro s hs heq
      have hle := S3_iter_natDegree_antitone (le_of_lt hs) (polyQ n (2 ^ k - 2 ^ (k - l)))
      rw [horb, heq, natDegree_one] at hle
      omega
    have hadd := (stopTime_iterate_add horb hmin (terminates_S3 (polyQ_coeff_zero n _))).2
    have hhalf := half_power_reduction hk2 hkn
    have hprev := (stopTime_S3_polyQ_add (n := n) (k := k - 1) (by omega) (by omega)).2
    have hnk_sub : n + (k - 1) = n + k - 1 := by omega
    rw [hnk_sub] at hprev
    have hpow : 2 ^ (n + k) = 2 * 2 ^ (n + k - 1) := by
      have heq : n + k = (n + k - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ']
    have hmul_l : (l - 1) * 2 ^ (n + k) + 2 ^ (n + k) = l * 2 ^ (n + k) := by
      have hl_eq : l - 1 + 1 = l := by omega
      calc (l - 1) * 2 ^ (n + k) + 2 ^ (n + k)
          = (l - 1 + 1) * 2 ^ (n + k) := by ring
        _ = l * 2 ^ (n + k) := by rw [hl_eq]
    have hmul_k : 2 * (k - 1) * 2 ^ (n + k - 1) + 2 * 2 ^ (n + k - 1) = k * 2 ^ (n + k) := by
      have hk_eq : k - 1 + 1 = k := by omega
      calc 2 * (k - 1) * 2 ^ (n + k - 1) + 2 * 2 ^ (n + k - 1)
          = (k - 1 + 1) * (2 * 2 ^ (n + k - 1)) := by ring
        _ = k * 2 ^ (n + k) := by rw [hk_eq, ← hpow]
    have hkl : (k + l) * 2 ^ (n + k) = k * 2 ^ (n + k) + l * 2 ^ (n + k) := by ring
    rw [hadd, hhalf, hkl]
    linarith

/-- Explicit closed form for all tail-window orbit polynomials `Q(n, 2^k - 2^(k - l))`
(`1 ≤ l ≤ k ≤ n`, `3 ≤ k + l`):
`stopTime S3 (Q(n, 2^k - 2^(k - l))) = 2^n * ((k + l - 3) * 2^k + 4)`. -/
theorem stopTime_S3_polyQ_orbit {n k l : ℕ}
    (hl1 : 1 ≤ l) (hlk : l ≤ k) (hkn : k ≤ n) (hkl3 : 3 ≤ k + l) :
    Terminates S3 (polyQ n (2 ^ k - 2 ^ (k - l))) ∧
    stopTime S3 (polyQ n (2 ^ k - 2 ^ (k - l))) = 2 ^ n * ((k + l - 3) * 2 ^ k + 4) := by
  obtain ⟨hterm, hadd⟩ := stopTime_S3_polyQ_orbit_add hl1 hlk hkn
  refine ⟨hterm, ?_⟩
  have hpow : 2 ^ (n + k) = 2 ^ n * 2 ^ k := pow_add 2 n k
  rw [hpow] at hadd
  have hsub : (k + l - 3) * 2 ^ k + 3 * 2 ^ k = (k + l) * 2 ^ k := by
    rw [← add_mul, Nat.sub_add_cancel hkl3]
  have hsub' : 2 ^ n * ((k + l - 3) * 2 ^ k + 4) + 3 * (2 ^ n * 2 ^ k) =
      (k + l) * (2 ^ n * 2 ^ k) + 4 * 2 ^ n := by
    calc 2 ^ n * ((k + l - 3) * 2 ^ k + 4) + 3 * (2 ^ n * 2 ^ k)
        = 2 ^ n * ((k + l - 3) * 2 ^ k + 3 * 2 ^ k) + 4 * 2 ^ n := by ring
      _ = 2 ^ n * ((k + l) * 2 ^ k) + 4 * 2 ^ n := by rw [hsub]
      _ = (k + l) * (2 ^ n * 2 ^ k) + 4 * 2 ^ n := by ring
  omega

/-! ### Exact Closed-Form Stopping Times for `P_n` (Inselmann, `arXiv:2401.12781v2`, Remark 3.8) -/

lemma two_pow_mul_two_pow (n : ℕ) : 2 ^ n * 2 ^ n = 4 ^ n := by
  rw [← mul_pow]; norm_num

lemma two_pow_add_self (n : ℕ) : 2 ^ (n + n) = 4 ^ n := by
  rw [pow_add, two_pow_mul_two_pow]

/-- Exact `S3` stopping time of `P_n = Q(n, 2^n - 1)` for all `n ≥ 1` (additive form). -/
theorem stopTime_S3_polyP_add {n : ℕ} (hn : 1 ≤ n) :
    Terminates S3 (polyP n) ∧
    stopTime S3 (polyP n) + 3 * 4 ^ n = 2 * n * 4 ^ n + 4 * 2 ^ n := by
  unfold polyP
  obtain ⟨hterm, h⟩ := stopTime_S3_polyQ_add (n := n) (k := n) hn le_rfl
  exact ⟨hterm, by rwa [two_pow_add_self] at h⟩

/-- **Exact `S3` stopping time of `P_n`** (`n ≥ 2`):
`t_min(P_n, S3) = (2n - 3) * 4^n + 4 * 2^n`. -/
theorem stopTime_S3_polyP {n : ℕ} (hn : 2 ≤ n) :
    Terminates S3 (polyP n) ∧
    stopTime S3 (polyP n) = (2 * n - 3) * 4 ^ n + 4 * 2 ^ n := by
  obtain ⟨hterm, h⟩ := stopTime_S3_polyP_add (n := n) (by omega)
  refine ⟨hterm, ?_⟩
  have hsub : (2 * n - 3) * 4 ^ n + 3 * 4 ^ n = 2 * n * 4 ^ n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- **Exact shortcut stopping time `T1` of `P_n`** (`n ≥ 1`):
`t_min(P_n, T1) = (2n - 2) * 4^n + 4 * 2^n - 1`. -/
theorem stopTime_T1_polyP {n : ℕ} (hn : 1 ≤ n) :
    Terminates T1 (polyP n) ∧
    stopTime T1 (polyP n) = (2 * n - 2) * 4 ^ n + 4 * 2 ^ n - 1 := by
  have hodd : (polyP n).coeff 0 = 1 := polyQ_coeff_zero n _
  obtain ⟨hterm, hdual⟩ := stopTime_T1_eq_S3_add_natDegree hodd
  refine ⟨hterm, ?_⟩
  rw [hdual, show (polyP n).reverse = polyP n from reverse_polyQ n _, polyP_natDegree]
  have hS3 := (stopTime_S3_polyP_add hn).2
  have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  have hsub : (2 * n - 2) * 4 ^ n + 2 * 4 ^ n = 2 * n * 4 ^ n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- **Exact standard Collatz stopping time `T` of `P_n`** (`n ≥ 1`, subtraction-free additive form):
`t_min(P_n, T) + 5 * 4^n + 1 = 4 * n * 4^n + 8 * 2^n`. -/
theorem stopTime_T_polyP_add {n : ℕ} (hn : 1 ≤ n) :
    Terminates T (polyP n) ∧
    stopTime T (polyP n) + 5 * 4 ^ n + 1 = 4 * n * 4 ^ n + 8 * 2 ^ n := by
  have hodd : (polyP n).coeff 0 = 1 := polyQ_coeff_zero n _
  obtain ⟨hterm, hdual⟩ := stopTime_T_eq_two_mul_S3_add_natDegree hodd
  refine ⟨hterm, ?_⟩
  rw [hdual, show (polyP n).reverse = polyP n from reverse_polyQ n _, polyP_natDegree]
  have hS3 := (stopTime_S3_polyP_add hn).2
  have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  have h2n : 2 * (2 * n * 4 ^ n) = 4 * n * 4 ^ n := by ring
  omega

/-- **Exact standard Collatz stopping time `T` of `P_n`** (`n ≥ 2`):
`t_min(P_n, T) = (4n - 5) * 4^n + 8 * 2^n - 1`. -/
theorem stopTime_T_polyP {n : ℕ} (hn : 2 ≤ n) :
    Terminates T (polyP n) ∧
    stopTime T (polyP n) = (4 * n - 5) * 4 ^ n + 8 * 2 ^ n - 1 := by
  have hodd : (polyP n).coeff 0 = 1 := polyQ_coeff_zero n _
  obtain ⟨hterm, hdual⟩ := stopTime_T_eq_two_mul_S3_add_natDegree hodd
  refine ⟨hterm, ?_⟩
  rw [hdual, show (polyP n).reverse = polyP n from reverse_polyQ n _, polyP_natDegree,
    (stopTime_S3_polyP hn).2]
  have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  have hsub1 : (2 * n - 3) * 4 ^ n + 3 * 4 ^ n = 2 * n * 4 ^ n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have hsub2 : (4 * n - 5) * 4 ^ n + 5 * 4 ^ n = 4 * n * 4 ^ n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have h2n : 2 * (2 * n * 4 ^ n) = 4 * n * 4 ^ n := by ring
  omega

/-- **Exact stopping time of `P_n` under Inselmann's conjugated map `That`** (`n ≥ 1`,
`arXiv:2401.12781v2`, Remark 3.8):
`hat_tau(P_n) = (2n - 2) * 4^n + 4 * 2^n - 2`. -/
theorem stopTime_That_polyP {n : ℕ} (hn : 1 ≤ n) :
    Terminates That (polyP n) ∧
    stopTime That (polyP n) = (2 * n - 2) * 4 ^ n + 4 * 2 ^ n - 2 := by
  have hodd : (polyP n).coeff 0 = 1 := polyQ_coeff_zero n _
  have hne : polyP n ≠ 1 := by
    intro h1
    have hdeg := congrArg Polynomial.natDegree h1
    rw [polyP_natDegree, natDegree_one] at hdeg
    have h4 : 4 ≤ 4 ^ n := by
      have : 4 ^ 1 ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn
      simpa using this
    omega
  obtain ⟨hterm, hrel⟩ := stopTime_That_eq_stopTime_T1_sub_one hodd hne
  obtain ⟨_, hT1⟩ := stopTime_T1_polyP hn
  refine ⟨hterm, ?_⟩
  rw [hrel, hT1]
  omega

/-! ### Exact Closed-Form Stopping Times for Half-Scale Anchor `R_n = Q(n + 1, 2^n - 1)` -/

/-- Exact `S3` stopping time of `R_n = Q(n + 1, 2^n - 1)` (`n ≥ 1`, additive form). -/
theorem stopTime_S3_polyR_add {n : ℕ} (hn : 1 ≤ n) :
    Terminates S3 (polyR n) ∧
    stopTime S3 (polyR n) + 6 * 4 ^ n = 4 * n * 4 ^ n + 8 * 2 ^ n := by
  unfold polyR
  obtain ⟨hterm, h⟩ := stopTime_S3_polyQ_add (n := n + 1) (k := n) hn (Nat.le_succ n)
  refine ⟨hterm, ?_⟩
  have hpow1 : 2 ^ (n + 1 + n) = 2 * 4 ^ n := by
    rw [show n + 1 + n = (n + n) + 1 by omega, pow_succ', two_pow_add_self]
  have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  rw [hpow1, hpow2] at h
  linarith

/-- **Exact `S3` stopping time of `R_n`** (`n ≥ 2`):
`t_min(R_n, S3) = (4n - 6) * 4^n + 8 * 2^n`. -/
theorem stopTime_S3_polyR {n : ℕ} (hn : 2 ≤ n) :
    Terminates S3 (polyR n) ∧
    stopTime S3 (polyR n) = (4 * n - 6) * 4 ^ n + 8 * 2 ^ n := by
  obtain ⟨hterm, h⟩ := stopTime_S3_polyR_add (n := n) (by omega)
  refine ⟨hterm, ?_⟩
  have hsub : (4 * n - 6) * 4 ^ n + 6 * 4 ^ n = 4 * n * 4 ^ n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  omega

lemma polyR_natDegree_expanded (n : ℕ) :
    (polyR n).natDegree = 2 * 4 ^ n - 2 ^ n - 1 := by
  rw [polyR_natDegree, pow_succ', Nat.sub_mul, one_mul, mul_add, mul_one]
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h4 : 2 ^ n * (2 * 2 ^ n) = 2 * 4 ^ n := by
    rw [← two_pow_mul_two_pow]; ring
  rw [h4]
  have hge : 2 * 2 ^ n + 1 ≤ 2 * 4 ^ n + 2 ^ n := by
    have : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
    omega
  omega

/-- **Exact shortcut stopping time `T1` of `R_n`** (`n ≥ 1`):
`t_min(R_n, T1) = (4n - 4) * 4^n + 7 * 2^n - 1`. -/
theorem stopTime_T1_polyR {n : ℕ} (hn : 1 ≤ n) :
    Terminates T1 (polyR n) ∧
    stopTime T1 (polyR n) = (4 * n - 4) * 4 ^ n + 7 * 2 ^ n - 1 := by
  have hodd : (polyR n).coeff 0 = 1 := polyQ_coeff_zero (n + 1) _
  obtain ⟨hterm, hdual⟩ := stopTime_T1_eq_S3_add_natDegree hodd
  refine ⟨hterm, ?_⟩
  rw [hdual, show (polyR n).reverse = polyR n from reverse_polyQ (n + 1) _,
    polyR_natDegree_expanded]
  have hS3 := (stopTime_S3_polyR_add hn).2
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h4 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
  have hsub : (4 * n - 4) * 4 ^ n + 4 * 4 ^ n = 4 * n * 4 ^ n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- **Exact standard Collatz stopping time `T` of `R_n`** (`n ≥ 1`, subtraction-free additive form):
`t_min(R_n, T) + 10 * 4^n + 1 = 8 * n * 4^n + 15 * 2^n`. -/
theorem stopTime_T_polyR_add {n : ℕ} (hn : 1 ≤ n) :
    Terminates T (polyR n) ∧
    stopTime T (polyR n) + 10 * 4 ^ n + 1 = 8 * n * 4 ^ n + 15 * 2 ^ n := by
  have hodd : (polyR n).coeff 0 = 1 := polyQ_coeff_zero (n + 1) _
  obtain ⟨hterm, hdual⟩ := stopTime_T_eq_two_mul_S3_add_natDegree hodd
  refine ⟨hterm, ?_⟩
  rw [hdual, show (polyR n).reverse = polyR n from reverse_polyQ (n + 1) _,
    polyR_natDegree_expanded]
  have hS3 := (stopTime_S3_polyR_add hn).2
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h4 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
  have h2n : 2 * (4 * n * 4 ^ n) = 8 * n * 4 ^ n := by ring
  omega

/-- **Exact standard Collatz stopping time `T` of `R_n`** (`n ≥ 2`):
`t_min(R_n, T) = (8n - 10) * 4^n + 15 * 2^n - 1`. -/
theorem stopTime_T_polyR {n : ℕ} (hn : 2 ≤ n) :
    Terminates T (polyR n) ∧
    stopTime T (polyR n) = (8 * n - 10) * 4 ^ n + 15 * 2 ^ n - 1 := by
  have hodd : (polyR n).coeff 0 = 1 := polyQ_coeff_zero (n + 1) _
  obtain ⟨hterm, hdual⟩ := stopTime_T_eq_two_mul_S3_add_natDegree hodd
  refine ⟨hterm, ?_⟩
  rw [hdual, show (polyR n).reverse = polyR n from reverse_polyQ (n + 1) _,
    polyR_natDegree_expanded, (stopTime_S3_polyR hn).2]
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h4 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
  have hsub1 : (4 * n - 6) * 4 ^ n + 6 * 4 ^ n = 4 * n * 4 ^ n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have hsub2 : (8 * n - 10) * 4 ^ n + 10 * 4 ^ n = 8 * n * 4 ^ n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have h2n : 2 * (4 * n * 4 ^ n) = 8 * n * 4 ^ n := by ring
  omega

end PolyCollatz
