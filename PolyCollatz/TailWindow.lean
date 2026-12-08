import PolyCollatz.Basic
import PolyCollatz.Truncation
import PolyCollatz.LucasBlock
import PolyCollatz.BlockZero
import PolyCollatz.TailMonomial

/-!
# Tail-Window Exact Recurrence for `Q(n, 2^k - 2^j)`

This module proves the exact tail-window collapse theorem:
For all `1 ≤ j`, `j + 2 ≤ k`, `k ≤ n`,
`S3^[2^(n + k)] (polyQ n (2^k - 2^j)) = polyQ n (2^k - 2^(j + 1))`.
-/

open Polynomial

namespace PolyCollatz

/-- Deficit function `δ(d)` such that `deg(S3^[a*N](Q(n, m))) = C*N + C - deficit (K - a)`. -/
def deficit (d : ℕ) : ℕ :=
  if d = 0 then 0
  else
    let R := 2 ^ (Nat.log 2 d)
    if d = 2 * R - 1 then 0 else 2 * R - d

lemma deficit_zero : deficit 0 = 0 := by simp [deficit]

lemma deficit_two_pow_sub_one {r : ℕ} (hr : 1 ≤ r) : deficit (2 ^ r - 1) = 0 := by
  have h2r : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    simpa using this
  have hne : 2 ^ r - 1 ≠ 0 := by omega
  have hlog : Nat.log 2 (2 ^ r - 1) = r - 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · have : 2 ^ (r - 1) + 2 ^ (r - 1) = 2 ^ r := by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_rhs => rw [hr1, pow_succ]
        ring
      have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
      omega
    · have : r - 1 + 1 = r := by omega
      rw [this]; omega
  unfold deficit
  rw [ite_eq_right hne, hlog]
  dsimp only
  have h2R : 2 * 2 ^ (r - 1) = 2 ^ r := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv_rhs => rw [hr1, pow_succ']
  rw [h2R, ite_eq_left rfl]

lemma deficit_pred_of_gt {d r : ℕ} (hR : 2 ^ r < d) (hlt : d < 2 * 2 ^ r) :
    deficit (d - 1) = 2 * 2 ^ r - d + 1 := by
  have hne : d - 1 ≠ 0 := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hlog : Nat.log 2 (d - 1) = r := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]; omega
  unfold deficit
  rw [ite_eq_right hne, hlog]
  dsimp only
  rw [ite_eq_right (by omega)]
  omega

lemma deficit_pred_of_eq {r : ℕ} : deficit (2 ^ r - 1) = 0 := by
  by_cases hr : r = 0
  · subst hr; simp [deficit]
  · exact deficit_two_pow_sub_one (by omega)

/-! ### Part 1: Exact `EBlock` and `HBlock` 2-monomial identities at `b = d` -/

/-- Uniform decomposition of `EBlock (2^k - d) (2*2^j - 2*d)` valid for both `d = 2^r` and `d > 2^r`. -/
lemma EBlock_decomp {k j r d : ℕ} (hjk : j + 2 ≤ k)
    (hrj : r + 1 ≤ j) (hR_le : 2 ^ r ≤ d) (hd_lt : d < 2 * 2 ^ r) :
    EBlock (2 ^ k - d) (2 * 2 ^ j - 2 * d) =
      (X + 1 : (ZMod 2)[X]) ^ (2 ^ j - d) +
      X ^ (2 ^ j) *
        (((X + 1 : (ZMod 2)[X]) ^ (2 ^ j - 2 * 2 ^ r) + X ^ (2 ^ j - 2 * 2 ^ r)) *
          (X + 1 : (ZMod 2)[X]) ^ (2 * 2 ^ r - d)) := by
  have hR1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have hJK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have ha_block : 2 ^ k - d = (2 ^ (k - j) - 1) * 2 ^ j + (2 ^ j - d) := by
    have hmul : (2 ^ (k - j) - 1) * 2 ^ j = 2 ^ k - 2 ^ j := by
      rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hmul]; omega
  have h2R : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
  have hJd_block : 2 ^ j - d = (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) + (2 * 2 ^ r - d) := by
    have hmul : (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) = 2 ^ j - 2 * 2 ^ r := by
      rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hrj, h2R]
    rw [hmul]; omega
  have hdisj_prod :
      ((X + 1 : (ZMod 2)[X]) ^ (2 ^ j - 2 * 2 ^ r) + X ^ (2 ^ j - 2 * 2 ^ r)) *
        (X + 1 : (ZMod 2)[X]) ^ (2 * 2 ^ r - d) =
      (X + 1 : (ZMod 2)[X]) ^ (2 ^ j - d) +
        X ^ (2 ^ j - 2 * 2 ^ r) * (X + 1 : (ZMod 2)[X]) ^ (2 * 2 ^ r - d) := by
    rw [add_mul, ← pow_add, show 2 ^ j - 2 * 2 ^ r + (2 * 2 ^ r - d) = 2 ^ j - d by omega]
  rw [hdisj_prod]
  ext v
  rw [coeff_EBlock, coeff_add, coeff_one_add_X_pow, coeff_X_pow_mul']
  by_cases hvJ : v < 2 ^ j
  · have hR0 : (if 2 ^ j ≤ v then
        ((X + 1 : (ZMod 2)[X]) ^ (2 ^ j - d) +
          X ^ (2 ^ j - 2 * 2 ^ r) * (X + 1) ^ (2 * 2 ^ r - d)).coeff (v - 2 ^ j) else 0) = 0 :=
      ite_eq_right (by omega)
    rw [hR0, add_zero]
    have hsub_iff : v &&& (2 ^ k - d) = v ↔ v &&& (2 ^ j - d) = v := by
      rw [ha_block, submask_block_iff (r := j) (by omega),
        Nat.div_eq_of_lt hvJ, Nat.mod_eq_of_lt hvJ, Nat.zero_and, eq_self_iff_true, true_and]
    by_cases hmask : v &&& (2 ^ j - d) = v
    · have hle : v ≤ 2 ^ j - d := submask_le hmask
      rw [ite_eq_left ⟨by omega, hsub_iff.mpr hmask⟩, ite_eq_left hmask]
    · rw [ite_eq_right (fun h => hmask (hsub_iff.mp h.2)), ite_eq_right hmask]
  · by_cases hv2J : v < 2 * 2 ^ j
    · set w := v - 2 ^ j
      have hw_lt : w < 2 ^ j := by omega
      have hfirst : (if v &&& (2 ^ j - d) = v then (1 : ZMod 2) else 0) = 0 := by
        rw [ite_eq_right]
        intro h; have := submask_le h; omega
      have hR1_eq : (if 2 ^ j ≤ v then
          ((X + 1 : (ZMod 2)[X]) ^ (2 ^ j - d) +
            X ^ (2 ^ j - 2 * 2 ^ r) * (X + 1) ^ (2 * 2 ^ r - d)).coeff (v - 2 ^ j) else 0) =
          (if w &&& (2 ^ j - d) = w then 1 else 0) +
          (if 2 ^ j - 2 * 2 ^ r ≤ w then
            ((X + 1 : (ZMod 2)[X]) ^ (2 * 2 ^ r - d)).coeff (w - (2 ^ j - 2 * 2 ^ r)) else 0) := by
        rw [ite_eq_left (by omega), coeff_add, coeff_one_add_X_pow, coeff_X_pow_mul']
      rw [hfirst, zero_add, hR1_eq]
      have hsub_v : v &&& (2 ^ k - d) = v ↔ w &&& (2 ^ j - d) = w := by
        have hv_eq : v = 1 * 2 ^ j + w := by omega
        have h4 : 4 ≤ 2 ^ (k - j) := by
          have : 2 ^ 2 ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        conv_lhs => rw [hv_eq, ha_block]
        rw [submask_block_mul_add hw_lt (by omega), submask_two_pow_sub_one]
        simp [show 1 < 2 ^ (k - j) by omega]
      by_cases hw_lt2 : w < 2 ^ j - 2 * 2 ^ r
      · have hR2_0 : (if 2 ^ j - 2 * 2 ^ r ≤ w then
            ((X + 1 : (ZMod 2)[X]) ^ (2 * 2 ^ r - d)).coeff (w - (2 ^ j - 2 * 2 ^ r)) else 0) = 0 :=
          ite_eq_right (by omega)
        rw [hR2_0, add_zero]
        by_cases hmask : w &&& (2 ^ j - d) = w
        · have hw_lt_2d : w < 2 ^ j - 2 * d := by
            have hmask' : w &&& ((2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) + (2 * 2 ^ r - d)) = w := by
              rwa [← hJd_block]
            have hblk := (submask_block_iff (r := r + 1) (by rw [h2R]; omega)).mp hmask'
            have hmod_le : w % 2 ^ (r + 1) ≤ 2 * 2 ^ r - d := submask_le hblk.2
            have h2R_dvd : 2 * 2 ^ r ∣ 2 ^ j - 2 * 2 ^ r := by
              rw [← h2R]; exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) (dvd_refl _)
            have hmul_eq := Nat.div_mul_cancel h2R_dvd
            have hdiv_lt : w / (2 * 2 ^ r) < (2 ^ j - 2 * 2 ^ r) / (2 * 2 ^ r) := by
              have hdm := Nat.div_add_mod w (2 * 2 ^ r)
              rw [mul_comm (2 * 2 ^ r)] at hdm
              by_contra hge; push Not at hge
              have : (2 ^ j - 2 * 2 ^ r) / (2 * 2 ^ r) * (2 * 2 ^ r) ≤
                  w / (2 * 2 ^ r) * (2 * 2 ^ r) :=
                Nat.mul_le_mul_right (2 * 2 ^ r) hge
              omega
            have hmul_le : (w / (2 * 2 ^ r) + 1) * (2 * 2 ^ r) ≤ 2 ^ j - 2 * 2 ^ r := by
              calc (w / (2 * 2 ^ r) + 1) * (2 * 2 ^ r)
                  ≤ (2 ^ j - 2 * 2 ^ r) / (2 * 2 ^ r) * (2 * 2 ^ r) :=
                    Nat.mul_le_mul_right _ hdiv_lt
                _ = 2 ^ j - 2 * 2 ^ r := hmul_eq
            rw [add_mul, one_mul] at hmul_le
            have hdm := Nat.div_add_mod w (2 * 2 ^ r)
            rw [mul_comm (2 * 2 ^ r)] at hdm
            rw [h2R] at hmod_le
            omega
          rw [ite_eq_left ⟨by omega, hsub_v.mpr hmask⟩, ite_eq_left hmask]
        · rw [ite_eq_right (fun h => hmask (hsub_v.mp h.2)), ite_eq_right hmask]
      · have hLHS0 : ¬ (v < 2 * 2 ^ j - 2 * d ∧ v &&& (2 ^ k - d) = v) := by omega
        have hR2_eq : (if 2 ^ j - 2 * 2 ^ r ≤ w then
            ((X + 1 : (ZMod 2)[X]) ^ (2 * 2 ^ r - d)).coeff (w - (2 ^ j - 2 * 2 ^ r)) else 0) =
            if (w - (2 ^ j - 2 * 2 ^ r)) &&& (2 * 2 ^ r - d) = w - (2 ^ j - 2 * 2 ^ r) then 1 else 0 := by
          rw [ite_eq_left (by omega), coeff_one_add_X_pow]
        rw [ite_eq_right hLHS0, hR2_eq]
        have hiff_cancel : w &&& (2 ^ j - d) = w ↔
            (w - (2 ^ j - 2 * 2 ^ r)) &&& (2 * 2 ^ r - d) = w - (2 ^ j - 2 * 2 ^ r) := by
          have hmul : (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) = 2 ^ j - 2 * 2 ^ r := by
            rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hrj, h2R]
          have hw_eq : w = (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) + (w - (2 ^ j - 2 * 2 ^ r)) := by
            omega
          conv_lhs => rw [hw_eq, hJd_block]
          rw [submask_block_mul_add (by rw [h2R]; omega) (by rw [h2R]; omega), Nat.and_self,
            eq_self_iff_true, true_and]
        by_cases hc : (w - (2 ^ j - 2 * 2 ^ r)) &&& (2 * 2 ^ r - d) = w - (2 ^ j - 2 * 2 ^ r)
        · rw [ite_eq_left (hiff_cancel.mpr hc), ite_eq_left hc, zmod2_add_self]
        · rw [ite_eq_right (fun h => hc (hiff_cancel.mp h)), ite_eq_right hc, add_zero]
    · have hL0 : (if v < 2 * 2 ^ j - 2 * d ∧ v &&& (2 ^ k - d) = v then (1 : ZMod 2) else 0) = 0 :=
        ite_eq_right (by omega)
      have hR1_0 : (if v &&& (2 ^ j - d) = v then (1 : ZMod 2) else 0) = 0 := by
        rw [ite_eq_right]; intro h; have := submask_le h; omega
      have hR2_0 : (if 2 ^ j ≤ v then
          ((X + 1 : (ZMod 2)[X]) ^ (2 ^ j - d) +
            X ^ (2 ^ j - 2 * 2 ^ r) * (X + 1) ^ (2 * 2 ^ r - d)).coeff (v - 2 ^ j) else 0) = 0 := by
        rw [ite_eq_left (by omega), coeff_add, coeff_one_add_X_pow, coeff_X_pow_mul']
        have h1 : (if (v - 2 ^ j) &&& (2 ^ j - d) = v - 2 ^ j then (1 : ZMod 2) else 0) = 0 := by
          rw [ite_eq_right]; intro h; have := submask_le h; omega
        have h2 : (if 2 ^ j - 2 * 2 ^ r ≤ v - 2 ^ j then
            ((X + 1 : (ZMod 2)[X]) ^ (2 * 2 ^ r - d)).coeff (v - 2 ^ j - (2 ^ j - 2 * 2 ^ r))
            else 0) = 0 := by
          by_cases h : 2 ^ j - 2 * 2 ^ r ≤ v - 2 ^ j
          · rw [ite_eq_left h, coeff_one_add_X_pow, ite_eq_right]
            intro hm; have := submask_le hm; omega
          · rw [ite_eq_right h]
        rw [h1, h2, add_zero]
      rw [hL0, hR1_0, hR2_0, add_zero]

/-- **Master `EBlock` Identity**: `(X + 1)^d * EBlock (2^k - d) (2*2^j - 2*d) = 1 + X^(2*2^j - 2*2^r)`. -/
theorem EBlock_mul_pow_d {k j r d : ℕ} (hjk : j + 2 ≤ k)
    (hrj : r + 1 ≤ j) (hR_le : 2 ^ r ≤ d) (hd_lt : d < 2 * 2 ^ r) :
    (X + 1 : (ZMod 2)[X]) ^ d * EBlock (2 ^ k - d) (2 * 2 ^ j - 2 * d) =
      1 + X ^ (2 * 2 ^ j - 2 * 2 ^ r) := by
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  rw [EBlock_decomp hjk hrj hR_le hd_lt, mul_add]
  have h1 : (X + 1 : (ZMod 2)[X]) ^ d * (X + 1) ^ (2 ^ j - d) = X ^ (2 ^ j) + 1 := by
    rw [← pow_add, show d + (2 ^ j - d) = 2 ^ j by omega, one_add_X_pow_two_pow]
  have h2_inner :
      ((X + 1 : (ZMod 2)[X]) ^ (2 ^ j - 2 * 2 ^ r) + X ^ (2 ^ j - 2 * 2 ^ r)) *
        ((X + 1 : (ZMod 2)[X]) ^ d * (X + 1) ^ (2 * 2 ^ r - d)) =
      1 + X ^ (2 ^ j - 2 * 2 ^ r) := by
    rw [← pow_add, show d + (2 * 2 ^ r - d) = 2 ^ (r + 1) by rw [pow_succ']; omega, add_mul,
      ← pow_add, show 2 ^ j - 2 * 2 ^ r + 2 ^ (r + 1) = 2 ^ j by rw [pow_succ']; omega,
      one_add_X_pow_two_pow j, one_add_X_pow_two_pow (r + 1), mul_add, mul_one, ← pow_add,
      show 2 ^ j - 2 * 2 ^ r + 2 ^ (r + 1) = 2 ^ j by rw [pow_succ']; omega]
    have hcancel : (X : (ZMod 2)[X]) ^ (2 ^ j) + 1 + (X ^ (2 ^ j) + X ^ (2 ^ j - 2 * 2 ^ r)) =
        (X ^ (2 ^ j) + X ^ (2 ^ j)) + (1 + X ^ (2 ^ j - 2 * 2 ^ r)) := by ring
    rw [hcancel, poly_add_self, zero_add]
  have h2 : (X + 1 : (ZMod 2)[X]) ^ d *
      (X ^ (2 ^ j) * (((X + 1) ^ (2 ^ j - 2 * 2 ^ r) + X ^ (2 ^ j - 2 * 2 ^ r)) *
        (X + 1) ^ (2 * 2 ^ r - d))) =
      X ^ (2 ^ j) * (1 + X ^ (2 ^ j - 2 * 2 ^ r)) := by
    calc (X + 1 : (ZMod 2)[X]) ^ d *
          (X ^ (2 ^ j) * (((X + 1) ^ (2 ^ j - 2 * 2 ^ r) + X ^ (2 ^ j - 2 * 2 ^ r)) *
            (X + 1) ^ (2 * 2 ^ r - d)))
        = X ^ (2 ^ j) * (((X + 1) ^ (2 ^ j - 2 * 2 ^ r) + X ^ (2 ^ j - 2 * 2 ^ r)) *
            ((X + 1) ^ d * (X + 1) ^ (2 * 2 ^ r - d))) := by ring
      _ = X ^ (2 ^ j) * (1 + X ^ (2 ^ j - 2 * 2 ^ r)) := by rw [h2_inner]
  rw [h1, h2, mul_add, mul_one, ← pow_add,
    show 2 ^ j + (2 ^ j - 2 * 2 ^ r) = 2 * 2 ^ j - 2 * 2 ^ r by omega]
  have hfin : (X : (ZMod 2)[X]) ^ (2 ^ j) + 1 + (X ^ (2 ^ j) + X ^ (2 * 2 ^ j - 2 * 2 ^ r)) =
      (X ^ (2 ^ j) + X ^ (2 ^ j)) + (1 + X ^ (2 * 2 ^ j - 2 * 2 ^ r)) := by ring
  rw [hfin, poly_add_self, zero_add]

/-- Exact 2-monomial formula for Block `C` at `b = d`:
`(X + 1)^d * HBlock a m C = X^(2*d - 2*R) + X^(K - 2*J + 2*d)`. -/
theorem HBlock_mul_pow_d_C {k j r d : ℕ} (hjk : j + 2 ≤ k)
    (hrj : r + 1 ≤ j) (hR_le : 2 ^ r ≤ d) (hd_lt : d < 2 * 2 ^ r) :
    (X + 1 : (ZMod 2)[X]) ^ d * HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d) =
      X ^ (2 * d - 2 * 2 ^ r) + X ^ (2 ^ k - 2 * 2 ^ j + 2 * d) := by
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hXne : (X : (ZMod 2)[X]) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (2 * 2 ^ j - 2 * d) hXne)
  have hL : (2 ^ k - d) - (2 ^ k - 2 * 2 ^ j + d) = 2 * 2 ^ j - 2 * d := by omega
  have hmul : X ^ (2 * 2 ^ j - 2 * d) * ((X + 1 : (ZMod 2)[X]) ^ d *
      HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d)) =
      (X + 1 : (ZMod 2)[X]) ^ d * (X ^ ((2 ^ k - d) - (2 ^ k - 2 * 2 ^ j + d)) *
      HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d)) := by rw [hL]; ring
  rw [hmul, X_pow_mul_HBlock (by omega) (by omega), hL, mul_add, ← pow_add,
    show d + (2 ^ k - d) = 2 ^ k by omega, one_add_X_pow_two_pow k,
    EBlock_mul_pow_d hjk hrj hR_le hd_lt]
  have hlhs : (X : (ZMod 2)[X]) ^ (2 ^ k) + 1 + (1 + X ^ (2 * 2 ^ j - 2 * 2 ^ r)) =
      (1 + 1) + (X ^ (2 * 2 ^ j - 2 * 2 ^ r) + X ^ (2 ^ k)) := by ring
  rw [hlhs, poly_add_self, zero_add, mul_add, ← pow_add, ← pow_add]
  congr 2 <;> omega

/-- Helper: `2*2^r < 2^j → 4*2^r ≤ 2^j`. -/
private lemma four_mul_pow_le_of_two_mul_lt {r j : ℕ} (h : 2 * 2 ^ r < 2 ^ j) :
    4 * 2 ^ r ≤ 2 ^ j := by
  have hrj : r + 2 ≤ j := by
    by_contra hlt
    have : j ≤ r + 1 := by omega
    have hle : 2 ^ j ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) this
    rw [pow_succ'] at hle
    omega
  have : 2 ^ (r + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
  have hpow : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
  omega

/-- Submask check at `2*2^j - 2*d` for `a = 2^k - d`: true iff `d = 2^r`! -/
lemma submask_L_C_iff {k j r d : ℕ} (hjk : j + 2 ≤ k)
    (hrj : r + 1 ≤ j) (hR_le : 2 ^ r ≤ d) (hd_lt : d < 2 * 2 ^ r) :
    (2 * 2 ^ j - 2 * d) &&& (2 ^ k - d) = 2 * 2 ^ j - 2 * d ↔ d = 2 ^ r := by
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have ha_block : 2 ^ k - d = (2 ^ (k - j) - 1) * 2 ^ j + (2 ^ j - d) := by
    have : (2 ^ (k - j) - 1) * 2 ^ j = 2 ^ k - 2 ^ j := by
      rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]; omega
  have h2R : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
  constructor
  · intro hmask
    by_contra hne
    have hgt : 2 ^ r < d := by omega
    by_cases h2dJ : 2 * d ≤ 2 ^ j
    · rw [ha_block, submask_block_iff (r := j) (by omega)] at hmask
      have hrem : (2 * 2 ^ j - 2 * d) % 2 ^ j = 2 ^ j - 2 * d := by
        have : 2 * 2 ^ j - 2 * d = 1 * 2 ^ j + (2 ^ j - 2 * d) := by omega
        rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hrem] at hmask
      have hsub := hmask.2
      have hJd_blk : 2 ^ j - d = (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) + (2 * 2 ^ r - d) := by
        have : (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) = 2 ^ j - 2 * 2 ^ r := by
          rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hrj, h2R]
        rw [this]; omega
      rw [hJd_blk, submask_block_iff (r := r + 1) (by rw [h2R]; omega)] at hsub
      have h4RJ : 4 * 2 ^ r ≤ 2 ^ j := four_mul_pow_le_of_two_mul_lt (by omega)
      have hmod2 : (2 ^ j - 2 * d) % 2 ^ (r + 1) = 4 * 2 ^ r - 2 * d := by
        have hdvd : 2 ^ (r + 1) ∣ 2 ^ j - 4 * 2 ^ r := by
          have h1 : 2 ^ (r + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
          have h2 : 2 ^ (r + 1) ∣ 4 * 2 ^ r := by rw [h2R]; exact ⟨2, by ring⟩
          exact Nat.dvd_sub h1 h2
        obtain ⟨c, hc⟩ := hdvd
        have hsplit : 2 ^ j - 2 * d = c * 2 ^ (r + 1) + (4 * 2 ^ r - 2 * d) := by
          rw [mul_comm c, ← hc]; omega
        rw [hsplit, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [h2R]; omega)]
      rw [hmod2] at hsub
      have hle := submask_le hsub.2
      omega
    · rw [ha_block, submask_block_iff (r := j) (by omega),
        Nat.mod_eq_of_lt (by omega)] at hmask
      have hle := submask_le hmask.2
      omega
  · intro hd_eq
    subst hd_eq
    have h4 : 4 ≤ 2 ^ (k - j) := by
      have : 2 ^ 2 ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have h2JR_eq : 2 * 2 ^ j - 2 * 2 ^ r = 1 * 2 ^ j + (2 ^ j - 2 * 2 ^ r) := by omega
    conv_lhs => lhs; rw [h2JR_eq]
    conv_rhs => rw [h2JR_eq]
    conv_lhs => rhs; rw [ha_block]
    rw [submask_block_mul_add (by omega) (by omega), submask_two_pow_sub_one]
    refine ⟨by omega, ?_⟩
    have hJR_blk : 2 ^ j - 2 ^ r = (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) + 2 ^ r := by
      have : (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) = 2 ^ j - 2 * 2 ^ r := by
        rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hrj, h2R]
      rw [this]; omega
    have hJ2R_blk : 2 ^ j - 2 * 2 ^ r = (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) + 0 := by
      rw [add_zero, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hrj, h2R]
    conv_lhs => lhs; rw [hJ2R_blk]
    conv_rhs => rw [hJ2R_blk]
    conv_lhs => rhs; rw [hJR_blk]
    rw [submask_block_mul_add (by positivity) (by rw [h2R]; omega)]
    exact ⟨Nat.and_self _, Nat.zero_and _⟩

/-- For `d > 2^r`, `2*2^j - 2*d + 1` is also NOT a submask of `2^k - d`. -/
lemma not_submask_L_C_succ {k j r d : ℕ} (hjk : j + 2 ≤ k)
    (hrj : r + 1 ≤ j) (hR_lt : 2 ^ r < d) (hd_lt : d < 2 * 2 ^ r) :
    ¬ ((2 * 2 ^ j - 2 * d + 1) &&& (2 ^ k - d) = 2 * 2 ^ j - 2 * d + 1) := by
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have ha_block : 2 ^ k - d = (2 ^ (k - j) - 1) * 2 ^ j + (2 ^ j - d) := by
    have : (2 ^ (k - j) - 1) * 2 ^ j = 2 ^ k - 2 ^ j := by
      rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]; omega
  intro hmask
  rw [ha_block, submask_block_iff (r := j) (by omega)] at hmask
  by_cases h2dJ : 2 * d ≤ 2 ^ j + 1
  · by_cases h2dJ' : 2 * d ≤ 2 ^ j
    · have hrem : (2 * 2 ^ j - 2 * d + 1) % 2 ^ j = 2 ^ j - 2 * d + 1 := by
        have : 2 * 2 ^ j - 2 * d + 1 = 1 * 2 ^ j + (2 ^ j - 2 * d + 1) := by omega
        rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hrem] at hmask
      have hsub := hmask.2
      have h2R : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      have hJd_blk : 2 ^ j - d = (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) + (2 * 2 ^ r - d) := by
        have : (2 ^ (j - (r + 1)) - 1) * 2 ^ (r + 1) = 2 ^ j - 2 * 2 ^ r := by
          rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hrj, h2R]
        rw [this]; omega
      rw [hJd_blk, submask_block_iff (r := r + 1) (by rw [h2R]; omega)] at hsub
      have h4RJ : 4 * 2 ^ r ≤ 2 ^ j := four_mul_pow_le_of_two_mul_lt (by omega)
      have hmod2 : (2 ^ j - 2 * d + 1) % 2 ^ (r + 1) = 4 * 2 ^ r - 2 * d + 1 := by
        have hdvd : 2 ^ (r + 1) ∣ 2 ^ j - 4 * 2 ^ r := by
          have h1 : 2 ^ (r + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
          have h2 : 2 ^ (r + 1) ∣ 4 * 2 ^ r := by rw [h2R]; exact ⟨2, by ring⟩
          exact Nat.dvd_sub h1 h2
        obtain ⟨c, hc⟩ := hdvd
        have hsplit : 2 ^ j - 2 * d + 1 = c * 2 ^ (r + 1) + (4 * 2 ^ r - 2 * d + 1) := by
          rw [mul_comm c, ← hc]; omega
        rw [hsplit, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [h2R]; omega)]
      rw [hmod2] at hsub
      have hle := submask_le hsub.2
      omega
    · have hJeven : 2 ^ j % 2 = 0 := by
        have : 2 ^ 1 ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
        exact Nat.mod_eq_zero_of_dvd (by simpa using this)
      omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hmask
    have hle := submask_le hmask.2
    omega

lemma EBlock_succ (a L : ℕ) :
    EBlock a (L + 1) = EBlock a L + if L &&& a = L then X ^ L else 0 := by
  unfold EBlock
  rw [Finset.sum_range_succ]

/-- Exact 2-monomial formula for Block `C - 1` when `d = 2^r`. -/
theorem HBlock_mul_pow_d_C_sub_one_eq {k j r : ℕ} (hjk : j + 2 ≤ k) (hrj : r + 1 ≤ j) :
    (X + 1 : (ZMod 2)[X]) ^ (2 ^ r) *
        HBlock (2 ^ k - 2 ^ r) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + 2 ^ r - 1) =
      X ^ (2 ^ r - 1) + X ^ (2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r - 1) := by
  have hR1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hXne : (X : (ZMod 2)[X]) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (2 * 2 ^ j - 2 * 2 ^ r + 1) hXne)
  have hL : (2 ^ k - 2 ^ r) - (2 ^ k - 2 * 2 ^ j + 2 ^ r - 1) = 2 * 2 ^ j - 2 * 2 ^ r + 1 := by
    omega
  have hmul : X ^ (2 * 2 ^ j - 2 * 2 ^ r + 1) * ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) *
      HBlock (2 ^ k - 2 ^ r) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + 2 ^ r - 1)) =
      (X + 1 : (ZMod 2)[X]) ^ (2 ^ r) * (X ^ ((2 ^ k - 2 ^ r) - (2 ^ k - 2 * 2 ^ j + 2 ^ r - 1)) *
      HBlock (2 ^ k - 2 ^ r) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + 2 ^ r - 1)) := by rw [hL]; ring
  have hmask : (2 * 2 ^ j - 2 * 2 ^ r) &&& (2 ^ k - 2 ^ r) = 2 * 2 ^ j - 2 * 2 ^ r :=
    (submask_L_C_iff hjk hrj le_rfl (by omega)).mpr rfl
  rw [hmul, X_pow_mul_HBlock (by omega) (by omega), hL, EBlock_succ, ite_eq_left hmask,
    mul_add, mul_add, ← pow_add, show 2 ^ r + (2 ^ k - 2 ^ r) = 2 ^ k by omega,
    one_add_X_pow_two_pow k, EBlock_mul_pow_d hjk hrj le_rfl (by omega),
    one_add_X_pow_two_pow r, add_mul, one_mul, ← pow_add,
    show 2 ^ r + (2 * 2 ^ j - 2 * 2 ^ r) = 2 * 2 ^ j - 2 ^ r by omega]
  have hsimp : (X : (ZMod 2)[X]) ^ (2 ^ k) + 1 + ((1 + X ^ (2 * 2 ^ j - 2 * 2 ^ r)) +
      (X ^ (2 * 2 ^ j - 2 ^ r) + X ^ (2 * 2 ^ j - 2 * 2 ^ r))) =
      (1 + 1) + (X ^ (2 * 2 ^ j - 2 * 2 ^ r) + X ^ (2 * 2 ^ j - 2 * 2 ^ r)) +
      (X ^ (2 * 2 ^ j - 2 ^ r) + X ^ (2 ^ k)) := by ring
  rw [hsimp, poly_add_self, poly_add_self, zero_add, zero_add, mul_add, ← pow_add, ← pow_add]
  congr 2 <;> omega

/-- Exact 2-monomial formula for Block `C - 1` when `d > 2^r`. -/
theorem HBlock_mul_pow_d_C_sub_one_gt {k j r d : ℕ} (hjk : j + 2 ≤ k)
    (hrj : r + 1 ≤ j) (hR_lt : 2 ^ r < d) (hd_lt : d < 2 * 2 ^ r) :
    (X + 1 : (ZMod 2)[X]) ^ d *
        HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d - 1) =
      X ^ (2 * d - 2 * 2 ^ r - 1) + X ^ (2 ^ k - 2 * 2 ^ j + 2 * d - 1) := by
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hXne : (X : (ZMod 2)[X]) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (2 * 2 ^ j - 2 * d + 1) hXne)
  have hL : (2 ^ k - d) - (2 ^ k - 2 * 2 ^ j + d - 1) = 2 * 2 ^ j - 2 * d + 1 := by omega
  have hmul : X ^ (2 * 2 ^ j - 2 * d + 1) * ((X + 1 : (ZMod 2)[X]) ^ d *
      HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d - 1)) =
      (X + 1 : (ZMod 2)[X]) ^ d * (X ^ ((2 ^ k - d) - (2 ^ k - 2 * 2 ^ j + d - 1)) *
      HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d - 1)) := by rw [hL]; ring
  have hnot : ¬ ((2 * 2 ^ j - 2 * d) &&& (2 ^ k - d) = 2 * 2 ^ j - 2 * d) := by
    rw [submask_L_C_iff hjk hrj (le_of_lt hR_lt) hd_lt]; omega
  rw [hmul, X_pow_mul_HBlock (by omega) (by omega), hL, EBlock_succ, ite_eq_right hnot,
    add_zero, mul_add, ← pow_add, show d + (2 ^ k - d) = 2 ^ k by omega, one_add_X_pow_two_pow k,
    EBlock_mul_pow_d hjk hrj (le_of_lt hR_lt) hd_lt]
  have hsimp : (X : (ZMod 2)[X]) ^ (2 ^ k) + 1 + (1 + X ^ (2 * 2 ^ j - 2 * 2 ^ r)) =
      (1 + 1) + (X ^ (2 * 2 ^ j - 2 * 2 ^ r) + X ^ (2 ^ k)) := by ring
  rw [hsimp, poly_add_self, zero_add, mul_add, ← pow_add, ← pow_add]
  congr 2 <;> omega

/-- Exact 2-monomial formula for Block `C - 2` when `d > 2^r`. -/
theorem HBlock_mul_pow_d_C_sub_two_gt {k j r d : ℕ} (hjk : j + 2 ≤ k)
    (hrj : r + 1 ≤ j) (hR_lt : 2 ^ r < d) (hd_lt : d < 2 * 2 ^ r) :
    (X + 1 : (ZMod 2)[X]) ^ d *
        HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d - 2) =
      X ^ (2 * d - 2 * 2 ^ r - 2) + X ^ (2 ^ k - 2 * 2 ^ j + 2 * d - 2) := by
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hXne : (X : (ZMod 2)[X]) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (2 * 2 ^ j - 2 * d + 2) hXne)
  have hL : (2 ^ k - d) - (2 ^ k - 2 * 2 ^ j + d - 2) = 2 * 2 ^ j - 2 * d + 2 := by omega
  have hmul : X ^ (2 * 2 ^ j - 2 * d + 2) * ((X + 1 : (ZMod 2)[X]) ^ d *
      HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d - 2)) =
      (X + 1 : (ZMod 2)[X]) ^ d * (X ^ ((2 ^ k - d) - (2 ^ k - 2 * 2 ^ j + d - 2)) *
      HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d - 2)) := by rw [hL]; ring
  have hnot1 : ¬ ((2 * 2 ^ j - 2 * d) &&& (2 ^ k - d) = 2 * 2 ^ j - 2 * d) := by
    rw [submask_L_C_iff hjk hrj (le_of_lt hR_lt) hd_lt]; omega
  have hnot2 : ¬ ((2 * 2 ^ j - 2 * d + 1) &&& (2 ^ k - d) = 2 * 2 ^ j - 2 * d + 1) :=
    not_submask_L_C_succ hjk hrj hR_lt hd_lt
  rw [hmul, X_pow_mul_HBlock (by omega) (by omega), hL,
    show 2 * 2 ^ j - 2 * d + 2 = (2 * 2 ^ j - 2 * d + 1) + 1 by omega, EBlock_succ,
    ite_eq_right hnot2, add_zero, EBlock_succ, ite_eq_right hnot1, add_zero,
    mul_add, ← pow_add, show d + (2 ^ k - d) = 2 ^ k by omega, one_add_X_pow_two_pow k,
    EBlock_mul_pow_d hjk hrj (le_of_lt hR_lt) hd_lt]
  have hsimp : (X : (ZMod 2)[X]) ^ (2 ^ k) + 1 + (1 + X ^ (2 * 2 ^ j - 2 * 2 ^ r)) =
      (1 + 1) + (X ^ (2 * 2 ^ j - 2 * 2 ^ r) + X ^ (2 ^ k)) := by ring
  rw [hsimp, poly_add_self, zero_add, mul_add, ← pow_add, ← pow_add]
  congr 2 <;> omega

/-! ### Part 2: Phase 1 (`b = 0 → d`) -/

/-- Shared submask lemma for Phase 1 jumps:
for `r + 2 ≤ k`, `1 ≤ q < 2^(r+1)`, and `s ≤ 2^(r+1) - q`,
`((2^k - 2^(r+1)) - s) ⪯ (2^k - 2^(r+1)) + q` iff `s = 0` or `s = 2^(r+1) - q`. -/
lemma submask_phase1_iff {k r q s : ℕ}
    (hrk : r + 2 ≤ k) (hq1 : 1 ≤ q) (hq_lt : q < 2 ^ (r + 1)) (hs : s ≤ 2 ^ (r + 1) - q) :
    ((2 ^ k - 2 ^ (r + 1)) - s) &&& ((2 ^ k - 2 ^ (r + 1)) + q) = (2 ^ k - 2 ^ (r + 1)) - s ↔
      s = 0 ∨ s = 2 ^ (r + 1) - q := by
  have h2R_le : 2 * 2 ^ (r + 1) ≤ 2 ^ k := by
    have : 2 ^ (r + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hrk
    have hpow : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
    omega
  have h4 : 2 ≤ 2 ^ (k - (r + 1)) := by
    have : 2 ^ 1 ≤ 2 ^ (k - (r + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hK2R : 2 ^ k - 2 ^ (r + 1) = (2 ^ (k - (r + 1)) - 1) * 2 ^ (r + 1) := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hK4R : 2 ^ k - 2 * 2 ^ (r + 1) = (2 ^ (k - (r + 1)) - 2) * 2 ^ (r + 1) := by
    rw [Nat.sub_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  constructor
  · intro hmask
    by_cases hs0 : s = 0
    · exact Or.inl hs0
    · by_cases hsq : s = 2 ^ (r + 1) - q
      · exact Or.inr hsq
      · exfalso
        rw [hK2R, submask_block_iff (r := r + 1) hq_lt] at hmask
        have hmod := sub_mod_two_pow_of_dvd (A := 2 ^ k - 2 ^ (r + 1)) (x := s) (s := r + 1)
          (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) (dvd_refl _))
          (by omega) (by omega) (by omega)
        rw [← hK2R, hmod] at hmask
        have hle := submask_le hmask.2
        omega
  · rintro (rfl | rfl)
    · rw [Nat.sub_zero]
      have h0 : 2 ^ k - 2 ^ (r + 1) = (2 ^ (k - (r + 1)) - 1) * 2 ^ (r + 1) + 0 := by
        rw [add_zero, hK2R]
      conv_lhs => lhs; rw [h0]
      conv_rhs => rw [h0]
      conv_lhs => rhs; rw [hK2R]
      rw [submask_block_mul_add (by positivity) hq_lt]
      exact ⟨Nat.and_self _, Nat.zero_and _⟩
    · have hsub : 2 ^ k - 2 ^ (r + 1) - (2 ^ (r + 1) - q) =
          (2 ^ (k - (r + 1)) - 2) * 2 ^ (r + 1) + q := by
        rw [← hK4R]; omega
      conv_lhs => lhs; rw [hsub]
      conv_rhs => rw [hsub]
      conv_lhs => rhs; rw [hK2R]
      rw [submask_block_mul_add hq_lt hq_lt, submask_two_pow_sub_one]
      exact ⟨by omega, Nat.and_self _⟩

/-- Exact degree at `t = a * 2^n + d`: drops from `C * 2^n + C - deficit d` to `C * 2^n + 2*(d - 2^r)`. -/
lemma phase1_drop_to_d {n k j a : ℕ}
    (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n)
    (ha1 : 2 ^ k - 2 ^ j + 1 ≤ a) (ha2 : a < 2 ^ k)
    (hdeg0 : (S3^[a * 2 ^ n] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
      (2 * (2 ^ k - 2 ^ j) - a) * 2 ^ n + (2 * (2 ^ k - 2 ^ j) - a) - deficit (2 ^ k - a)) :
    (S3^[a * 2 ^ n + (2 ^ k - a)] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
      (2 * (2 ^ k - 2 ^ j) - a) * 2 ^ n + 2 * ((2 ^ k - a) - 2 ^ (Nat.log 2 (2 ^ k - a))) := by
  set d := 2 ^ k - a
  set r := Nat.log 2 d
  set C := 2 * (2 ^ k - 2 ^ j) - a
  have hJ2 : 2 ≤ 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    simpa using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  have hd_pos : 0 < d := by omega
  have hd_lt_J : d < 2 ^ j := by omega
  have hR_le : 2 ^ r ≤ d := Nat.pow_log_le_self 2 (Nat.ne_of_gt hd_pos)
  have hd_lt_2R : d < 2 * 2 ^ r := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    simpa [pow_succ'] using this
  have hrj : r + 1 ≤ j := by
    have hr_lt : r < j := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hd_pos) hd_lt_J
    omega
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have hC_eq : C = 2 ^ k - 2 * 2 ^ j + d := by omega
  have ha_eq : a = 2 ^ k - d := by omega
  have hm_lt_N : 2 ^ k - 2 ^ j < 2 ^ n := by omega
  have hfinish_at_d : ∀ M, C * 2 ^ n + 2 * (d - 2 ^ r) ≤ M →
      M < C * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d) →
      S3^[a * 2 ^ n + d] (polyQ n (2 ^ k - 2 ^ j)) =
        trunc M ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + d) * polyQ n (2 ^ k - 2 ^ j)) →
      (S3^[a * 2 ^ n + d] (polyQ n (2 ^ k - 2 ^ j))).natDegree = C * 2 ^ n + 2 * (d - 2 ^ r) := by
    intro M hM1 hM2 htr
    rw [htr]
    have hcoeff_C : ∀ u, u < 2 ^ n →
        ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + d) * polyQ n (2 ^ k - 2 ^ j)).coeff (C * 2 ^ n + u) =
          if u = 2 * d - 2 * 2 ^ r ∨ u = 2 ^ k - 2 * 2 ^ j + 2 * d then 1 else 0 := by
      intro u hu
      rw [coeff_one_add_X_pow_mul_polyQ_block hm_lt_N (by omega) hu,
        ite_eq_left (by omega)]
      have hblk_prev : (if 1 ≤ C ∧ C - 1 ≤ a + (2 ^ k - 2 ^ j) then
          ((X + 1 : (ZMod 2)[X]) ^ d * HBlock a (2 ^ k - 2 ^ j) (C - 1)).coeff (2 ^ n + u)
          else 0) = 0 := by
        by_cases h : 1 ≤ C ∧ C - 1 ≤ a + (2 ^ k - 2 ^ j)
        · rw [ite_eq_left h]
          apply coeff_eq_zero_of_natDegree_lt
          have h1 := natDegree_mul_le (p := (X + 1 : (ZMod 2)[X]) ^ d)
            (q := HBlock a (2 ^ k - 2 ^ j) (C - 1))
          have h2 : ((X + 1 : (ZMod 2)[X]) ^ d).natDegree = d := by
            rw [natDegree_pow, natDegree_X_add_one, mul_one]
          have h3 : (HBlock a (2 ^ k - 2 ^ j) (C - 1)).natDegree ≤ C - 1 :=
            le_trans (HBlock_natDegree_le _ _ _) (min_le_left _ _)
          omega
        · rw [ite_eq_right h]
      rw [hblk_prev, add_zero, ha_eq, hC_eq, HBlock_mul_pow_d_C hjk hrj hR_le hd_lt_2R,
        coeff_add, coeff_X_pow, coeff_X_pow]
      have hne : 2 * d - 2 * 2 ^ r ≠ 2 ^ k - 2 * 2 ^ j + 2 * d := by omega
      by_cases h1 : u = 2 * d - 2 * 2 ^ r
      · rw [h1, ite_eq_left rfl, ite_eq_right hne, ite_eq_left (Or.inl rfl), add_zero]
      · by_cases h2 : u = 2 ^ k - 2 * 2 ^ j + 2 * d
        · rw [h2, ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_left (Or.inr rfl), zero_add]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), add_zero]
    apply natDegree_eq_of_trunc_coeff hM1
    · rw [hcoeff_C (2 * (d - 2 ^ r)) (by omega), ite_eq_left (Or.inl (by omega))]
    · intro v hv1 hv2
      have hv_ge : C * 2 ^ n ≤ v := by omega
      set u := v - C * 2 ^ n
      have hv_eq : v = C * 2 ^ n + u := by omega
      have hu_lt : u < 2 ^ n := by omega
      rw [hv_eq, hcoeff_C u hu_lt, ite_eq_right (by omega)]
  have hblockC_high : ∀ b u, b ≤ 1 → b ≤ u → u < 2 ^ n →
      ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + b) * polyQ n (2 ^ k - 2 ^ j)).coeff (C * 2 ^ n + u) =
        if (u + (2 * 2 ^ j - 2 * d)) &&& (a + b) = u + (2 * 2 ^ j - 2 * d) then 1 else 0 := by
    intro b u hb hbu hu
    rw [coeff_one_add_X_pow_mul_polyQ_block hm_lt_N (by omega) hu, ite_eq_left (by omega)]
    have hprev : (if 1 ≤ C ∧ C - 1 ≤ a + (2 ^ k - 2 ^ j) then
        ((X + 1 : (ZMod 2)[X]) ^ b * HBlock a (2 ^ k - 2 ^ j) (C - 1)).coeff (2 ^ n + u)
        else 0) = 0 := by
      by_cases h : 1 ≤ C ∧ C - 1 ≤ a + (2 ^ k - 2 ^ j)
      · rw [ite_eq_left h]
        apply coeff_eq_zero_of_natDegree_lt
        have h1 := natDegree_mul_le (p := (X + 1 : (ZMod 2)[X]) ^ b)
          (q := HBlock a (2 ^ k - 2 ^ j) (C - 1))
        have h2 : ((X + 1 : (ZMod 2)[X]) ^ b).natDegree = b := by
          rw [natDegree_pow, natDegree_X_add_one, mul_one]
        have h3 : (HBlock a (2 ^ k - 2 ^ j) (C - 1)).natDegree ≤ C - 1 :=
          le_trans (HBlock_natDegree_le _ _ _) (min_le_left _ _)
        omega
      · rw [ite_eq_right h]
    rw [hprev, add_zero]
    have hshift : ((X + 1 : (ZMod 2)[X]) ^ b * HBlock a (2 ^ k - 2 ^ j) C).coeff u =
        (X ^ (2 * 2 ^ j - 2 * d) * ((X + 1 : (ZMod 2)[X]) ^ b * HBlock a (2 ^ k - 2 ^ j) C)).coeff
          (u + (2 * 2 ^ j - 2 * d)) := by
      rw [coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel]
    have hL : a - C = 2 * 2 ^ j - 2 * d := by omega
    have hprod_eq : X ^ (2 * 2 ^ j - 2 * d) *
          ((X + 1 : (ZMod 2)[X]) ^ b * HBlock a (2 ^ k - 2 ^ j) C) =
        (X + 1 : (ZMod 2)[X]) ^ (a + b) +
          (X + 1 : (ZMod 2)[X]) ^ b * EBlock a (2 * 2 ^ j - 2 * d) := by
      have h1 : X ^ (2 * 2 ^ j - 2 * d) *
            ((X + 1 : (ZMod 2)[X]) ^ b * HBlock a (2 ^ k - 2 ^ j) C) =
          (X + 1 : (ZMod 2)[X]) ^ b * (X ^ (a - C) * HBlock a (2 ^ k - 2 ^ j) C) := by
        rw [hL]; ring
      rw [h1, X_pow_mul_HBlock (by omega) (by omega), hL, mul_add, ← pow_add, add_comm b a]
    rw [hshift, hprod_eq, coeff_add, coeff_one_add_X_pow]
    have hE0 : ((X + 1 : (ZMod 2)[X]) ^ b * EBlock a (2 * 2 ^ j - 2 * d)).coeff
        (u + (2 * 2 ^ j - 2 * d)) = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : x.1 ≤ b
      · rw [coeff_EBlock, ite_eq_right (by omega), mul_zero]
      · have hdegb : ((X + 1 : (ZMod 2)[X]) ^ b).natDegree = b := by
          rw [natDegree_pow, natDegree_X_add_one, mul_one]
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [hE0, add_zero]
  by_cases hfull : d = 2 * 2 ^ r - 1
  · have hdef0 : deficit d = 0 := by
      unfold deficit
      rw [ite_eq_right (Nat.ne_of_gt hd_pos)]
      dsimp only
      rw [ite_eq_left hfull]
    rw [hdef0, Nat.sub_zero] at hdeg0
    have hS0_ne : S3^[a * 2 ^ n] (polyQ n (2 ^ k - 2 ^ j)) ≠ 0 :=
      S3_iter_ne_zero_of_odd (polyQ_coeff_zero n _) _
    have hC_sub1_coeff :
        ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + 0) * polyQ n (2 ^ k - 2 ^ j)).coeff
          (C * 2 ^ n + (C - 1)) = 1 := by
      rw [hblockC_high 0 (C - 1) (by omega) (by omega) (by omega), add_zero, ite_eq_left]
      have hidx : (C - 1) + (2 * 2 ^ j - 2 * d) = a - 1 := by omega
      rw [hidx]
      have hK_even : 2 ^ k % 2 = 0 := by
        have : 2 ^ 1 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        exact Nat.mod_eq_zero_of_dvd (by simpa using this)
      have ha_odd : a % 2 = 1 := by omega
      set qa := a / 2
      have ha_blk : a = qa * 2 ^ 1 + 1 := by rw [pow_one]; omega
      have ha1_blk : a - 1 = qa * 2 ^ 1 + 0 := by rw [pow_one]; omega
      rw [ha1_blk, ha_blk, submask_block_mul_add (r := 1) (by decide) (by decide)]
      exact ⟨Nat.and_self _, Nat.zero_and _⟩
    have hj0 := S3_gap_jump_of_coeff (f := S3^[a * 2 ^ n] (polyQ n (2 ^ k - 2 ^ j)))
      (D := C * 2 ^ n + C) (Δ := 1) hS0_ne hdeg0 le_rfl (by omega)
      (by
        rw [S3_iter_eq_trunc (a * 2 ^ n) (polyQ n (2 ^ k - 2 ^ j)), hdeg0, coeff_trunc,
          ite_eq_left (by omega), show C * 2 ^ n + C - 1 = C * 2 ^ n + (C - 1) by omega]
        simpa using hC_sub1_coeff)
      (fun v hv1 hv2 => by omega)
    have hS1 : S3^[a * 2 ^ n + 1] (polyQ n (2 ^ k - 2 ^ j)) =
        trunc (C * 2 ^ n + C - 1)
          ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + 1) * polyQ n (2 ^ k - 2 ^ j)) := by
      rw [add_comm (a * 2 ^ n) 1, Function.iterate_add_apply, hj0.2.2,
        S3_iter_eq_trunc (a * 2 ^ n) (polyQ n (2 ^ k - 2 ^ j)), hdeg0,
        trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, add_comm]
    by_cases hR1 : 2 ^ r = 1
    · have hd1 : d = 1 := by omega
      exact hfinish_at_d (C * 2 ^ n + C - 1) (by omega) (by omega) (by simpa [hd1] using hS1)
    · have hR2 : 2 ≤ 2 ^ r := by
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      have hc_b1 : ∀ s, s ≤ d - 1 →
          ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + 1) * polyQ n (2 ^ k - 2 ^ j)).coeff
            (C * 2 ^ n + (C - 1 - s)) = if s = 0 ∨ s = d - 1 then 1 else 0 := by
        intro s hs
        rw [hblockC_high 1 (C - 1 - s) le_rfl (by omega) (by omega)]
        have h2R : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
        have hidx : (C - 1 - s) + (2 * 2 ^ j - 2 * d) = (2 ^ k - 2 ^ (r + 1)) - s := by omega
        have hab : a + 1 = (2 ^ k - 2 ^ (r + 1)) + 2 := by omega
        rw [hidx, hab]
        have hiff := submask_phase1_iff (k := k) (r := r) (q := 2) (s := s)
          (by omega) (by decide) (by omega) (by omega)
        have hiff' : (2 ^ k - 2 ^ (r + 1) - s) &&& (2 ^ k - 2 ^ (r + 1) + 2) =
            2 ^ k - 2 ^ (r + 1) - s ↔ s = 0 ∨ s = d - 1 := by
          rw [hiff, h2R]; omega
        by_cases hp : s = 0 ∨ s = d - 1
        · rw [ite_eq_left (hiff'.mpr hp), ite_eq_left hp]
        · rw [ite_eq_right (fun h => hp (hiff'.mp h)), ite_eq_right hp]
      have hdeg_b1 : (S3^[a * 2 ^ n + 1] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
          C * 2 ^ n + (C - 1) := by
        rw [hS1, show C * 2 ^ n + C - 1 = C * 2 ^ n + (C - 1) by omega]
        exact natDegree_eq_of_trunc_coeff le_rfl
          (by simpa using hc_b1 0 (Nat.zero_le _)) (fun v hv1 hv2 => by omega)
      have hS1_ne : S3^[a * 2 ^ n + 1] (polyQ n (2 ^ k - 2 ^ j)) ≠ 0 :=
        S3_iter_ne_zero_of_odd (polyQ_coeff_zero n _) _
      have hj1 := S3_gap_jump_of_coeff (f := S3^[a * 2 ^ n + 1] (polyQ n (2 ^ k - 2 ^ j)))
        (D := C * 2 ^ n + (C - 1)) (Δ := d - 1) hS1_ne hdeg_b1 (by omega) (by omega)
        (by
          rw [hS1, coeff_trunc, ite_eq_left (by omega),
            show C * 2 ^ n + (C - 1) - (d - 1) = C * 2 ^ n + (C - 1 - (d - 1)) by omega,
            hc_b1 (d - 1) le_rfl, ite_eq_left (Or.inr rfl)])
        (fun v hv1 hv2 => by
          rw [hS1, coeff_trunc, ite_eq_left (by omega)]
          set s := C * 2 ^ n + (C - 1) - v
          have hv_eq : v = C * 2 ^ n + (C - 1 - s) := by omega
          rw [hv_eq, hc_b1 s (by omega), ite_eq_right (by omega)])
      have htot : a * 2 ^ n + d = (d - 1) + (a * 2 ^ n + 1) := by omega
      have hSd : S3^[a * 2 ^ n + d] (polyQ n (2 ^ k - 2 ^ j)) =
          trunc (C * 2 ^ n + (C - 1) - 1)
            ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + d) * polyQ n (2 ^ k - 2 ^ j)) := by
        rw [htot, Function.iterate_add_apply, hj1.2.2,
          S3_iter_eq_trunc (a * 2 ^ n + 1) (polyQ n (2 ^ k - 2 ^ j)), hdeg_b1,
          trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, ← htot]
      exact hfinish_at_d (C * 2 ^ n + (C - 1) - 1) (by omega) (by omega) hSd
  · have hdef : deficit d = 2 * 2 ^ r - d := by
      unfold deficit
      rw [ite_eq_right (Nat.ne_of_gt hd_pos)]
      dsimp only
      rw [ite_eq_right hfull]
    rw [hdef] at hdeg0
    set r0 := C - (2 * 2 ^ r - d)
    have hD0_eq : C * 2 ^ n + C - (2 * 2 ^ r - d) = C * 2 ^ n + r0 := by omega
    rw [hD0_eq] at hdeg0
    have hc_b0 : ∀ s, s ≤ d →
        ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + 0) * polyQ n (2 ^ k - 2 ^ j)).coeff
          (C * 2 ^ n + (r0 - s)) = if s = 0 ∨ s = d then 1 else 0 := by
      intro s hs
      rw [hblockC_high 0 (r0 - s) (by omega) (by omega) (by omega), add_zero]
      have h2R : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      have hidx : (r0 - s) + (2 * 2 ^ j - 2 * d) = (2 ^ k - 2 ^ (r + 1)) - s := by omega
      have ha_blk : a = (2 ^ k - 2 ^ (r + 1)) + (2 * 2 ^ r - d) := by omega
      rw [hidx, ha_blk]
      have hiff := submask_phase1_iff (k := k) (r := r) (q := 2 * 2 ^ r - d) (s := s)
        (by omega) (by omega) (by omega) (by omega)
      have hiff' : (2 ^ k - 2 ^ (r + 1) - s) &&& (2 ^ k - 2 ^ (r + 1) + (2 * 2 ^ r - d)) =
          2 ^ k - 2 ^ (r + 1) - s ↔ s = 0 ∨ s = d := by
        rw [hiff, h2R]; omega
      by_cases hp : s = 0 ∨ s = d
      · rw [ite_eq_left (hiff'.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp (hiff'.mp h)), ite_eq_right hp]
    have hS0_ne : S3^[a * 2 ^ n] (polyQ n (2 ^ k - 2 ^ j)) ≠ 0 :=
      S3_iter_ne_zero_of_odd (polyQ_coeff_zero n _) _
    have hj_direct := S3_gap_jump_of_coeff (f := S3^[a * 2 ^ n] (polyQ n (2 ^ k - 2 ^ j)))
      (D := C * 2 ^ n + r0) (Δ := d) hS0_ne hdeg0 (by omega) (by omega)
      (by
        rw [S3_iter_eq_trunc (a * 2 ^ n) (polyQ n (2 ^ k - 2 ^ j)), hdeg0, coeff_trunc,
          ite_eq_left (by omega), show C * 2 ^ n + r0 - d = C * 2 ^ n + (r0 - d) by omega]
        simpa using hc_b0 d le_rfl)
      (fun v hv1 hv2 => by
        rw [S3_iter_eq_trunc (a * 2 ^ n) (polyQ n (2 ^ k - 2 ^ j)), hdeg0, coeff_trunc,
          ite_eq_left (by omega)]
        set s := C * 2 ^ n + r0 - v
        have hv_eq : v = C * 2 ^ n + (r0 - s) := by omega
        rw [hv_eq]
        simpa [show s ≠ 0 by omega, show s ≠ d by omega] using hc_b0 s (by omega))
    have hSd : S3^[a * 2 ^ n + d] (polyQ n (2 ^ k - 2 ^ j)) =
        trunc (C * 2 ^ n + r0 - 1)
          ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + d) * polyQ n (2 ^ k - 2 ^ j)) := by
      rw [add_comm (a * 2 ^ n) d, Function.iterate_add_apply, hj_direct.2.2,
        S3_iter_eq_trunc (a * 2 ^ n) (polyQ n (2 ^ k - 2 ^ j)), hdeg0,
        trunc_mul_trunc_of_le (by omega), ← mul_assoc, ← pow_add, add_comm]
    exact hfinish_at_d (C * 2 ^ n + r0 - 1) (by omega) (by omega) hSd

/-! ### Part 3: Phase 2 (`b = d → 2^n`) Split into `d = 2^r` and `d > 2^r` -/

/-- Phase 2 for `d = 2^r`: matches `f1` with `X^s0 * G0` above `L` and applies `three_monomial_trajectory`. -/
lemma tail_window_phase2_eq {n k j r : ℕ}
    (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n) (hrj : r + 1 ≤ j)
    (hdeg_d : (S3^[(2 ^ k - 2 ^ r) * 2 ^ n + 2 ^ r] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
      (2 ^ k - 2 * 2 ^ j + 2 ^ r) * 2 ^ n) :
    (S3^[2 ^ n - 2 ^ r] (S3^[(2 ^ k - 2 ^ r) * 2 ^ n + 2 ^ r] (polyQ n (2 ^ k - 2 ^ j)))).natDegree =
      (2 ^ k - 2 * 2 ^ j + 2 ^ r - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 ^ r - 1) := by
  have hR1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hJ2 : 2 ≤ 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    simpa using this
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  set a := 2 ^ k - 2 ^ r
  set m := 2 ^ k - 2 ^ j
  set C := 2 ^ k - 2 * 2 ^ j + 2 ^ r
  set f1 := S3^[a * 2 ^ n + 2 ^ r] (polyQ n m)
  set G0 : (ZMod 2)[X] := X ^ (2 ^ n - 2 ^ r + 1) + X ^ (2 ^ k - 2 * 2 ^ j + 2 ^ r) + 1
  set s0 := (C - 1) * 2 ^ n + 2 ^ r - 1
  set g := X ^ s0 * G0
  set L := (C - 2) * 2 ^ n + (C - 2) + 2 ^ r
  have hm_lt_N : m < 2 ^ n := by omega
  have hC_ge2 : 2 ≤ C := by omega
  have hCN_sub1 : (C - 1) * 2 ^ n + 2 ^ n = C * 2 ^ n := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (2 ^ n) (by omega))]
  have hCN_sub2 : (C - 2) * 2 ^ n + 2 ^ n = (C - 1) * 2 ^ n := by
    have h1 : (C - 1) * 2 ^ n = C * 2 ^ n - 2 ^ n := by rw [Nat.sub_mul, one_mul]
    have h2 : (C - 2) * 2 ^ n = C * 2 ^ n - 2 * 2 ^ n := by rw [Nat.sub_mul]
    have h3 : 2 * 2 ^ n ≤ C * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hC_ge2
    omega
  have hHB_deg : ∀ B, B ≤ m →
      ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) * HBlock a m B).natDegree ≤ B + 2 ^ r := by
    intro B _
    have h1 := natDegree_mul_le (p := (X + 1 : (ZMod 2)[X]) ^ (2 ^ r)) (q := HBlock a m B)
    have h2 : ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r)).natDegree = 2 ^ r := by
      rw [natDegree_pow, natDegree_X_add_one, mul_one]
    have h3 : (HBlock a m B).natDegree ≤ B := le_trans (HBlock_natDegree_le _ _ _) (min_le_left _ _)
    omega
  have hg_expand : g = X ^ (C * 2 ^ n) +
      X ^ ((C - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r - 1)) +
      X ^ ((C - 1) * 2 ^ n + (2 ^ r - 1)) := by
    unfold g G0
    rw [mul_add, mul_add, mul_one, ← pow_add, ← pow_add]
    have h1 : s0 + (2 ^ n - 2 ^ r + 1) = C * 2 ^ n := by omega
    have h2 : s0 + (2 ^ k - 2 * 2 ^ j + 2 ^ r) =
        (C - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r - 1) := by omega
    have h3 : s0 = (C - 1) * 2 ^ n + (2 ^ r - 1) := by omega
    rw [h1, h2, h3]
  have hf1_tr : f1 = trunc (C * 2 ^ n) ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + 2 ^ r) * polyQ n m) := by
    change S3^[a * 2 ^ n + 2 ^ r] (polyQ n m) = _
    rw [S3_iter_eq_trunc (a * 2 ^ n + 2 ^ r) (polyQ n m), hdeg_d]
  have hagree : ∀ v > L, f1.coeff v = g.coeff v := by
    intro v hv
    rw [hf1_tr, coeff_trunc, hg_expand, coeff_add, coeff_add,
      coeff_X_pow, coeff_X_pow, coeff_X_pow]
    by_cases hv_le : v ≤ C * 2 ^ n
    · rw [ite_eq_left hv_le]
      by_cases hv_top : v = C * 2 ^ n
      · rw [hv_top]
        have hblk := coeff_one_add_X_pow_mul_polyQ_block (n := n) (a := a) (b := 2 ^ r) (m := m)
          (B := C) (r := 0) hm_lt_N (by omega) (by positivity)
        rw [add_zero] at hblk
        rw [hblk, ite_eq_left (by omega)]
        have hprev : (if 1 ≤ C ∧ C - 1 ≤ a + m then
            ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) * HBlock a m (C - 1)).coeff (2 ^ n + 0) else 0) = 0 := by
          by_cases h : 1 ≤ C ∧ C - 1 ≤ a + m
          · rw [ite_eq_left h]
            apply coeff_eq_zero_of_natDegree_lt
            have := hHB_deg (C - 1) (by omega)
            omega
          · rw [ite_eq_right h]
        rw [hprev, add_zero]
        have hHC : ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) * HBlock a m C).coeff 0 = 1 := by
          change ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) *
            HBlock (2 ^ k - 2 ^ r) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + 2 ^ r)).coeff 0 = 1
          rw [HBlock_mul_pow_d_C hjk hrj le_rfl (by omega), coeff_add, coeff_X_pow, coeff_X_pow,
            ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
        rw [hHC]
        have hne1 : C * 2 ^ n ≠ (C - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r - 1) := by omega
        have hne2 : C * 2 ^ n ≠ (C - 1) * 2 ^ n + (2 ^ r - 1) := by omega
        rw [ite_eq_left rfl, ite_eq_right hne1, ite_eq_right hne2, add_zero, add_zero]
      · by_cases hv_blk : (C - 1) * 2 ^ n ≤ v
        · set u := v - (C - 1) * 2 ^ n
          have hv_eq : v = (C - 1) * 2 ^ n + u := by omega
          have hu_lt : u < 2 ^ n := by omega
          rw [hv_eq, coeff_one_add_X_pow_mul_polyQ_block hm_lt_N (by omega) hu_lt,
            ite_eq_left (by omega)]
          have hprev : (if 1 ≤ C - 1 ∧ C - 1 - 1 ≤ a + m then
              ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) * HBlock a m (C - 1 - 1)).coeff (2 ^ n + u)
              else 0) = 0 := by
            by_cases h : 1 ≤ C - 1 ∧ C - 1 - 1 ≤ a + m
            · rw [ite_eq_left h]
              apply coeff_eq_zero_of_natDegree_lt
              have := hHB_deg (C - 1 - 1) (by omega)
              omega
            · rw [ite_eq_right h]
          rw [hprev, add_zero]
          have hHC1 : ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) * HBlock a m (C - 1)).coeff u =
              (if u = 2 ^ r - 1 then 1 else 0) +
                (if u = 2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r - 1 then 1 else 0) := by
            change ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) *
              HBlock (2 ^ k - 2 ^ r) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + 2 ^ r - 1)).coeff u = _
            rw [HBlock_mul_pow_d_C_sub_one_eq hjk hrj, coeff_add, coeff_X_pow, coeff_X_pow]
          rw [hHC1]
          have hne0 : (C - 1) * 2 ^ n + u ≠ C * 2 ^ n := by omega
          have hR0 : (if (C - 1) * 2 ^ n + u = C * 2 ^ n then (1 : ZMod 2) else 0) = 0 :=
            ite_eq_right hne0
          rw [hR0, zero_add]
          have heq1 : ((C - 1) * 2 ^ n + u = (C - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r - 1)) ↔
              u = 2 ^ k - 2 * 2 ^ j + 2 * 2 ^ r - 1 := by omega
          have heq2 : ((C - 1) * 2 ^ n + u = (C - 1) * 2 ^ n + (2 ^ r - 1)) ↔ u = 2 ^ r - 1 := by
            omega
          simp only [heq1, heq2]; exact add_comm _ _
        · set u := v - (C - 2) * 2 ^ n
          have hv_eq : v = (C - 2) * 2 ^ n + u := by omega
          have hu_lt : u < 2 ^ n := by omega
          rw [hv_eq, coeff_one_add_X_pow_mul_polyQ_block hm_lt_N (by omega) hu_lt]
          have h1 : (if C - 2 ≤ a + m then
              ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) * HBlock a m (C - 2)).coeff u else 0) = 0 := by
            by_cases h : C - 2 ≤ a + m
            · rw [ite_eq_left h]
              apply coeff_eq_zero_of_natDegree_lt
              have := hHB_deg (C - 2) (by omega)
              omega
            · rw [ite_eq_right h]
          have h2 : (if 1 ≤ C - 2 ∧ C - 2 - 1 ≤ a + m then
              ((X + 1 : (ZMod 2)[X]) ^ (2 ^ r) * HBlock a m (C - 2 - 1)).coeff (2 ^ n + u)
              else 0) = 0 := by
            by_cases h : 1 ≤ C - 2 ∧ C - 2 - 1 ≤ a + m
            · rw [ite_eq_left h]
              apply coeff_eq_zero_of_natDegree_lt
              have := hHB_deg (C - 2 - 1) (by omega)
              omega
            · rw [ite_eq_right h]
          rw [h1, h2, add_zero, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), add_zero, add_zero]
    · rw [ite_eq_right hv_le, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), add_zero, add_zero]
  have hg_deg : (S3^[2 ^ n - 2 ^ r] g).natDegree = (C - 1) * 2 ^ n + (C - 1) := by
    unfold g
    rw [S3_iter_X_pow_mul]
    have hG0_res := three_monomial_trajectory hrj hjk hkn
    have hG0_ne : S3^[2 ^ n - 2 ^ r] G0 ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hG0_res; omega
    have hXne : (X : (ZMod 2)[X]) ≠ 0 := X_ne_zero
    have hXdeg : ((X : (ZMod 2)[X]) ^ s0).natDegree = s0 := natDegree_X_pow s0
    rw [natDegree_mul (pow_ne_zero s0 hXne) hG0_ne, hXdeg, hG0_res]
    omega
  have hL_lt : L + (2 ^ n - 2 ^ r) < (S3^[2 ^ n - 2 ^ r] g).natDegree := by
    rw [hg_deg]; omega
  have hinv := (S3_low_term_invariance hagree hL_lt (2 ^ n - 2 ^ r) le_rfl).1
  rw [hinv, hg_deg]

/-- Phase 2 for `2^r < d < 2*2^r`: matches `f1` with `X^s1 * G1` above `L` and applies `four_monomial_trajectory`. -/
lemma tail_window_phase2_gt {n k j r d : ℕ}
    (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n) (hrj : r + 1 ≤ j)
    (hR_lt : 2 ^ r < d) (hd_lt : d < 2 * 2 ^ r)
    (hdeg_d : (S3^[(2 ^ k - d) * 2 ^ n + d] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
      (2 ^ k - 2 * 2 ^ j + d) * 2 ^ n + 2 * (d - 2 ^ r)) :
    (S3^[2 ^ n - d] (S3^[(2 ^ k - d) * 2 ^ n + d] (polyQ n (2 ^ k - 2 ^ j)))).natDegree =
      (2 ^ k - 2 * 2 ^ j + d - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + d - 1) - (2 * 2 ^ r - d + 1) := by
  have hr1 : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    subst this; simp at hR_lt hd_lt; omega
  have hR2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
    simpa using this
  have hJ2 : 2 ≤ 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    simpa using this
  have h2RJ : 2 * 2 ^ r ≤ 2 ^ j := by
    have : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hrj
    simpa [pow_succ'] using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  set a := 2 ^ k - d
  set m := 2 ^ k - 2 ^ j
  set C := 2 ^ k - 2 * 2 ^ j + d
  set f1 := S3^[a * 2 ^ n + d] (polyQ n m)
  set G1 : (ZMod 2)[X] :=
    X ^ (2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2) + X ^ (2 ^ n + 1) +
    X ^ (2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1) + 1
  set s1 := (C - 2) * 2 ^ n + 2 ^ k - 2 * 2 ^ j + 2 * d - 2
  set g := X ^ s1 * G1
  set L := (C - 2) * 2 ^ n + (2 * d - 2 * 2 ^ r - 2)
  have hm_lt_N : m < 2 ^ n := by omega
  have hC_ge2 : 2 ≤ C := by omega
  have hCN_sub1 : (C - 1) * 2 ^ n + 2 ^ n = C * 2 ^ n := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (2 ^ n) (by omega))]
  have hCN_sub2 : (C - 2) * 2 ^ n + 2 ^ n = (C - 1) * 2 ^ n := by
    have h1 : (C - 1) * 2 ^ n = C * 2 ^ n - 2 ^ n := by rw [Nat.sub_mul, one_mul]
    have h2 : (C - 2) * 2 ^ n = C * 2 ^ n - 2 * 2 ^ n := by rw [Nat.sub_mul]
    have h3 : 2 * 2 ^ n ≤ C * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hC_ge2
    omega
  have hHB_deg : ∀ B, B ≤ m →
      ((X + 1 : (ZMod 2)[X]) ^ d * HBlock a m B).natDegree ≤ B + d := by
    intro B _
    have h1 := natDegree_mul_le (p := (X + 1 : (ZMod 2)[X]) ^ d) (q := HBlock a m B)
    have h2 : ((X + 1 : (ZMod 2)[X]) ^ d).natDegree = d := by
      rw [natDegree_pow, natDegree_X_add_one, mul_one]
    have h3 : (HBlock a m B).natDegree ≤ B := le_trans (HBlock_natDegree_le _ _ _) (min_le_left _ _)
    omega
  have hg_expand : g =
      X ^ (C * 2 ^ n + 2 * (d - 2 ^ r)) +
      X ^ ((C - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 1)) +
      X ^ ((C - 1) * 2 ^ n + (2 * d - 2 * 2 ^ r - 1)) +
      X ^ ((C - 2) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 2)) := by
    unfold g G1
    rw [mul_add, mul_add, mul_add, mul_one, ← pow_add, ← pow_add, ← pow_add]
    have h1 : s1 + (2 * 2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 2) =
        C * 2 ^ n + 2 * (d - 2 ^ r) := by omega
    have h2 : s1 + (2 ^ n + 1) = (C - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 1) := by omega
    have h3 : s1 + (2 ^ n - 2 ^ k + 2 * 2 ^ j - 2 * 2 ^ r + 1) =
        (C - 1) * 2 ^ n + (2 * d - 2 * 2 ^ r - 1) := by omega
    have h4 : s1 = (C - 2) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 2) := by omega
    rw [h1, h2, h3, h4]
  have hf1_tr : f1 = trunc (C * 2 ^ n + 2 * (d - 2 ^ r))
      ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + d) * polyQ n m) := by
    change S3^[a * 2 ^ n + d] (polyQ n m) = _
    rw [S3_iter_eq_trunc (a * 2 ^ n + d) (polyQ n m), hdeg_d]
  have hagree : ∀ v > L, f1.coeff v = g.coeff v := by
    intro v hv
    rw [hf1_tr, coeff_trunc, hg_expand, coeff_add, coeff_add, coeff_add,
      coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X_pow]
    by_cases hv_le : v ≤ C * 2 ^ n + 2 * (d - 2 ^ r)
    · rw [ite_eq_left hv_le]
      by_cases hvC : C * 2 ^ n ≤ v
      · set u := v - C * 2 ^ n
        have hv_eq : v = C * 2 ^ n + u := by omega
        have hu_lt : u < 2 ^ n := by omega
        rw [hv_eq, coeff_one_add_X_pow_mul_polyQ_block hm_lt_N (by omega) hu_lt,
          ite_eq_left (by omega)]
        have hprev : (if 1 ≤ C ∧ C - 1 ≤ a + m then
            ((X + 1 : (ZMod 2)[X]) ^ d * HBlock a m (C - 1)).coeff (2 ^ n + u) else 0) = 0 := by
          by_cases h : 1 ≤ C ∧ C - 1 ≤ a + m
          · rw [ite_eq_left h]
            apply coeff_eq_zero_of_natDegree_lt
            have := hHB_deg (C - 1) (by omega); omega
          · rw [ite_eq_right h]
        rw [hprev, add_zero]
        have hHC : ((X + 1 : (ZMod 2)[X]) ^ d * HBlock a m C).coeff u =
            if u = 2 * d - 2 * 2 ^ r then 1 else 0 := by
          change ((X + 1 : (ZMod 2)[X]) ^ d *
            HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d)).coeff u = _
          rw [HBlock_mul_pow_d_C hjk hrj (le_of_lt hR_lt) hd_lt, coeff_add, coeff_X_pow,
            coeff_X_pow]
          have h0 : (if u = 2 ^ k - 2 * 2 ^ j + 2 * d then (1 : ZMod 2) else 0) = 0 :=
            ite_eq_right (by omega)
          rw [h0, add_zero]
        rw [hHC]
        have hR2 : (if C * 2 ^ n + u = (C - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 1)
            then (1 : ZMod 2) else 0) = 0 := ite_eq_right (by omega)
        have hR3 : (if C * 2 ^ n + u = (C - 1) * 2 ^ n + (2 * d - 2 * 2 ^ r - 1)
            then (1 : ZMod 2) else 0) = 0 := ite_eq_right (by omega)
        have hR4 : (if C * 2 ^ n + u = (C - 2) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 2)
            then (1 : ZMod 2) else 0) = 0 := ite_eq_right (by omega)
        rw [hR2, hR3, hR4, add_zero, add_zero, add_zero]
        have heq : (C * 2 ^ n + u = C * 2 ^ n + 2 * (d - 2 ^ r)) ↔ u = 2 * d - 2 * 2 ^ r := by
          omega
        simp only [heq]
      · by_cases hvC1 : (C - 1) * 2 ^ n ≤ v
        · set u := v - (C - 1) * 2 ^ n
          have hv_eq : v = (C - 1) * 2 ^ n + u := by omega
          have hu_lt : u < 2 ^ n := by omega
          rw [hv_eq, coeff_one_add_X_pow_mul_polyQ_block hm_lt_N (by omega) hu_lt,
            ite_eq_left (by omega)]
          have hprev : (if 1 ≤ C - 1 ∧ C - 1 - 1 ≤ a + m then
              ((X + 1 : (ZMod 2)[X]) ^ d * HBlock a m (C - 1 - 1)).coeff (2 ^ n + u)
              else 0) = 0 := by
            by_cases h : 1 ≤ C - 1 ∧ C - 1 - 1 ≤ a + m
            · rw [ite_eq_left h]
              apply coeff_eq_zero_of_natDegree_lt
              have := hHB_deg (C - 1 - 1) (by omega); omega
            · rw [ite_eq_right h]
          rw [hprev, add_zero]
          have hHC1 : ((X + 1 : (ZMod 2)[X]) ^ d * HBlock a m (C - 1)).coeff u =
              (if u = 2 * d - 2 * 2 ^ r - 1 then 1 else 0) +
                (if u = 2 ^ k - 2 * 2 ^ j + 2 * d - 1 then 1 else 0) := by
            change ((X + 1 : (ZMod 2)[X]) ^ d *
              HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d - 1)).coeff u = _
            rw [HBlock_mul_pow_d_C_sub_one_gt hjk hrj hR_lt hd_lt, coeff_add, coeff_X_pow,
              coeff_X_pow]
          rw [hHC1]
          have hR1 : (if (C - 1) * 2 ^ n + u = C * 2 ^ n + 2 * (d - 2 ^ r)
              then (1 : ZMod 2) else 0) = 0 := ite_eq_right (by omega)
          have hR4 : (if (C - 1) * 2 ^ n + u = (C - 2) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 2)
              then (1 : ZMod 2) else 0) = 0 := ite_eq_right (by omega)
          rw [hR1, zero_add, hR4, add_zero]
          have heq1 : ((C - 1) * 2 ^ n + u = (C - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 1)) ↔
              u = 2 ^ k - 2 * 2 ^ j + 2 * d - 1 := by omega
          have heq2 : ((C - 1) * 2 ^ n + u = (C - 1) * 2 ^ n + (2 * d - 2 * 2 ^ r - 1)) ↔
              u = 2 * d - 2 * 2 ^ r - 1 := by omega
          simp only [heq1, heq2]; exact add_comm _ _
        · set u := v - (C - 2) * 2 ^ n
          have hv_eq : v = (C - 2) * 2 ^ n + u := by omega
          have hu_lt : u < 2 ^ n := by omega
          rw [hv_eq, coeff_one_add_X_pow_mul_polyQ_block hm_lt_N (by omega) hu_lt,
            ite_eq_left (by omega)]
          have hprev : (if 1 ≤ C - 2 ∧ C - 2 - 1 ≤ a + m then
              ((X + 1 : (ZMod 2)[X]) ^ d * HBlock a m (C - 2 - 1)).coeff (2 ^ n + u)
              else 0) = 0 := by
            by_cases h : 1 ≤ C - 2 ∧ C - 2 - 1 ≤ a + m
            · rw [ite_eq_left h]
              apply coeff_eq_zero_of_natDegree_lt
              have := hHB_deg (C - 2 - 1) (by omega); omega
            · rw [ite_eq_right h]
          rw [hprev, add_zero]
          have hHC2 : ((X + 1 : (ZMod 2)[X]) ^ d * HBlock a m (C - 2)).coeff u =
              if u = 2 ^ k - 2 * 2 ^ j + 2 * d - 2 then 1 else 0 := by
            change ((X + 1 : (ZMod 2)[X]) ^ d *
              HBlock (2 ^ k - d) (2 ^ k - 2 ^ j) (2 ^ k - 2 * 2 ^ j + d - 2)).coeff u = _
            rw [HBlock_mul_pow_d_C_sub_two_gt hjk hrj hR_lt hd_lt, coeff_add, coeff_X_pow,
              coeff_X_pow]
            have h0 : (if u = 2 * d - 2 * 2 ^ r - 2 then (1 : ZMod 2) else 0) = 0 :=
              ite_eq_right (by omega)
            rw [h0, zero_add]
          rw [hHC2]
          have hR1 : (if (C - 2) * 2 ^ n + u = C * 2 ^ n + 2 * (d - 2 ^ r)
              then (1 : ZMod 2) else 0) = 0 := ite_eq_right (by omega)
          have hR2 : (if (C - 2) * 2 ^ n + u = (C - 1) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 1)
              then (1 : ZMod 2) else 0) = 0 := ite_eq_right (by omega)
          have hR3 : (if (C - 2) * 2 ^ n + u = (C - 1) * 2 ^ n + (2 * d - 2 * 2 ^ r - 1)
              then (1 : ZMod 2) else 0) = 0 := ite_eq_right (by omega)
          rw [hR1, hR2, hR3, zero_add, zero_add, zero_add]
          have heq : ((C - 2) * 2 ^ n + u = (C - 2) * 2 ^ n + (2 ^ k - 2 * 2 ^ j + 2 * d - 2)) ↔
              u = 2 ^ k - 2 * 2 ^ j + 2 * d - 2 := by omega
          simp only [heq]
    · rw [ite_eq_right hv_le, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero, add_zero]
  have hg_deg : (S3^[2 ^ n - d] g).natDegree =
      (C - 1) * 2 ^ n + (C - 1) - (2 * 2 ^ r - d + 1) := by
    unfold g
    rw [S3_iter_X_pow_mul]
    have hG1_res := four_monomial_trajectory hr1 hrj hjk hkn (2 ^ n - d) (by omega) (by omega)
    have hG1_ne : S3^[2 ^ n - d] G1 ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hG1_res; omega
    have hXne : (X : (ZMod 2)[X]) ≠ 0 := X_ne_zero
    have hXdeg : ((X : (ZMod 2)[X]) ^ s1).natDegree = s1 := natDegree_X_pow s1
    rw [natDegree_mul (pow_ne_zero s1 hXne) hG1_ne, hXdeg, hG1_res]
    omega
  have hL_lt : L + (2 ^ n - d) < (S3^[2 ^ n - d] g).natDegree := by
    rw [hg_deg]; omega
  have hinv := (S3_low_term_invariance hagree hL_lt (2 ^ n - d) le_rfl).1
  rw [hinv, hg_deg]

/-- Exact single-window degree step from `a * 2^n` to `(a + 1) * 2^n` for `m + 1 ≤ a < 2^k`. -/
lemma tail_window_step {n k j a : ℕ}
    (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n)
    (ha1 : 2 ^ k - 2 ^ j + 1 ≤ a) (ha2 : a < 2 ^ k)
    (hdeg0 : (S3^[a * 2 ^ n] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
      (2 * (2 ^ k - 2 ^ j) - a) * 2 ^ n + (2 * (2 ^ k - 2 ^ j) - a) - deficit (2 ^ k - a)) :
    (S3^[(a + 1) * 2 ^ n] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
      (2 * (2 ^ k - 2 ^ j) - (a + 1)) * 2 ^ n + (2 * (2 ^ k - 2 ^ j) - (a + 1)) -
        deficit (2 ^ k - (a + 1)) := by
  set d := 2 ^ k - a
  set r := Nat.log 2 d
  have hJ2 : 2 ≤ 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    simpa using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  have hd_pos : 0 < d := by omega
  have hd_lt_J : d < 2 ^ j := by omega
  have hR_le : 2 ^ r ≤ d := Nat.pow_log_le_self 2 (Nat.ne_of_gt hd_pos)
  have hd_lt_2R : d < 2 * 2 ^ r := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    simpa [pow_succ'] using this
  have hrj : r + 1 ≤ j := by
    have hr_lt : r < j := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hd_pos) hd_lt_J
    omega
  have ha_eq : a = 2 ^ k - d := by omega
  have hdeg_d := phase1_drop_to_d hj1 hjk hkn ha1 ha2 hdeg0
  have hS_next : S3^[(a + 1) * 2 ^ n] (polyQ n (2 ^ k - 2 ^ j)) =
      S3^[2 ^ n - d] (S3^[a * 2 ^ n + d] (polyQ n (2 ^ k - 2 ^ j))) := by
    have : (a + 1) * 2 ^ n = (2 ^ n - d) + (a * 2 ^ n + d) := by
      rw [add_mul, one_mul]; omega
    rw [this, Function.iterate_add_apply]
  rw [hS_next]
  by_cases hdR : d = 2 ^ r
  · have hdeg_d' : (S3^[(2 ^ k - 2 ^ r) * 2 ^ n + 2 ^ r] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
        (2 ^ k - 2 * 2 ^ j + 2 ^ r) * 2 ^ n := by
      have ha_r : a = 2 ^ k - 2 ^ r := by omega
      have hC_r : 2 * (2 ^ k - 2 ^ j) - a = 2 ^ k - 2 * 2 ^ j + 2 ^ r := by omega
      have hsub0 : (2 ^ k - a) - 2 ^ Nat.log 2 (2 ^ k - a) = 0 := by
        change d - 2 ^ r = 0; omega
      rw [← ha_r, ← hdR, show d = 2 ^ k - a from rfl, hdeg_d, hC_r, hsub0, mul_zero, add_zero]
      congr 1; omega
    have hres := tail_window_phase2_eq hj1 hjk hkn hrj hdeg_d'
    have ha_r : a = 2 ^ k - 2 ^ r := by omega
    rw [ha_r, hdR, hres]
    have hdef_next : deficit (2 ^ k - (2 ^ k - 2 ^ r + 1)) = 0 := by
      have : 2 ^ k - (2 ^ k - 2 ^ r + 1) = 2 ^ r - 1 := by omega
      rw [this]; exact deficit_pred_of_eq
    rw [hdef_next, Nat.sub_zero]
    have hC1 : 2 * (2 ^ k - 2 ^ j) - (2 ^ k - 2 ^ r + 1) = 2 ^ k - 2 * 2 ^ j + 2 ^ r - 1 := by
      omega
    rw [hC1]
  · have hR_lt : 2 ^ r < d := by omega
    have hdeg_d' : (S3^[(2 ^ k - d) * 2 ^ n + d] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
        (2 ^ k - 2 * 2 ^ j + d) * 2 ^ n + 2 * (d - 2 ^ r) := by
      have hC_d : 2 * (2 ^ k - 2 ^ j) - a = 2 ^ k - 2 * 2 ^ j + d := by omega
      rw [← ha_eq, hdeg_d, hC_d]
    have hres := tail_window_phase2_gt hj1 hjk hkn hrj hR_lt hd_lt_2R hdeg_d'
    rw [ha_eq, hres]
    have hdef_next : deficit (2 ^ k - (2 ^ k - d + 1)) = 2 * 2 ^ r - d + 1 := by
      have : 2 ^ k - (2 ^ k - d + 1) = d - 1 := by omega
      rw [this]; exact deficit_pred_of_gt hR_lt hd_lt_2R
    rw [hdef_next]
    have hC1 : 2 * (2 ^ k - 2 ^ j) - (2 ^ k - d + 1) = 2 ^ k - 2 * 2 ^ j + d - 1 := by omega
    rw [hC1]

/-! ### Part 4: Main Tail-Window Collapse Theorem -/

/-- **Tail-Window Collapse Theorem**: For all `1 ≤ j`, `j + 2 ≤ k`, `k ≤ n`,
`S3^[2^(n + k)] (Q(n, 2^k - 2^j)) = Q(n, 2^k - 2^(j + 1))`. -/
theorem tail_window_collapse {n k j : ℕ} (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k) (hkn : k ≤ n) :
    S3^[2 ^ (n + k)] (polyQ n (2 ^ k - 2 ^ j)) = polyQ n (2 ^ k - 2 ^ (j + 1)) := by
  have hJ2 : 2 ≤ 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    simpa using this
  have h4JK : 4 * 2 ^ j ≤ 2 ^ k := by
    have : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    omega
  have hKN : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  have hind : ∀ step ≤ 2 ^ j - 1,
      (S3^[((2 ^ k - 2 ^ j) + 1 + step) * 2 ^ n] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
        (2 * (2 ^ k - 2 ^ j) - ((2 ^ k - 2 ^ j) + 1 + step)) * 2 ^ n +
          (2 * (2 ^ k - 2 ^ j) - ((2 ^ k - 2 ^ j) + 1 + step)) -
          deficit (2 ^ k - ((2 ^ k - 2 ^ j) + 1 + step)) := by
    intro step hstep
    induction step with
    | zero =>
      rw [add_zero, blockZero_natDegree (by omega) (by omega)]
      have h1 : 2 * (2 ^ k - 2 ^ j) - (2 ^ k - 2 ^ j + 1) = 2 ^ k - 2 ^ j - 1 := by omega
      have h2 : 2 ^ k - (2 ^ k - 2 ^ j + 1) = 2 ^ j - 1 := by omega
      rw [h1, h2, deficit_two_pow_sub_one hj1, Nat.sub_zero]
      ring
    | succ step ih =>
      have hprev := ih (by omega)
      have hnext := tail_window_step hj1 hjk hkn (a := (2 ^ k - 2 ^ j) + 1 + step)
        (by omega) (by omega) hprev
      have ha_eq : (2 ^ k - 2 ^ j) + 1 + (step + 1) = ((2 ^ k - 2 ^ j) + 1 + step) + 1 := by omega
      rwa [ha_eq]
  have hK_deg := hind (2 ^ j - 1) le_rfl
  have hK_eq : (2 ^ k - 2 ^ j) + 1 + (2 ^ j - 1) = 2 ^ k := by omega
  have hKN_eq : 2 ^ k * 2 ^ n = 2 ^ (n + k) := by rw [pow_add, mul_comm]
  rw [hK_eq, hKN_eq, Nat.sub_self, deficit_zero, Nat.sub_zero] at hK_deg
  have hdeg_final : (S3^[2 ^ (n + k)] (polyQ n (2 ^ k - 2 ^ j))).natDegree =
      (2 ^ k - 2 * 2 ^ j) * (2 ^ n + 1) := by
    rw [hK_deg]
    have h2mK : 2 * (2 ^ k - 2 ^ j) - 2 ^ k = 2 ^ k - 2 * 2 ^ j := by omega
    rw [h2mK]; ring
  have hdeg_lt : (polyQ n (2 ^ k - 2 ^ j)).natDegree < 2 ^ (n + k) := by
    rw [polyQ_natDegree, pow_add, mul_comm (2 ^ n)]
    have h1 : (2 ^ k - 2 ^ j) * (2 ^ n + 1) = (2 ^ k - 2 ^ j) * 2 ^ n + (2 ^ k - 2 ^ j) := by ring
    have h2 : 2 ^ k * 2 ^ n = (2 ^ k - 2 ^ j) * 2 ^ n + 2 ^ j * 2 ^ n := by
      have : 2 ^ k = (2 ^ k - 2 ^ j) + 2 ^ j := by omega
      conv_lhs => rw [this]
      rw [add_mul]
    have h3 : 2 ^ k - 2 ^ j < 2 ^ j * 2 ^ n := by nlinarith
    omega
  rw [S3_period_power_collapse hdeg_lt, hdeg_final, show 2 ^ (j + 1) = 2 * 2 ^ j by rw [pow_succ']]
  exact trunc_polyQ (by omega)

end PolyCollatz
