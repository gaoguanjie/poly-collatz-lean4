import PolyCollatz.Basic

/-!
# Truncation, Universal Truncation, Gap Jump (ABP Lemma 2.5), and Invariance Lemmas

This module proves the core structural properties of `S3` over `𝔽₂[X]`:
1. `S3_iter_eq_trunc` (Universal Truncation, extending Alon–Behajaina–Paran Lemma 2.7(2) to all `f`):
   `S3^[t] f = trunc (deg (S3^[t] f)) ((X + 1)^t * f)`.
2. `S3_iter_X_pow_mul` (Shift Invariance): `S3^[t] (X^s * f) = X^s * S3^[t] f`.
3. `S3_gap_jump` (Alon–Behajaina–Paran Lemma 2.5) and `S3_gap_stay_of_coeff` (one-sided gap stay):
   exact evolution across a coefficient gap `Δ`.
4. `S3_low_term_invariance`: perturbation of degree `≤ L` does not affect `deg (S3^[i] g)` while `L + t < deg (S3^[t] g)`.
5. `S3_trunc_monotone` (Truncation Monotonicity, extending Alon–Behajaina–Paran Lemma 2.7(3) to all `f, g`):
   `trunc (deg g) f = g → deg (S3^[t] g) ≤ deg (S3^[t] f)`.
6. `S3_period_power_collapse`: if `deg f < 2^R`, then `S3^[2^R] f = trunc (deg (S3^[2^R] f)) f`.
-/

open Polynomial

namespace PolyCollatz

/-- Truncation `f|_{≤ D} = ∑_{i=0}^D f_i X^i`. -/
noncomputable def trunc (D : ℕ) (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (D + 1), C (f.coeff i) * X ^ i

@[simp] lemma coeff_trunc (D : ℕ) (f : (ZMod 2)[X]) (r : ℕ) :
    (trunc D f).coeff r = if r ≤ D then f.coeff r else 0 := by
  unfold trunc
  rw [coeff_finset_sum_poly]
  simp only [coeff_C_mul_X_pow]
  by_cases hr : r ≤ D
  · rw [ite_eq_left hr]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hne
      rw [ite_eq_right (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot
  · rw [ite_eq_right hr]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [ite_eq_right (by omega)]

@[simp] lemma trunc_zero (D : ℕ) : trunc D 0 = 0 := by
  ext r; simp

lemma trunc_add (D : ℕ) (f g : (ZMod 2)[X]) :
    trunc D (f + g) = trunc D f + trunc D g := by
  ext r
  by_cases hr : r ≤ D <;> simp [hr]

lemma trunc_trunc (D₁ D₂ : ℕ) (f : (ZMod 2)[X]) :
    trunc D₁ (trunc D₂ f) = trunc (min D₁ D₂) f := by
  ext r
  by_cases h1 : r ≤ D₁ <;> by_cases h2 : r ≤ D₂ <;> simp [h1, h2]

lemma trunc_trunc_of_le {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (f : (ZMod 2)[X]) :
    trunc D₁ (trunc D₂ f) = trunc D₁ f := by
  rw [trunc_trunc, Nat.min_eq_left h]

lemma trunc_eq_self_of_natDegree_le {D : ℕ} {f : (ZMod 2)[X]} (h : f.natDegree ≤ D) :
    trunc D f = f := by
  ext r
  rw [coeff_trunc]
  split_ifs with hr
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma natDegree_trunc_le (D : ℕ) (f : (ZMod 2)[X]) : (trunc D f).natDegree ≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro r hr
  rw [coeff_trunc, ite_eq_right (by omega)]

lemma coeff_mul_trunc_eq {D : ℕ} (g f : (ZMod 2)[X]) {r : ℕ} (hr : r ≤ D) :
    (g * trunc D f).coeff r = (g * f).coeff r := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_trunc, ite_eq_left (by omega)]

lemma trunc_mul_trunc_of_le {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (g f : (ZMod 2)[X]) :
    trunc D₁ (g * trunc D₂ f) = trunc D₁ (g * f) := by
  ext r
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hr
  · exact coeff_mul_trunc_eq g f (le_trans hr h)
  · rfl

lemma trunc_mul_trunc (D : ℕ) (g f : (ZMod 2)[X]) :
    trunc D (g * trunc D f) = trunc D (g * f) :=
  trunc_mul_trunc_of_le le_rfl g f

/-! ### Universal Truncation Theorem & Degree Monotonicity -/

lemma S3_eq_trunc_natDegree {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    S3 f = trunc f.natDegree ((X + 1) * f) := by
  ext r
  rw [S3_eq_of_ne_zero hf, coeff_add, coeff_X_pow, coeff_trunc]
  by_cases h1 : r ≤ f.natDegree
  · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : r = f.natDegree + 1
    · rw [ite_eq_left h2, h2]
      have hlead : ((X + 1) * f).coeff (f.natDegree + 1) = 1 := by
        have := coeff_natDegree_eq_one (S1_ne_zero hf)
        rwa [S1_natDegree hf] at this
      rw [hlead, zmod2_add_self]
    · rw [ite_eq_right h2, add_zero]
      have hlt : (S1 f).natDegree < r := by
        rw [S1_natDegree hf]; omega
      exact coeff_eq_zero_of_natDegree_lt hlt

lemma S3_natDegree_le (f : (ZMod 2)[X]) : (S3 f).natDegree ≤ f.natDegree := by
  by_cases hf : f = 0
  · rw [hf, S3_zero]
  · rw [S3_eq_trunc_natDegree hf]
    exact natDegree_trunc_le _ _

lemma S3_iter_natDegree_antitone {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (f : (ZMod 2)[X]) :
    (S3^[t₂] f).natDegree ≤ (S3^[t₁] f).natDegree := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact le_trans (S3_natDegree_le _) ih

lemma S3_iter_natDegree_le (t : ℕ) (f : (ZMod 2)[X]) :
    (S3^[t] f).natDegree ≤ f.natDegree :=
  S3_iter_natDegree_antitone (Nat.zero_le t) f

/-- **Universal Truncation** (extending Alon–Behajaina–Paran Lemma 2.7(2) to all `f ∈ 𝔽₂[X]`):
For every `f ∈ 𝔽₂[X]` and every `t ∈ ℕ`, `S3^[t] f = ((X + 1)^t * f)|_{≤ deg (S3^[t] f)}`. -/
theorem S3_iter_eq_trunc (t : ℕ) (f : (ZMod 2)[X]) :
    S3^[t] f = trunc (S3^[t] f).natDegree ((X + 1) ^ t * f) := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact (trunc_eq_self_of_natDegree_le le_rfl).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set g := S3^[t] f
    by_cases hg : g = 0
    · rw [hg, S3_zero, natDegree_zero]
      have h0 : trunc 0 ((X + 1) ^ t * f) = 0 := by
        have := ih
        rw [hg, natDegree_zero] at this
        exact this.symm
      rw [pow_succ', mul_assoc, ← trunc_mul_trunc 0 (X + 1), h0, mul_zero, trunc_zero]
    · have hstep : S3 g = trunc g.natDegree ((X + 1) ^ (t + 1) * f) := by
        rw [S3_eq_trunc_natDegree hg]
        conv_lhs => arg 2; rw [ih]
        rw [trunc_mul_trunc, ← mul_assoc, ← pow_succ']
      have hdeg : (S3 g).natDegree ≤ g.natDegree := S3_natDegree_le g
      calc
        S3 g = trunc (S3 g).natDegree (S3 g) := (trunc_eq_self_of_natDegree_le le_rfl).symm
        _ = trunc (S3 g).natDegree (trunc g.natDegree ((X + 1) ^ (t + 1) * f)) := by rw [hstep]
        _ = trunc (S3 g).natDegree ((X + 1) ^ (t + 1) * f) := trunc_trunc_of_le hdeg _

/-- One-step form of Universal Truncation: `S3^[t + 1] f = trunc (deg (S3^[t] f)) ((X + 1)^(t+1) * f)`
when `S3^[t] f ≠ 0`. -/
lemma S3_iter_succ_eq_trunc_prev {t : ℕ} {f : (ZMod 2)[X]} (hg : S3^[t] f ≠ 0) :
    S3^[t + 1] f = trunc (S3^[t] f).natDegree ((X + 1) ^ (t + 1) * f) := by
  rw [Function.iterate_succ_apply', S3_eq_trunc_natDegree hg]
  conv_lhs => arg 2; arg 2; rw [S3_iter_eq_trunc t f]
  rw [trunc_mul_trunc, ← mul_assoc, ← pow_succ']

/-! ### Shift Invariance -/

lemma S3_X_pow_mul (s : ℕ) (f : (ZMod 2)[X]) : S3 (X ^ s * f) = X ^ s * S3 f := by
  by_cases hf : f = 0
  · simp [hf]
  · have hXne : (X : (ZMod 2)[X]) ≠ 0 := X_ne_zero
    have hsf : X ^ s * f ≠ 0 := mul_ne_zero (pow_ne_zero s hXne) hf
    have hXdeg : ((X : (ZMod 2)[X]) ^ s).natDegree = s := natDegree_X_pow s
    rw [S3_eq_of_ne_zero hsf, S3_eq_of_ne_zero hf,
      natDegree_mul (pow_ne_zero s hXne) hf, hXdeg, mul_add]
    have hpow : (X : (ZMod 2)[X]) ^ (s + f.natDegree + 1) = X ^ s * X ^ (f.natDegree + 1) := by
      rw [← pow_add]; ring_nf
    rw [hpow]
    ring

lemma S3_iter_X_pow_mul (t s : ℕ) (f : (ZMod 2)[X]) :
    S3^[t] (X ^ s * f) = X ^ s * S3^[t] f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, S3_X_pow_mul]

lemma S3_X_pow (D : ℕ) : S3 (X ^ D : (ZMod 2)[X]) = X ^ D := by
  have := S3_X_pow_mul D 1
  simpa using this

lemma S3_iter_X_pow (t D : ℕ) : S3^[t] (X ^ D : (ZMod 2)[X]) = X ^ D := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, S3_X_pow]

/-! ### Alon–Behajaina–Paran Gap Jump Lemma (Lemma 2.5) -/

lemma natDegree_one_add_X_pow_mul (i : ℕ) {g : (ZMod 2)[X]} (hg : g ≠ 0) :
    ((X + 1) ^ i * g).natDegree = i + g.natDegree := by
  have hp : ((X + 1 : (ZMod 2)[X]) ^ i) ≠ 0 := pow_ne_zero i X_add_one_ne_zero
  rw [natDegree_mul hp hg]
  have hdeg : ((X + 1 : (ZMod 2)[X]) ^ i).natDegree = i := by
    rw [natDegree_pow, natDegree_X_add_one, mul_one]
  rw [hdeg]

lemma natDegree_add_X_pow_of_lt {g : (ZMod 2)[X]} {D : ℕ}
    (hg : g = 0 ∨ g.natDegree < D) : (g + X ^ D).natDegree = D := by
  rcases hg with rfl | hlt
  · simp
  · rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt)]
    simp

/-- **Alon–Behajaina–Paran Lemma 2.5 (Gap Jump Lemma)**:
If `f = X^D + g` with `g ≠ 0` and `g.natDegree < D`, then for every `i ≤ D - g.natDegree`,
`S3^[i] f = (X + 1)^i * g + X^D`. -/
theorem S3_gap_jump {D : ℕ} {g : (ZMod 2)[X]} (hg : g ≠ 0) (hlt : g.natDegree < D) :
    ∀ i ≤ D - g.natDegree, S3^[i] (X ^ D + g) = (X + 1) ^ i * g + X ^ D := by
  intro i hi
  induction i with
  | zero => simp [add_comm]
  | succ i ih =>
    have hi_lt : i < D - g.natDegree := by omega
    have hprev := ih (le_of_lt hi_lt)
    have hdeg_g : ((X + 1) ^ i * g).natDegree < D := by
      rw [natDegree_one_add_X_pow_mul i hg]; omega
    have hdeg_prev : (S3^[i] (X ^ D + g)).natDegree = D := by
      rw [hprev]
      exact natDegree_add_X_pow_of_lt (Or.inr hdeg_g)
    have hne : S3^[i] (X ^ D + g) ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdeg_prev
      omega
    rw [Function.iterate_succ_apply', S3_eq_of_ne_zero hne, hdeg_prev, hprev]
    have hlin : (X + 1) * ((X + 1) ^ i * g + X ^ D) + X ^ (D + 1) =
        (X + 1) ^ (i + 1) * g + X ^ D + (X ^ (D + 1) + X ^ (D + 1)) := by
      ring
    rw [hlin, poly_add_self, add_zero]

/-- During the gap `i < D - g.natDegree`, the degree stays constantly equal to `D`. -/
lemma S3_gap_natDegree_eq {D : ℕ} {g : (ZMod 2)[X]} (hg : g ≠ 0) (hlt : g.natDegree < D)
    {i : ℕ} (hi : i < D - g.natDegree) :
    (S3^[i] (X ^ D + g)).natDegree = D := by
  rw [S3_gap_jump hg hlt i (le_of_lt hi)]
  exact natDegree_add_X_pow_of_lt (Or.inr (by rw [natDegree_one_add_X_pow_mul i hg]; omega))

/-- At the end of the gap `Δ = D - g.natDegree`, the leading term `X^D` cancels and the degree
strictly drops below `D`, with exact formula `S3^[Δ] f = trunc (D - 1) ((X + 1)^Δ * f)`. -/
lemma S3_gap_drop {D : ℕ} {g : (ZMod 2)[X]} (hg : g ≠ 0) (hlt : g.natDegree < D) :
    (S3^[D - g.natDegree] (X ^ D + g)).natDegree < D ∧
    S3^[D - g.natDegree] (X ^ D + g) =
      trunc (D - 1) ((X + 1) ^ (D - g.natDegree) * (X ^ D + g)) := by
  set Δ := D - g.natDegree
  have h1 : S3^[Δ] (X ^ D + g) = (X + 1) ^ Δ * g + X ^ D :=
    S3_gap_jump hg hlt Δ le_rfl
  have hdeg_mul : ((X + 1) ^ Δ * g).natDegree = D := by
    rw [natDegree_one_add_X_pow_mul Δ hg]; omega
  have hmul_ne : (X + 1) ^ Δ * g ≠ 0 := by
    intro h0
    have : ((X + 1) ^ Δ * g).natDegree = 0 := by rw [h0]; simp
    omega
  have hlt_deg : (S3^[Δ] (X ^ D + g)).natDegree < D := by
    rw [h1]
    have hle : ((X + 1) ^ Δ * g + X ^ D).natDegree ≤ D - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro r hr
      rw [coeff_add, coeff_X_pow]
      by_cases hrD : r = D
      · rw [hrD, ite_eq_left rfl]
        have hc : ((X + 1) ^ Δ * g).coeff D = 1 := by
          rw [← hdeg_mul]; exact coeff_natDegree_eq_one hmul_ne
        rw [hc, zmod2_add_self]
      · rw [ite_eq_right hrD, add_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    omega
  refine ⟨hlt_deg, ?_⟩
  conv_lhs => rw [S3_iter_eq_trunc Δ (X ^ D + g)]
  ext r
  rw [coeff_trunc, coeff_trunc]
  by_cases h1r : r ≤ (S3^[Δ] (X ^ D + g)).natDegree
  · rw [ite_eq_left h1r, ite_eq_left (by omega)]
  · rw [ite_eq_right h1r]
    split_ifs with h2r
    · have hcoeff_eq : ((X + 1) ^ Δ * (X ^ D + g)).coeff r = (S3^[Δ] (X ^ D + g)).coeff r := by
        rw [h1, mul_add, coeff_add, coeff_add]
        have hXr : ((X + 1 : (ZMod 2)[X]) ^ Δ * X ^ D).coeff r = 0 := by
          rw [mul_comm, coeff_X_pow_mul', ite_eq_right (by omega)]
        rw [hXr, zero_add, coeff_X_pow, ite_eq_right (by omega), add_zero]
      rw [hcoeff_eq, coeff_eq_zero_of_natDegree_lt (by omega)]
    · rfl

/-- Coefficient-based gap stay lemma: if `f` has degree `D` and no nonzero coefficients in
`(D - Δ, D)` (with `Δ ≤ D`), then `(S3^[i] f).natDegree = D` for all `i < Δ`. -/
lemma S3_gap_stay_of_coeff {f : (ZMod 2)[X]} {D Δ : ℕ}
    (hf : f ≠ 0) (hD : f.natDegree = D) (hΔ : Δ ≤ D)
    (hgap : ∀ r, D - Δ < r → r < D → f.coeff r = 0) :
    ∀ i < Δ, (S3^[i] f).natDegree = D := by
  intro i hi
  set g := f + X ^ D
  have hfg : f = X ^ D + g := by
    have : X ^ D + (f + X ^ D) = f + (X ^ D + X ^ D) := by ring
    rw [this, poly_add_self, add_zero]
  by_cases hg : g = 0
  · rw [hfg, hg, add_zero, S3_iter_X_pow, natDegree_X_pow]
  · have hg_le : g.natDegree ≤ D - Δ := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro r hr
      change (f + X ^ D).coeff r = 0
      rw [coeff_add, coeff_X_pow]
      by_cases hrD : r = D
      · rw [hrD, ite_eq_left rfl, ← hD, coeff_natDegree_eq_one hf, zmod2_add_self]
      · rw [ite_eq_right hrD, add_zero]
        by_cases hlt : r < D
        · exact hgap r hr hlt
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hlt : g.natDegree < D := by omega
    rw [hfg]
    exact S3_gap_natDegree_eq hg hlt (by omega)

/-- Coefficient-based exact gap jump lemma: if `f` has degree `D`, `1 ≤ Δ ≤ D`, `f.coeff (D - Δ) = 1`,
and `f.coeff r = 0` for all `D - Δ < r < D`, then degree stays `D` for `i < Δ`, drops strictly
below `D` at `i = Δ`, and `S3^[Δ] f = trunc (D - 1) ((X + 1)^Δ * f)`. -/
lemma S3_gap_jump_of_coeff {f : (ZMod 2)[X]} {D Δ : ℕ}
    (hf : f ≠ 0) (hD : f.natDegree = D) (hΔ1 : 1 ≤ Δ) (hΔ : Δ ≤ D)
    (hnext : f.coeff (D - Δ) = 1)
    (hgap : ∀ r, D - Δ < r → r < D → f.coeff r = 0) :
    (∀ i < Δ, (S3^[i] f).natDegree = D) ∧
    (S3^[Δ] f).natDegree < D ∧
    S3^[Δ] f = trunc (D - 1) ((X + 1) ^ Δ * f) := by
  set g := f + X ^ D
  have hfg : f = X ^ D + g := by
    have : X ^ D + (f + X ^ D) = f + (X ^ D + X ^ D) := by ring
    rw [this, poly_add_self, add_zero]
  have hg_coeff : g.coeff (D - Δ) = 1 := by
    change (f + X ^ D).coeff (D - Δ) = 1
    rw [coeff_add, hnext, coeff_X_pow, ite_eq_right (by omega), add_zero]
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hg_coeff; exact zero_ne_one hg_coeff
  have hg_deg : g.natDegree = D - Δ := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro r hr
      change (f + X ^ D).coeff r = 0
      rw [coeff_add, coeff_X_pow]
      by_cases hrD : r = D
      · rw [hrD, ite_eq_left rfl, ← hD, coeff_natDegree_eq_one hf, zmod2_add_self]
      · rw [ite_eq_right hrD, add_zero]
        by_cases hlt : r < D
        · exact hgap r hr hlt
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · exact le_natDegree_of_ne_zero (by rw [hg_coeff]; exact one_ne_zero)
  have hlt : g.natDegree < D := by omega
  have hΔeq : D - g.natDegree = Δ := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [hfg]
    exact S3_gap_natDegree_eq hg_ne hlt (by omega)
  · rw [hfg, ← hΔeq]
    exact (S3_gap_drop hg_ne hlt).1
  · rw [hfg, ← hΔeq]
    exact (S3_gap_drop hg_ne hlt).2

/-- Helper to read off the new `natDegree` after a gap jump directly from a truncated polynomial. -/
lemma natDegree_eq_of_trunc_coeff {p : (ZMod 2)[X]} {M D' : ℕ}
    (hD' : D' ≤ M) (h1 : p.coeff D' = 1)
    (h0 : ∀ r, D' < r → r ≤ M → p.coeff r = 0) :
    (trunc M p).natDegree = D' := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro r hr
    rw [coeff_trunc]
    split_ifs with hle
    · exact h0 r hr hle
    · rfl
  · apply le_natDegree_of_ne_zero
    rw [coeff_trunc, ite_eq_left hD', h1]
    exact one_ne_zero

/-! ### Low-Term Invariance Lemma -/

/-- **Low-Term Invariance**: If `f` and `g` have identical coefficients above degree `L`,
and `L + t < (S3^[t] g).natDegree`, then for all `i ≤ t`,
`(S3^[i] f).natDegree = (S3^[i] g).natDegree` and `S3^[i] f`, `S3^[i] g` agree above `L + i`. -/
theorem S3_low_term_invariance {f g : (ZMod 2)[X]} {L t : ℕ}
    (hagree : ∀ r > L, f.coeff r = g.coeff r)
    (hgt : L + t < (S3^[t] g).natDegree) :
    ∀ i ≤ t, (S3^[i] f).natDegree = (S3^[i] g).natDegree ∧
      ∀ r > L + i, (S3^[i] f).coeff r = (S3^[i] g).coeff r := by
  have natDeg_eq_of_agree : ∀ {p q : (ZMod 2)[X]} {M : ℕ},
      (∀ r > M, p.coeff r = q.coeff r) → M < q.natDegree → p.natDegree = q.natDegree := by
    intro p q M hM hq
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hq; omega
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro r hr
      rw [hM r (by omega)]
      exact coeff_eq_zero_of_natDegree_lt hr
    · apply le_natDegree_of_ne_zero
      rw [hM q.natDegree hq, coeff_natDegree_eq_one hq_ne]
      exact one_ne_zero
  intro i hi
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    have hq0 : L < g.natDegree := by
      have := S3_iter_natDegree_le t g
      omega
    exact ⟨natDeg_eq_of_agree hagree hq0, hagree⟩
  | succ i ih =>
    obtain ⟨hdeg_i, hagree_i⟩ := ih (Nat.le_of_succ_le hi)
    have hgt_next : L + (i + 1) < (S3^[i + 1] g).natDegree := by
      have := S3_iter_natDegree_antitone hi g
      omega
    have hgt_i : L + i < (S3^[i] g).natDegree := by
      have := S3_iter_natDegree_antitone (Nat.le_of_succ_le hi) g
      omega
    have hgf_ne : S3^[i] f ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hdeg_i; omega
    have hgg_ne : S3^[i] g ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hgt_i; omega
    have hagree_next : ∀ r > L + (i + 1), (S3^[i + 1] f).coeff r = (S3^[i + 1] g).coeff r := by
      intro r hr
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        S3_eq_of_ne_zero hgf_ne, S3_eq_of_ne_zero hgg_ne, hdeg_i]
      simp only [coeff_add, coeff_X_pow]
      have h1 : ((X + 1) * S3^[i] f).coeff r = (S3^[i] f).coeff (r - 1) + (S3^[i] f).coeff r := by
        rw [add_mul, one_mul, coeff_add]
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1, coeff_X_mul]
        rw [← hr1]
      have h2 : ((X + 1) * S3^[i] g).coeff r = (S3^[i] g).coeff (r - 1) + (S3^[i] g).coeff r := by
        rw [add_mul, one_mul, coeff_add]
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1, coeff_X_mul]
        rw [← hr1]
      rw [h1, h2, hagree_i (r - 1) (by omega), hagree_i r (by omega)]
    exact ⟨natDeg_eq_of_agree hagree_next hgt_next, hagree_next⟩

/-! ### Truncation Monotonicity -/

/-- **Truncation Monotonicity** (extending Alon–Behajaina–Paran Lemma 2.7(3) to all `f, g ∈ 𝔽₂[X]`):
If `g = f|_{≤ deg g}` and `deg g ≤ deg f`, then `deg (S3^[t] g) ≤ deg (S3^[t] f)` for all `t ∈ ℕ`. -/
theorem S3_trunc_monotone {f g : (ZMod 2)[X]}
    (hle : g.natDegree ≤ f.natDegree) (htr : trunc g.natDegree f = g) :
    ∀ t : ℕ, (S3^[t] g).natDegree ≤ (S3^[t] f).natDegree := by
  intro t
  induction t with
  | zero => simpa using hle
  | succ t ih =>
    set r := (S3^[t + 1] g).natDegree with hr_def
    by_cases hr0 : r = 0
    · exact hr0 ▸ Nat.zero_le _
    · have hsg_ne : S3^[t + 1] g ≠ 0 := by
        intro h0
        apply hr0
        rw [hr_def, h0, natDegree_zero]
      have hg_t_ne : S3^[t] g ≠ 0 := by
        intro h0
        rw [Function.iterate_succ_apply', h0, S3_zero] at hsg_ne
        exact hsg_ne rfl
      have hr_le_gt : r ≤ (S3^[t] g).natDegree :=
        S3_iter_natDegree_antitone (Nat.le_succ t) g
      have hsf_t_ne : S3^[t] f ≠ 0 := by
        intro h0
        have : (S3^[t] g).natDegree ≤ 0 := by rwa [h0, natDegree_zero] at ih
        omega
      have hr_le_ft : r ≤ (S3^[t] f).natDegree := le_trans hr_le_gt ih
      have hr_le_g : r ≤ g.natDegree := le_trans hr_le_gt (S3_iter_natDegree_le t g)
      have hcf : (S3^[t + 1] f).coeff r = 1 := by
        rw [S3_iter_succ_eq_trunc_prev hsf_t_ne, coeff_trunc, ite_eq_left hr_le_ft]
        rw [← coeff_mul_trunc_eq ((X + 1) ^ (t + 1)) f hr_le_g, htr]
        have hcg : ((X + 1) ^ (t + 1) * g).coeff r = (S3^[t + 1] g).coeff r := by
          rw [S3_iter_succ_eq_trunc_prev hg_t_ne, coeff_trunc, ite_eq_left hr_le_gt]
        rw [hcg, hr_def]
        exact coeff_natDegree_eq_one hsg_ne
      exact le_natDegree_of_ne_zero (by rw [hcf]; exact one_ne_zero)

/-! ### Period-Power Collapse -/

/-- Over `𝔽₂[X]`, `(X + 1)^(2^R) = X^(2^R) + 1`. -/
lemma one_add_X_pow_two_pow (R : ℕ) :
    (X + 1 : (ZMod 2)[X]) ^ (2 ^ R) = X ^ (2 ^ R) + 1 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [pow_succ, pow_mul, ih]
    have hsq : ∀ a b : (ZMod 2)[X], (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      have : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
      rw [this, poly_add_self, add_zero]
    rw [hsq, ← pow_mul, one_pow]

/-- **Period-Power Collapse**: If `f.natDegree < 2^R`, then
`S3^[2^R] f = trunc (deg (S3^[2^R] f)) f`. -/
theorem S3_period_power_collapse {f : (ZMod 2)[X]} {R : ℕ} (hdeg : f.natDegree < 2 ^ R) :
    S3^[2 ^ R] f = trunc (S3^[2 ^ R] f).natDegree f := by
  conv_lhs => rw [S3_iter_eq_trunc (2 ^ R) f, one_add_X_pow_two_pow R]
  have hle : (S3^[2 ^ R] f).natDegree < 2 ^ R :=
    lt_of_le_of_lt (S3_iter_natDegree_le _ f) hdeg
  ext r
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hr
  · rw [add_mul, one_mul, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), zero_add]
  · rfl

end PolyCollatz
