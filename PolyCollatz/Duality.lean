import PolyCollatz.Basic
import PolyCollatz.Truncation

/-!
# Reversal Duality, Universal Termination, and Inselmann Conjugacy (`T`, `T1`, `T3`, `S3`, `That`)

This module proves:
1. Universal termination of `S3` on all odd polynomials (`terminates_S3_of_odd`).
2. Polynomial reversal duality (`rev_T3_eq_S3_rev`, Alon–Behajaina–Paran Lemma 2.4(1)):
   for every odd `f ∈ 𝔽₂[X]`, `(T3 f).reverse = S3 f.reverse`.
3. Universal termination of `T` and `T1` on all nonzero polynomials (`terminates_T_of_ne_zero`,
   `terminates_T1_of_ne_zero`).
4. Exact stopping-time duality (Alon–Behajaina–Paran Lemma 2.2 & 2.4(2)):
   - `stopTime T f = 2 * stopTime S3 f.reverse + f.natDegree` for odd `f`.
   - `stopTime T1 f = stopTime S3 f.reverse + f.natDegree` for odd `f`.
   - `two_mul_stopTime_T1_eq_stopTime_T_add_natDegree`: `2 * stopTime T1 f = stopTime T f + f.natDegree`
     for every nonzero `f ∈ 𝔽₂[X]`.
5. Self-reciprocity (palindromicity) of `polyQ n m`: `(polyQ n m).reverse = polyQ n m`.
6. Pure-polynomial formalization of Inselmann's conjugating bijection `Phi` / `PhiInv`
   (`PhiInv_Phi`, `Phi_PhiInv`) and conjugated operator `That = Phi ∘ T1 ∘ PhiInv`
   (`arXiv:2401.12781v2`, Remark 3.8): piecewise equivalence (`That_eq_piecewise`) and
   exact stopping-time shift `stopTime That f = stopTime T1 f - 1` for odd `f ≠ 1`
   (`stopTime_That_eq_stopTime_T1_sub_one`).
-/

open Polynomial

namespace PolyCollatz

/-! ### Universal termination of `S3` on odd polynomials -/

/-- Every odd polynomial `f ∈ 𝔽₂[X]` terminates under `S3`. -/
theorem terminates_S3_of_odd : ∀ (d : ℕ) (f : (ZMod 2)[X]),
    f.natDegree ≤ d → f.coeff 0 = 1 → Terminates S3 f := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hdeg hodd
    by_cases h0 : f.natDegree = 0
    · exact ⟨0, (eq_one_iff_natDegree_zero hodd).mpr h0⟩
    · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero h0
      set D := f.natDegree
      set g := f + X ^ D
      have hfg : f = X ^ D + g := by
        have : X ^ D + (f + X ^ D) = f + (X ^ D + X ^ D) := by ring
        rw [this, poly_add_self, add_zero]
      have hg0 : g.coeff 0 = 1 := by
        change (f + X ^ D).coeff 0 = 1
        rw [coeff_add, hodd, coeff_X_pow, ite_eq_right (by omega), add_zero]
      have hg_ne : g ≠ 0 := ne_zero_of_coeff_zero_eq_one hg0
      have hg_lt : g.natDegree < D := by
        have hle : g.natDegree ≤ D - 1 := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro r hr
          change (f + X ^ D).coeff r = 0
          rw [coeff_add, coeff_X_pow]
          by_cases hrD : r = D
          · rw [hrD, ite_eq_left rfl, coeff_natDegree_eq_one (ne_zero_of_coeff_zero_eq_one hodd),
              zmod2_add_self]
          · rw [ite_eq_right hrD, add_zero]
            exact coeff_eq_zero_of_natDegree_lt (by omega)
        omega
      set Δ := D - g.natDegree
      have hdrop : (S3^[Δ] f).natDegree < D := by
        rw [hfg]
        exact (S3_gap_drop hg_ne hg_lt).1
      have hodd' : (S3^[Δ] f).coeff 0 = 1 := S3_iter_coeff_zero_of_odd hodd Δ
      obtain ⟨t, ht⟩ := ih (S3^[Δ] f).natDegree (lt_of_lt_of_le hdrop hdeg) (S3^[Δ] f) le_rfl hodd'
      refine ⟨t + Δ, ?_⟩
      rw [Function.iterate_add_apply]
      exact ht

lemma terminates_S3 {f : (ZMod 2)[X]} (hodd : f.coeff 0 = 1) : Terminates S3 f :=
  terminates_S3_of_odd f.natDegree f le_rfl hodd

/-- Stopping time monotonicity under truncation for odd polynomials. -/
theorem stopTime_S3_le_of_trunc {f g : (ZMod 2)[X]}
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (hle : g.natDegree ≤ f.natDegree) (htr : trunc g.natDegree f = g) :
    stopTime S3 g ≤ stopTime S3 f := by
  have hterm_f := terminates_S3 hf
  have hdeg_le := S3_trunc_monotone hle htr (stopTime S3 f)
  have hf1 : S3^[stopTime S3 f] f = 1 := stopTime_spec hterm_f
  rw [hf1, natDegree_one] at hdeg_le
  have hg1 : S3^[stopTime S3 f] g = 1 :=
    (eq_one_iff_natDegree_zero (S3_iter_coeff_zero_of_odd hg _)).mpr (Nat.eq_zero_of_le_zero hdeg_le)
  exact stopTime_le_of_eq_one hg1

/-! ### `divX` and `stripX` helpers -/

lemma coeff_divX_iter (k : ℕ) (f : (ZMod 2)[X]) (n : ℕ) :
    (Polynomial.divX^[k] f).coeff n = f.coeff (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    ring_nf

lemma X_pow_mul_divX_iter {k : ℕ} {f : (ZMod 2)[X]}
    (hk : ∀ i < k, f.coeff i = 0) :
    X ^ k * Polynomial.divX^[k] f = f := by
  ext n
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_divX_iter, Nat.sub_add_cancel h]
  · exact (hk n (by omega)).symm

lemma X_pow_mul_stripX (f : (ZMod 2)[X]) :
    X ^ f.natTrailingDegree * stripX f = f := by
  unfold stripX
  apply X_pow_mul_divX_iter
  intro i hi
  exact coeff_eq_zero_of_lt_natTrailingDegree hi

lemma stripX_coeff_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : (stripX f).coeff 0 = 1 := by
  unfold stripX
  rw [coeff_divX_iter, zero_add]
  exact zmod2_eq_one_of_ne_zero (coeff_natTrailingDegree_ne_zero.mpr hf)

lemma stripX_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : stripX f ≠ 0 :=
  ne_zero_of_coeff_zero_eq_one (stripX_coeff_zero hf)

lemma natDegree_eq_natTrailingDegree_add_stripX {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    f.natDegree = f.natTrailingDegree + (stripX f).natDegree := by
  have hXne : (X : (ZMod 2)[X]) ≠ 0 := X_ne_zero
  have hXdeg : ((X : (ZMod 2)[X]) ^ f.natTrailingDegree).natDegree = f.natTrailingDegree :=
    natDegree_X_pow _
  conv_lhs => rw [← X_pow_mul_stripX f]
  rw [natDegree_mul (pow_ne_zero _ hXne) (stripX_ne_zero hf), hXdeg]

lemma T_iter_divX {k : ℕ} {f : (ZMod 2)[X]} (hk : ∀ i < k, f.coeff i = 0) :
    T^[k] f = Polynomial.divX^[k] f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h0 : f.coeff 0 = 0 := hk 0 (Nat.zero_lt_succ k)
    have hTf : T f = f.divX := by unfold T; rw [ite_eq_left h0]
    rw [hTf]
    apply ih
    intro i hi
    rw [coeff_divX]
    exact hk (i + 1) (by omega)

lemma T1_iter_divX {k : ℕ} {f : (ZMod 2)[X]} (hk : ∀ i < k, f.coeff i = 0) :
    T1^[k] f = Polynomial.divX^[k] f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h0 : f.coeff 0 = 0 := hk 0 (Nat.zero_lt_succ k)
    have hTf : T1 f = f.divX := by unfold T1; rw [ite_eq_left h0]
    rw [hTf]
    apply ih
    intro i hi
    rw [coeff_divX]
    exact hk (i + 1) (by omega)

lemma T_iter_stripX (f : (ZMod 2)[X]) : T^[f.natTrailingDegree] f = stripX f :=
  T_iter_divX (fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi)

lemma T1_iter_stripX (f : (ZMod 2)[X]) : T1^[f.natTrailingDegree] f = stripX f :=
  T1_iter_divX (fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi)

/-! ### Reversal properties and `T3`–`S3` duality -/

lemma natTrailingDegree_eq_zero_of_odd {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    f.natTrailingDegree = 0 := by
  rw [natTrailingDegree_eq_zero]
  right
  rw [h]
  exact one_ne_zero

lemma reverse_natDegree_of_odd {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    f.reverse.natDegree = f.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero_of_odd h, Nat.sub_zero]

lemma reverse_coeff_zero_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    f.reverse.coeff 0 = 1 := by
  rw [coeff_zero_reverse]
  exact leadingCoeff_eq_one hf

lemma reverse_reverse_of_odd {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    f.reverse.reverse = f := by
  nth_rw 1 [reverse]
  rw [reverse_natDegree_of_odd h, reverse, reflect_reflect]

lemma reverse_eq_one_iff {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    f.reverse = 1 ↔ f = 1 := by
  constructor
  · intro hr
    have := congr_arg reverse hr
    rw [reverse_reverse_of_odd h, show (1 : (ZMod 2)[X]).reverse = 1 by simp [reverse]] at this
    exact this
  · intro hf; rw [hf]; simp [reverse]

lemma reverse_X_add_one : (X + 1 : (ZMod 2)[X]).reverse = X + 1 := by
  have hC1 : (1 : (ZMod 2)[X]) = C 1 := (map_one C).symm
  rw [hC1, reverse_add_C, natDegree_X, pow_one, ← hC1, one_mul]
  have hrevX : (X : (ZMod 2)[X]).reverse = 1 := by
    rw [reverse, natDegree_X, reflect_one_X]
  rw [hrevX, add_comm]

/-- For an odd polynomial `f`, `((X + 1) * f + 1).coeff 0 = 0`. -/
lemma odd_step_coeff_zero {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    ((X + 1) * f + 1).coeff 0 = 0 := by
  rw [coeff_add, add_mul, one_mul, coeff_add, coeff_X_mul_zero, zero_add, h, coeff_one]
  simp

/-- For an odd polynomial `f`, `(X + 1) * f + 1 ≠ 0`. -/
lemma odd_step_ne_zero {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    (X + 1) * f + 1 ≠ 0 := by
  have hdeg : ((X + 1) * f).natDegree = f.natDegree + 1 :=
    S1_natDegree (ne_zero_of_coeff_zero_eq_one h)
  intro h0
  have hlead : ((X + 1) * f + 1).coeff (f.natDegree + 1) = 0 := by rw [h0, coeff_zero]
  rw [coeff_add, coeff_one, ite_eq_right (by omega), add_zero] at hlead
  have h1 : ((X + 1) * f).coeff (f.natDegree + 1) = 1 := by
    rw [← hdeg]
    exact coeff_natDegree_eq_one (S1_ne_zero (ne_zero_of_coeff_zero_eq_one h))
  rw [h1] at hlead
  exact one_ne_zero hlead

lemma odd_step_natDegree {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    ((X + 1) * f + 1).natDegree = f.natDegree + 1 := by
  have hS1 : ((X + 1) * f).natDegree = f.natDegree + 1 :=
    S1_natDegree (ne_zero_of_coeff_zero_eq_one h)
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hS1
  · rw [natDegree_one, hS1]; omega

lemma odd_step_natTrailingDegree_pos {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    1 ≤ ((X + 1) * f + 1).natTrailingDegree := by
  by_contra hlt
  have h0 : ((X + 1) * f + 1).natTrailingDegree = 0 := by omega
  have hne := coeff_natTrailingDegree_ne_zero.mpr (odd_step_ne_zero h)
  rw [h0, odd_step_coeff_zero h] at hne
  exact hne rfl

lemma T3_coeff_zero_of_odd {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) : (T3 f).coeff 0 = 1 :=
  stripX_coeff_zero (odd_step_ne_zero h)

/-- **Alon–Behajaina–Paran Lemma 2.4(1)**: For every odd `f ∈ 𝔽₂[X]`, `(T3 f).reverse = S3 f.reverse`. -/
theorem rev_T3_eq_S3_rev {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    (T3 f).reverse = S3 f.reverse := by
  unfold T3
  set g := (X + 1) * f + 1
  have hg_rev : (stripX g).reverse = g.reverse := by
    conv_rhs => rw [← X_pow_mul_stripX g]
    rw [reverse_X_pow_mul]
  rw [hg_rev]
  change ((X + 1) * f + 1).reverse = S3 f.reverse
  have hC1 : (1 : (ZMod 2)[X]) = C 1 := map_one C |>.symm
  rw [hC1, reverse_add_C, ← hC1, one_mul, reverse_mul_of_domain, reverse_X_add_one]
  have hf_ne : f ≠ 0 := ne_zero_of_coeff_zero_eq_one h
  have hrev_ne : f.reverse ≠ 0 := by rwa [ne_eq, reverse_eq_zero]
  rw [S3_eq_of_ne_zero hrev_ne, reverse_natDegree_of_odd h]
  have hS1 : ((X + 1) * f).natDegree = f.natDegree + 1 := S1_natDegree hf_ne
  rw [hS1]

lemma rev_T3_iter {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) (t : ℕ) :
    (T3^[t] f).reverse = S3^[t] f.reverse := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hodd_t : (T3^[t] f).coeff 0 = 1 := by
      clear ih
      induction t with
      | zero => simpa using h
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        exact T3_coeff_zero_of_odd ihk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rev_T3_eq_S3_rev hodd_t, ih]

lemma T3_iter_coeff_zero_of_odd {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) (t : ℕ) :
    (T3^[t] f).coeff 0 = 1 := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact T3_coeff_zero_of_odd ih

/-- **Alon–Behajaina–Paran Lemma 2.4(2)**: For odd `f`, `T3` terminates and
`stopTime T3 f = stopTime S3 f.reverse`. -/
theorem stopTime_T3_eq_S3_rev {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    Terminates T3 f ∧ stopTime T3 f = stopTime S3 f.reverse := by
  have hrev_odd : f.reverse.coeff 0 = 1 :=
    reverse_coeff_zero_of_ne_zero (ne_zero_of_coeff_zero_eq_one h)
  have htermS := terminates_S3 hrev_odd
  set t := stopTime S3 f.reverse
  have ht1 : T3^[t] f = 1 := by
    rw [← reverse_eq_one_iff (T3_iter_coeff_zero_of_odd h t), rev_T3_iter h t]
    exact stopTime_spec htermS
  refine ⟨⟨t, ht1⟩, stopTime_eq_of_spec ht1 ?_⟩
  intro s hs heq
  have hrev_eq : S3^[s] f.reverse = 1 := by
    rw [← rev_T3_iter h s, heq]; simp [reverse]
  exact stopTime_min htermS hs hrev_eq

/-! ### Exact stopping-time relations for `T` and `T1` (ABP Lemma 2.2) -/

/-- **Alon–Behajaina–Paran Lemma 2.2 + 2.4**: For every odd `f ∈ 𝔽₂[X]`, `T` terminates on `f` and
`stopTime T f = 2 * stopTime S3 f.reverse + f.natDegree`. -/
theorem stopTime_T_of_odd : ∀ (k : ℕ) (f : (ZMod 2)[X]),
    f.coeff 0 = 1 → stopTime S3 f.reverse = k →
    Terminates T f ∧ stopTime T f = 2 * k + f.natDegree := by
  intro k
  induction k with
  | zero =>
    intro f hodd hk
    have hrev_odd : f.reverse.coeff 0 = 1 :=
      reverse_coeff_zero_of_ne_zero (ne_zero_of_coeff_zero_eq_one hodd)
    have hrev1 : f.reverse = 1 := by
      have := stopTime_spec (terminates_S3 hrev_odd)
      rwa [hk, Function.iterate_zero, id_eq] at this
    have hf1 : f = 1 := (reverse_eq_one_iff hodd).mp hrev1
    rw [hf1, natDegree_one]
    exact ⟨terminates_one T, by simp⟩
  | succ k ih =>
    intro f hodd hk
    have hrev_odd : f.reverse.coeff 0 = 1 :=
      reverse_coeff_zero_of_ne_zero (ne_zero_of_coeff_zero_eq_one hodd)
    have hf_ne_one : f ≠ 1 := by
      intro hf1
      rw [hf1, show (1 : (ZMod 2)[X]).reverse = 1 by simp [reverse], stopTime_one] at hk
      omega
    set h1 := (X + 1) * f + 1
    set r := h1.natTrailingDegree
    set g := T3 f
    have hg_eq : g = stripX h1 := rfl
    have hg_odd : g.coeff 0 = 1 := T3_coeff_zero_of_odd hodd
    have hrev_g : g.reverse = S3 f.reverse := rev_T3_eq_S3_rev hodd
    have hk_g : stopTime S3 g.reverse = k := by
      rw [hrev_g]
      have hmin1 : ∀ s < 1, S3^[s] f.reverse ≠ 1 := by
        intro s hs
        have hs0 : s = 0 := by omega
        rw [hs0, Function.iterate_zero, id_eq]
        intro h1'
        exact hf_ne_one ((reverse_eq_one_iff hodd).mp h1')
      have hadd := (stopTime_iterate_add (F := S3) (f := f.reverse) (g := S3 f.reverse) (k := 1)
        rfl hmin1 (terminates_S3 (S3_coeff_zero_of_odd hrev_odd))).2
      omega
    obtain ⟨hterm_g, hstop_g⟩ := ih g hg_odd hk_g
    have hTf : T f = h1 := by
      unfold T
      rw [ite_eq_right (by rw [hodd]; exact one_ne_zero)]
    have hT_reach : T^[r + 1] f = g := by
      rw [Function.iterate_succ_apply, hTf]
      exact T_iter_stripX h1
    have hT_min : ∀ s < r + 1, T^[s] f ≠ 1 := by
      intro s hs
      cases s with
      | zero => simpa using hf_ne_one
      | succ s' =>
        rw [Function.iterate_succ_apply, hTf]
        have hs'_lt : s' < r := by omega
        rw [T_iter_divX (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree (lt_trans hi hs'_lt))]
        intro h1eq
        have hc0 : (Polynomial.divX^[s'] h1).coeff 0 = 1 := by rw [h1eq, coeff_one]; simp
        rw [coeff_divX_iter, zero_add] at hc0
        have hc0' : h1.coeff s' = 0 := coeff_eq_zero_of_lt_natTrailingDegree hs'_lt
        rw [hc0'] at hc0
        exact zero_ne_one hc0
    obtain ⟨hterm_f, hstop_f⟩ := stopTime_iterate_add hT_reach hT_min hterm_g
    have hdeg_rel : f.natDegree + 1 = r + g.natDegree := by
      rw [← odd_step_natDegree hodd]
      exact natDegree_eq_natTrailingDegree_add_stripX (odd_step_ne_zero hodd)
    refine ⟨hterm_f, ?_⟩
    rw [hstop_f, hstop_g]
    omega

/-- **Exact Shortcut Duality (`T1`)**: For every odd `f ∈ 𝔽₂[X]`, `T1` terminates on `f` and
`stopTime T1 f = stopTime S3 f.reverse + f.natDegree`. -/
theorem stopTime_T1_of_odd : ∀ (k : ℕ) (f : (ZMod 2)[X]),
    f.coeff 0 = 1 → stopTime S3 f.reverse = k →
    Terminates T1 f ∧ stopTime T1 f = k + f.natDegree := by
  intro k
  induction k with
  | zero =>
    intro f hodd hk
    have hrev_odd : f.reverse.coeff 0 = 1 :=
      reverse_coeff_zero_of_ne_zero (ne_zero_of_coeff_zero_eq_one hodd)
    have hrev1 : f.reverse = 1 := by
      have := stopTime_spec (terminates_S3 hrev_odd)
      rwa [hk, Function.iterate_zero, id_eq] at this
    have hf1 : f = 1 := (reverse_eq_one_iff hodd).mp hrev1
    rw [hf1, natDegree_one]
    exact ⟨terminates_one T1, by simp⟩
  | succ k ih =>
    intro f hodd hk
    have hrev_odd : f.reverse.coeff 0 = 1 :=
      reverse_coeff_zero_of_ne_zero (ne_zero_of_coeff_zero_eq_one hodd)
    have hf_ne_one : f ≠ 1 := by
      intro hf1
      rw [hf1, show (1 : (ZMod 2)[X]).reverse = 1 by simp [reverse], stopTime_one] at hk
      omega
    set h1 := (X + 1) * f + 1
    set r := h1.natTrailingDegree
    have hr1 : 1 ≤ r := odd_step_natTrailingDegree_pos hodd
    set g := T3 f
    have hg_odd : g.coeff 0 = 1 := T3_coeff_zero_of_odd hodd
    have hrev_g : g.reverse = S3 f.reverse := rev_T3_eq_S3_rev hodd
    have hk_g : stopTime S3 g.reverse = k := by
      rw [hrev_g]
      have hmin1 : ∀ s < 1, S3^[s] f.reverse ≠ 1 := by
        intro s hs
        have hs0 : s = 0 := by omega
        rw [hs0, Function.iterate_zero, id_eq]
        intro h1'
        exact hf_ne_one ((reverse_eq_one_iff hodd).mp h1')
      have hadd := (stopTime_iterate_add (F := S3) (f := f.reverse) (g := S3 f.reverse) (k := 1)
        rfl hmin1 (terminates_S3 (S3_coeff_zero_of_odd hrev_odd))).2
      omega
    obtain ⟨hterm_g, hstop_g⟩ := ih g hg_odd hk_g
    have hT1f : T1 f = h1.divX := by
      unfold T1
      rw [ite_eq_right (by rw [hodd]; exact one_ne_zero)]
    have hT1_reach : T1^[r] f = g := by
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr_eq, Function.iterate_succ_apply, hT1f]
      rw [T1_iter_divX (fun i hi => by
        rw [coeff_divX]
        exact coeff_eq_zero_of_lt_natTrailingDegree (by omega))]
      change Polynomial.divX^[r - 1] (Polynomial.divX h1) = Polynomial.divX^[r] h1
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hr_eq]
    have hT1_min : ∀ s < r, T1^[s] f ≠ 1 := by
      intro s hs
      cases s with
      | zero => simpa using hf_ne_one
      | succ s' =>
        rw [Function.iterate_succ_apply, hT1f]
        have hs'_lt : s' < r - 1 := by omega
        rw [T1_iter_divX (fun i hi => by
          rw [coeff_divX]
          exact coeff_eq_zero_of_lt_natTrailingDegree (by omega))]
        intro h1eq
        have hc0 : (Polynomial.divX^[s'] h1.divX).coeff 0 = 1 := by rw [h1eq, coeff_one]; simp
        rw [coeff_divX_iter, zero_add, coeff_divX] at hc0
        have hc0' : h1.coeff (s' + 1) = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
        rw [hc0'] at hc0
        exact zero_ne_one hc0
    obtain ⟨hterm_f, hstop_f⟩ := stopTime_iterate_add hT1_reach hT1_min hterm_g
    have hdeg_rel : f.natDegree + 1 = r + g.natDegree := by
      rw [← odd_step_natDegree hodd]
      exact natDegree_eq_natTrailingDegree_add_stripX (odd_step_ne_zero hodd)
    refine ⟨hterm_f, ?_⟩
    rw [hstop_f, hstop_g]
    omega

theorem stopTime_T_eq_two_mul_S3_add_natDegree {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    Terminates T f ∧ stopTime T f = 2 * stopTime S3 f.reverse + f.natDegree :=
  stopTime_T_of_odd (stopTime S3 f.reverse) f h rfl

theorem stopTime_T1_eq_S3_add_natDegree {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    Terminates T1 f ∧ stopTime T1 f = stopTime S3 f.reverse + f.natDegree :=
  stopTime_T1_of_odd (stopTime S3 f.reverse) f h rfl

/-- Universal termination of `T` on all nonzero polynomials in `𝔽₂[X]`. -/
theorem terminates_T_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : Terminates T f := by
  have hodd : (stripX f).coeff 0 = 1 := stripX_coeff_zero hf
  obtain ⟨t, ht⟩ := (stopTime_T_eq_two_mul_S3_add_natDegree hodd).1
  refine ⟨t + f.natTrailingDegree, ?_⟩
  rw [Function.iterate_add_apply, T_iter_stripX]
  exact ht

/-- Universal termination of `T1` on all nonzero polynomials in `𝔽₂[X]`. -/
theorem terminates_T1_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : Terminates T1 f := by
  have hodd : (stripX f).coeff 0 = 1 := stripX_coeff_zero hf
  obtain ⟨t, ht⟩ := (stopTime_T1_eq_S3_add_natDegree hodd).1
  refine ⟨t + f.natTrailingDegree, ?_⟩
  rw [Function.iterate_add_apply, T1_iter_stripX]
  exact ht

/-- Exact stopping time of `T` for any nonzero polynomial `f` via its odd core `stripX f`. -/
lemma stopTime_T_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    stopTime T f = 2 * stopTime S3 (stripX f).reverse + f.natDegree := by
  have hodd : (stripX f).coeff 0 = 1 := stripX_coeff_zero hf
  obtain ⟨hterm_g, hstop_g⟩ := stopTime_T_eq_two_mul_S3_add_natDegree hodd
  have hmin : ∀ s < f.natTrailingDegree, T^[s] f ≠ 1 := by
    intro s hs heq
    rw [T_iter_divX (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree (lt_trans hi hs))] at heq
    have hc0 : (Polynomial.divX^[s] f).coeff 0 = 1 := by rw [heq, coeff_one]; simp
    rw [coeff_divX_iter, zero_add, coeff_eq_zero_of_lt_natTrailingDegree hs] at hc0
    exact zero_ne_one hc0
  have hadd := (stopTime_iterate_add (T_iter_stripX f) hmin hterm_g).2
  have hdeg := natDegree_eq_natTrailingDegree_add_stripX hf
  omega

/-- Exact stopping time of `T1` for any nonzero polynomial `f` via its odd core `stripX f`. -/
lemma stopTime_T1_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    stopTime T1 f = stopTime S3 (stripX f).reverse + f.natDegree := by
  have hodd : (stripX f).coeff 0 = 1 := stripX_coeff_zero hf
  obtain ⟨hterm_g, hstop_g⟩ := stopTime_T1_eq_S3_add_natDegree hodd
  have hmin : ∀ s < f.natTrailingDegree, T1^[s] f ≠ 1 := by
    intro s hs heq
    rw [T1_iter_divX (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree (lt_trans hi hs))] at heq
    have hc0 : (Polynomial.divX^[s] f).coeff 0 = 1 := by rw [heq, coeff_one]; simp
    rw [coeff_divX_iter, zero_add, coeff_eq_zero_of_lt_natTrailingDegree hs] at hc0
    exact zero_ne_one hc0
  have hadd := (stopTime_iterate_add (T1_iter_stripX f) hmin hterm_g).2
  have hdeg := natDegree_eq_natTrailingDegree_add_stripX hf
  omega

/-- Universal exact relation between `T` and `T1` stopping times for all nonzero `f ∈ 𝔽₂[X]`:
`2 * stopTime T1 f = stopTime T f + f.natDegree`. -/
theorem two_mul_stopTime_T1_eq_stopTime_T_add_natDegree {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    2 * stopTime T1 f = stopTime T f + f.natDegree := by
  rw [stopTime_T_of_ne_zero hf, stopTime_T1_of_ne_zero hf]
  omega

/-! ### Palindromicity of `polyQ` -/

/-- `polyQ n m` is self-reciprocal: `(polyQ n m).reverse = polyQ n m`. -/
theorem reverse_polyQ (n m : ℕ) : (polyQ n m).reverse = polyQ n m := by
  set q := 2 ^ n + 1
  have hq : 0 < q := by positivity
  ext r
  rw [coeff_reverse, polyQ_natDegree]
  by_cases hr : r ≤ m * q
  · rw [revAt_le hr, polyQ_coeff, polyQ_coeff]
    have hiff : ((m * q - r) % q = 0 ∧ (m * q - r) / q ≤ m) ↔ (r % q = 0 ∧ r / q ≤ m) := by
      constructor
      · rintro ⟨hmod, _⟩
        have hdiv : q ∣ m * q - r := Nat.dvd_of_mod_eq_zero hmod
        have hmul : q ∣ m * q := dvd_mul_left q m
        have hr_dvd : q ∣ r := by
          have := Nat.dvd_sub hmul hdiv
          rwa [Nat.sub_sub_self hr] at this
        refine ⟨Nat.mod_eq_zero_of_dvd hr_dvd, ?_⟩
        exact Nat.div_le_of_le_mul (by rwa [mul_comm])
      · rintro ⟨hmod, _⟩
        have hr_dvd : q ∣ r := Nat.dvd_of_mod_eq_zero hmod
        have hmul : q ∣ m * q := dvd_mul_left q m
        have hsub_dvd : q ∣ m * q - r := Nat.dvd_sub hmul hr_dvd
        refine ⟨Nat.mod_eq_zero_of_dvd hsub_dvd, ?_⟩
        exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.sub_le _ _)
    by_cases hcond : r % q = 0 ∧ r / q ≤ m
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
    · rw [ite_eq_right (fun h' => hcond (hiff.mp h')), ite_eq_right hcond]
  · have hlt : m * q < r := by omega
    rw [revAt_eq_self_of_lt hlt]

/-! ### Conjugated Operator `That` (Inselmann, `arXiv:2401.12781v2`, Remark 3.8) -/

/-- Inverse bijection `Φ⁻¹(f) = [P⁻¹(f)] = [(x + 1)/x · f] = f + f.divX` on `𝔽₂[X]`. -/
noncomputable def PhiInv (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  f + f.divX

/-- Forward bijection `Φ(g) = [P(g)] = [x/(x + 1) · g]` on `𝔽₂[X]`, given explicitly by
`∑_{k ≤ deg g} (∑_{k ≤ j ≤ deg g} g_j) x^k`. -/
noncomputable def Phi (g : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range (g.natDegree + 1),
    C (∑ j ∈ Finset.Ico k (g.natDegree + 1), g.coeff j) * X ^ k

lemma coeff_PhiInv (f : (ZMod 2)[X]) (k : ℕ) :
    (PhiInv f).coeff k = f.coeff k + f.coeff (k + 1) := by
  simp [PhiInv, coeff_divX]

lemma coeff_Phi (g : (ZMod 2)[X]) (k : ℕ) :
    (Phi g).coeff k = ∑ j ∈ Finset.Ico k (g.natDegree + 1), g.coeff j := by
  unfold Phi
  rw [coeff_finset_sum_poly]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (g.natDegree + 1)) k]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range] at hk
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]

lemma PhiInv_Phi (g : (ZMod 2)[X]) : PhiInv (Phi g) = g := by
  ext k
  rw [coeff_PhiInv, coeff_Phi, coeff_Phi]
  by_cases hk : k < g.natDegree + 1
  · have hsplit : Finset.Ico k (g.natDegree + 1) =
        insert k (Finset.Ico (k + 1) (g.natDegree + 1)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [add_assoc, zmod2_add_self, add_zero]
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega),
      Finset.sum_empty, add_zero]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma natDegree_PhiInv_le (f : (ZMod 2)[X]) : (PhiInv f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_PhiInv, coeff_eq_zero_of_natDegree_lt hk,
    coeff_eq_zero_of_natDegree_lt (by omega), add_zero]

private lemma sum_Ico_add_succ_zmod2 (a : ℕ → ZMod 2) (k M : ℕ) (hk : k ≤ M) :
    ∑ j ∈ Finset.Ico k M, (a j + a (j + 1)) = a k + a M := by
  induction M, hk using Nat.le_induction with
  | base => simp [zmod2_add_self]
  | succ m hm ih =>
    have hsplit : Finset.Ico k (m + 1) = insert m (Finset.Ico k m) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    calc (a m + a (m + 1)) + (a k + a m)
        = a k + (a m + a m) + a (m + 1) := by ring
      _ = a k + a (m + 1) := by rw [zmod2_add_self, add_zero]

lemma Phi_PhiInv (f : (ZMod 2)[X]) : Phi (PhiInv f) = f := by
  ext k
  rw [coeff_Phi]
  have hle : (PhiInv f).natDegree ≤ f.natDegree := natDegree_PhiInv_le f
  have hsum_eq : ∑ j ∈ Finset.Ico k ((PhiInv f).natDegree + 1), (PhiInv f).coeff j =
      ∑ j ∈ Finset.Ico k (f.natDegree + 1), (PhiInv f).coeff j := by
    apply Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega))
    intro j hj hnot
    rw [Finset.mem_Ico] at hj hnot
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hsum_eq]
  by_cases hk : k ≤ f.natDegree + 1
  · simp_rw [coeff_PhiInv]
    rw [sum_Ico_add_succ_zmod2 (fun j => f.coeff j) k (f.natDegree + 1) hk]
    have hz : f.coeff (f.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
    rw [hz, add_zero]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma PhiInv_one : PhiInv 1 = 1 := by
  ext k
  rw [coeff_PhiInv, coeff_one, coeff_one]
  cases k <;> simp

lemma Phi_one : Phi 1 = 1 := by
  calc Phi 1 = Phi (PhiInv 1) := by rw [PhiInv_one]
    _ = 1 := Phi_PhiInv 1

/-- Inselmann's conjugated map `T̂(f) = Φ(T₁(Φ⁻¹(f)))` (`arXiv:2401.12781v2`, Remark 3.8). -/
noncomputable def That (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Phi (T1 (PhiInv f))

/-- Equivalence between `That` and the explicit piecewise formula in Inselmann
(`arXiv:2401.12781v2`, Remark 3.8):
`T̂(f) = (f + f(0))/x` if `(Φ⁻¹ f)(0) = 0`, and `((x + 1)f + f(0))/x` if `(Φ⁻¹ f)(0) = 1`. -/
theorem That_eq_piecewise (f : (ZMod 2)[X]) :
    That f =
      if (PhiInv f).coeff 0 = 0 then (f + C (f.coeff 0)).divX
      else ((X + 1) * f + C (f.coeff 0)).divX := by
  -- Since `Phi` and `PhiInv` are mutual inverses, it suffices to apply `PhiInv` to both sides.
  have hinj : ∀ p q : (ZMod 2)[X], PhiInv p = PhiInv q → p = q := by
    intro p q hpq
    rw [← Phi_PhiInv p, ← Phi_PhiInv q, hpq]
  apply hinj
  rw [That, PhiInv_Phi]
  unfold T1
  split_ifs with h0
  · ext k
    rw [coeff_divX, coeff_PhiInv, coeff_PhiInv, coeff_divX, coeff_divX,
      coeff_add, coeff_add, coeff_C, coeff_C]
    simp
  · ext k
    have h1 : ((1 : (ZMod 2)[X]).coeff (k + 1)) = 0 := by rw [coeff_one]; simp
    have h2 : (C (f.coeff 0)).coeff (k + 1) = 0 := by rw [coeff_C]; simp
    have h3 : (C (f.coeff 0)).coeff (k + 2) = 0 := by rw [coeff_C]; simp
    have hmul : ∀ (p : (ZMod 2)[X]) (m : ℕ),
        ((X + 1) * p).coeff (m + 1) = p.coeff m + p.coeff (m + 1) := by
      intro p m; rw [add_mul, one_mul, coeff_add, coeff_X_mul]
    rw [coeff_divX, coeff_add, h1, add_zero,
      hmul, coeff_PhiInv, coeff_PhiInv,
      coeff_PhiInv, coeff_divX, coeff_divX,
      coeff_add, coeff_add, h2, h3, add_zero, add_zero,
      hmul, hmul]

lemma PhiInv_eq_T1_of_odd {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    PhiInv f = T1 f := by
  ext k
  have h1 : ((1 : (ZMod 2)[X]).coeff (k + 1)) = 0 := by rw [coeff_one]; simp
  rw [coeff_PhiInv, T1, ite_eq_right (by rw [h]; exact one_ne_zero),
    coeff_divX, coeff_add, h1, add_zero, add_mul, one_mul, coeff_add, coeff_X_mul, add_comm]

lemma That_iter (t : ℕ) (f : (ZMod 2)[X]) :
    That^[t] f = Phi (T1^[t] (PhiInv f)) := by
  induction t with
  | zero => simpa using (Phi_PhiInv f).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, That, PhiInv_Phi, Function.iterate_succ_apply']

/-- Exact stopping-time relation for Inselmann's conjugated map `That`:
for every odd polynomial `f ≠ 1`, `f` terminates under `That` and
`stopTime That f = stopTime T1 f - 1`. -/
theorem stopTime_That_eq_stopTime_T1_sub_one {f : (ZMod 2)[X]}
    (hodd : f.coeff 0 = 1) (hne : f ≠ 1) :
    Terminates That f ∧ stopTime That f = stopTime T1 f - 1 := by
  have htermT1 : Terminates T1 f := (stopTime_T1_eq_S3_add_natDegree hodd).1
  have hpos : 1 ≤ stopTime T1 f := by
    by_contra h0
    have hz : stopTime T1 f = 0 := by omega
    have h1 := stopTime_spec htermT1
    rw [hz, Function.iterate_zero_apply] at h1
    exact hne h1
  set t0 := stopTime T1 f - 1
  have ht0_succ : t0.succ = stopTime T1 f := by omega
  have hreach : That^[t0] f = 1 := by
    rw [That_iter, PhiInv_eq_T1_of_odd hodd, ← Function.iterate_succ_apply, ht0_succ,
      stopTime_spec htermT1, Phi_one]
  have hmin : ∀ s < t0, That^[s] f ≠ 1 := by
    intro s hs heq
    have hphi : Phi (T1^[s + 1] f) = 1 := by
      rw [show s + 1 = s.succ from rfl, Function.iterate_succ_apply,
        ← PhiInv_eq_T1_of_odd hodd, ← That_iter]
      exact heq
    have hT1s : T1^[s + 1] f = 1 := by
      have := congrArg PhiInv hphi
      rwa [PhiInv_Phi, PhiInv_one] at this
    exact stopTime_min htermT1 (by omega : s + 1 < stopTime T1 f) hT1s
  exact ⟨⟨t0, hreach⟩, stopTime_eq_of_spec hreach hmin⟩

end PolyCollatz
