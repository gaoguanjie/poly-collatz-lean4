import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Basic Definitions for the Polynomial Collatz Map over `𝔽₂[X]`

This file defines:
- The standard polynomial Collatz map `T`, shortcut map `T1`, valuation-stripping `stripX`,
  odd-accelerated map `T3`, auxiliary maps `S1`/`S2`, and the dual leading-term annihilation
  map `S3` over `(ZMod 2)[X]`.
- Termination (`Terminates`) and minimum stopping time (`stopTime`).
- The geometric polynomial families `polyQ n m`, `polyP n`, and `polyR n`.
-/

open Polynomial

namespace PolyCollatz

/-- Over `ZMod 2`, any nonzero element equals `1`. -/
lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

/-- Over `ZMod 2`, an element is either `0` or `1`. -/
lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Over `ZMod 2`, `a + a = 0`. -/
@[simp] lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

/-- Over `ZMod 2`, `-a = a`. -/
@[simp] lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

/-- Over `ZMod 2`, `a - b = a + b`. -/
lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

/-- Over `(ZMod 2)[X]`, `f + f = 0`. -/
@[simp] lemma poly_add_self (f : (ZMod 2)[X]) : f + f = 0 := by
  ext n
  simp

/-- Over `(ZMod 2)[X]`, `-f = f`. -/
@[simp] lemma poly_neg_eq (f : (ZMod 2)[X]) : -f = f := by
  ext n
  simp

/-- Over `(ZMod 2)[X]`, `f - g = f + g`. -/
lemma poly_sub_eq_add (f g : (ZMod 2)[X]) : f - g = f + g := by
  rw [sub_eq_add_neg, poly_neg_eq]

/-- Coefficient of a finite sum of polynomials. -/
lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r :=
  map_sum (Polynomial.lcoeff (ZMod 2) r) f s

/-- For a nonzero polynomial over `ZMod 2`, its leading coefficient is `1`. -/
lemma leadingCoeff_eq_one {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.leadingCoeff = 1 :=
  zmod2_eq_one_of_ne_zero (leadingCoeff_ne_zero.mpr hf)

/-- For a nonzero polynomial over `ZMod 2`, its coefficient at `natDegree` is `1`. -/
lemma coeff_natDegree_eq_one {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.coeff f.natDegree = 1 :=
  leadingCoeff_eq_one hf

/-- A polynomial over `ZMod 2` with `coeff 0 = 1` is nonzero. -/
lemma ne_zero_of_coeff_zero_eq_one {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) : f ≠ 0 := by
  intro hf
  rw [hf, coeff_zero] at h
  exact zero_ne_one h

/-- A polynomial over `ZMod 2` is `1` iff it is odd and has `natDegree = 0`. -/
lemma eq_one_iff_natDegree_zero {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) :
    f = 1 ↔ f.natDegree = 0 := by
  constructor
  · intro hf; rw [hf]; exact natDegree_one
  · intro hd
    ext n
    cases n with
    | zero => rw [h, coeff_one]; simp
    | succ k =>
      have hk : f.natDegree < k + 1 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hk, coeff_one]
      simp

/-- Standard Collatz map `T` on `𝔽₂[X]` (Hicks et al. 2008; Alon–Behajaina–Paran 2024). -/
noncomputable def T (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if f.coeff 0 = 0 then f.divX else (X + 1) * f + 1

/-- Shortcut Collatz map `T1` on `𝔽₂[X]` (Inselmann, `arXiv:2401.12781`). -/
noncomputable def T1 (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if f.coeff 0 = 0 then f.divX else ((X + 1) * f + 1).divX

/-- Strip all factors of `X` from a polynomial `f`. -/
noncomputable def stripX (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Polynomial.divX^[f.natTrailingDegree] f

/-- Accelerated odd Collatz map `T3` (Alon–Behajaina–Paran 2024). -/
noncomputable def T3 (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  stripX ((X + 1) * f + 1)

/-- `S1(f) = (X + 1) * f`. -/
noncomputable def S1 (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  (X + 1) * f

/-- `S2(f) = f + X ^ deg(f)` for `f ≠ 0`, and `0` for `f = 0`. -/
noncomputable def S2 (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if f = 0 then 0 else f + X ^ f.natDegree

/-- Dual leading-term annihilation map `S3(f) = S2(S1(f))` (`(X + 1) * f + X ^ (deg f + 1)` for `f ≠ 0`, and `0` for `f = 0`). -/
noncomputable def S3 (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  S2 (S1 f)

/-- Predicate that iterating `F` on `f` eventually reaches `1`. -/
def Terminates (F : (ZMod 2)[X] → (ZMod 2)[X]) (f : (ZMod 2)[X]) : Prop :=
  ∃ t : ℕ, F^[t] f = 1

/-- Minimum stopping time `t_min(f, F)`: least `t` such that `F^[t] f = 1` (or `0` if none). -/
noncomputable def stopTime (F : (ZMod 2)[X] → (ZMod 2)[X]) (f : (ZMod 2)[X]) : ℕ :=
  open Classical in
  if h : Terminates F f then Nat.find h else 0

lemma stopTime_spec {F : (ZMod 2)[X] → (ZMod 2)[X]} {f : (ZMod 2)[X]}
    (h : Terminates F f) : F^[stopTime F f] f = 1 := by
  classical
  simp only [stopTime, h, ↓reduceDIte]
  exact Nat.find_spec h

lemma stopTime_min {F : (ZMod 2)[X] → (ZMod 2)[X]} {f : (ZMod 2)[X]}
    (h : Terminates F f) {s : ℕ} (hs : s < stopTime F f) : F^[s] f ≠ 1 := by
  classical
  simp only [stopTime, h, ↓reduceDIte] at hs
  exact Nat.find_min h hs

lemma stopTime_le_of_eq_one {F : (ZMod 2)[X] → (ZMod 2)[X]} {f : (ZMod 2)[X]} {t : ℕ}
    (ht : F^[t] f = 1) : stopTime F f ≤ t := by
  classical
  have h : Terminates F f := ⟨t, ht⟩
  simp only [stopTime, h, ↓reduceDIte]
  exact Nat.find_min' h ht

lemma stopTime_eq_of_spec {F : (ZMod 2)[X] → (ZMod 2)[X]} {f : (ZMod 2)[X]} {t : ℕ}
    (ht : F^[t] f = 1) (hmin : ∀ s < t, F^[s] f ≠ 1) : stopTime F f = t := by
  have hterm : Terminates F f := ⟨t, ht⟩
  apply le_antisymm (stopTime_le_of_eq_one ht)
  by_contra hlt
  push Not at hlt
  exact hmin (stopTime F f) hlt (stopTime_spec hterm)

@[simp] lemma stopTime_one (F : (ZMod 2)[X] → (ZMod 2)[X]) : stopTime F 1 = 0 :=
  stopTime_eq_of_spec rfl (fun _ hs => absurd hs (Nat.not_lt_zero _))

lemma terminates_one (F : (ZMod 2)[X] → (ZMod 2)[X]) : Terminates F 1 := ⟨0, rfl⟩

/-- If `F^[k] f = g` and `F^[s] f ≠ 1` for all `s < k`, then `stopTime F f = k + stopTime F g`. -/
lemma stopTime_iterate_add {F : (ZMod 2)[X] → (ZMod 2)[X]} {f g : (ZMod 2)[X]} {k : ℕ}
    (hfg : F^[k] f = g) (hmin : ∀ s < k, F^[s] f ≠ 1) (hg : Terminates F g) :
    Terminates F f ∧ stopTime F f = k + stopTime F g := by
  have hreach : F^[k + stopTime F g] f = 1 := by
    rw [add_comm, Function.iterate_add_apply, hfg]
    exact stopTime_spec hg
  refine ⟨⟨k + stopTime F g, hreach⟩, stopTime_eq_of_spec hreach ?_⟩
  intro s hs
  by_cases hsk : s < k
  · exact hmin s hsk
  · push Not at hsk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hsk
    rw [add_comm, Function.iterate_add_apply, hfg]
    exact stopTime_min hg (by omega)

/-! ### Basic properties of `S3` -/

lemma X_add_one_ne_zero : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
  intro h
  have h1 : (X + 1 : (ZMod 2)[X]).coeff 1 = 0 := by rw [h, coeff_zero]
  rw [coeff_add, coeff_X_one, coeff_one] at h1
  simp at h1

lemma S1_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : S1 f ≠ 0 :=
  mul_ne_zero X_add_one_ne_zero hf

lemma natDegree_X_add_one : ((X + 1 : (ZMod 2)[X])).natDegree = 1 := by
  compute_degree!

lemma S1_natDegree {f : (ZMod 2)[X]} (hf : f ≠ 0) : (S1 f).natDegree = f.natDegree + 1 := by
  unfold S1
  rw [natDegree_mul X_add_one_ne_zero hf, natDegree_X_add_one, add_comm]

lemma S3_eq_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    S3 f = (X + 1) * f + X ^ (f.natDegree + 1) := by
  unfold S3 S2
  rw [ite_eq_right (S1_ne_zero hf), S1_natDegree hf]
  rfl

@[simp] lemma S3_zero : S3 0 = 0 := by
  simp [S3, S2, S1]

@[simp] lemma S3_one : S3 1 = 1 := by
  rw [S3_eq_of_ne_zero one_ne_zero]
  simp only [natDegree_one, zero_add, pow_one, mul_one]
  have h : (X + 1 : (ZMod 2)[X]) + X = (X + X) + 1 := by ring
  rw [h, poly_add_self, zero_add]

lemma S3_coeff_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : (S3 f).coeff 0 = f.coeff 0 := by
  rw [S3_eq_of_ne_zero hf, coeff_add, coeff_X_pow]
  have h0 : ¬ (0 = f.natDegree + 1) := by omega
  rw [ite_eq_right h0, add_zero, add_mul, one_mul, coeff_add, coeff_X_mul_zero, zero_add]

lemma S3_coeff_zero_of_odd {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) : (S3 f).coeff 0 = 1 := by
  rw [S3_coeff_zero (ne_zero_of_coeff_zero_eq_one h), h]

lemma S3_iter_coeff_zero_of_odd {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) (t : ℕ) :
    (S3^[t] f).coeff 0 = 1 := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact S3_coeff_zero_of_odd ih

lemma S3_iter_ne_zero_of_odd {f : (ZMod 2)[X]} (h : f.coeff 0 = 1) (t : ℕ) :
    S3^[t] f ≠ 0 :=
  ne_zero_of_coeff_zero_eq_one (S3_iter_coeff_zero_of_odd h t)

/-! ### Geometric polynomial family `polyQ`, `polyP`, `polyR` -/

/-- The geometric polynomial `Q(n, m) = ∑_{s=0}^m X^{s * (2^n + 1)} ∈ 𝔽₂[X]`. -/
noncomputable def polyQ (n m : ℕ) : (ZMod 2)[X] :=
  ∑ s ∈ Finset.range (m + 1), X ^ (s * (2 ^ n + 1))

/-- Inselmann's polynomial `P_n = Q(n, 2^n - 1)` of degree `4^n - 1`
(`arXiv:2401.12781v2`, Remark 3.8). -/
noncomputable def polyP (n : ℕ) : (ZMod 2)[X] :=
  polyQ n (2 ^ n - 1)

/-- Half-scale anchor polynomial `R_n = Q(n + 1, 2^n - 1)` of degree `(2^n - 1) * (2^(n+1) + 1)`. -/
noncomputable def polyR (n : ℕ) : (ZMod 2)[X] :=
  polyQ (n + 1) (2 ^ n - 1)

lemma polyQ_coeff (n m r : ℕ) :
    (polyQ n m).coeff r =
      if r % (2 ^ n + 1) = 0 ∧ r / (2 ^ n + 1) ≤ m then 1 else 0 := by
  unfold polyQ
  rw [coeff_finset_sum_poly]
  set q := 2 ^ n + 1
  have hq : 0 < q := by positivity
  simp only [coeff_X_pow]
  by_cases h : r % q = 0 ∧ r / q ≤ m
  · rw [ite_eq_left h]
    have hmem : r / q ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (r / q)]
    · have heq : r = r / q * q := by
        have := Nat.div_add_mod r q
        rw [h.1, add_zero, mul_comm] at this
        exact this.symm
      rw [ite_eq_left heq]
    · intro b _ hne
      rw [ite_eq_right]
      intro hbq
      apply hne
      rw [hbq, Nat.mul_div_cancel b hq]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    rw [ite_eq_right]
    intro hbq
    apply h
    rw [Finset.mem_range] at hb
    refine ⟨?_, ?_⟩
    · rw [hbq, Nat.mul_mod_left]
    · rw [hbq, Nat.mul_div_cancel b hq]; omega

lemma polyQ_coeff_zero (n m : ℕ) : (polyQ n m).coeff 0 = 1 := by
  rw [polyQ_coeff]
  simp

lemma polyQ_ne_zero (n m : ℕ) : polyQ n m ≠ 0 :=
  ne_zero_of_coeff_zero_eq_one (polyQ_coeff_zero n m)

lemma polyQ_natDegree (n m : ℕ) : (polyQ n m).natDegree = m * (2 ^ n + 1) := by
  set q := 2 ^ n + 1
  have hq : 0 < q := by positivity
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro r hr
    rw [polyQ_coeff, ite_eq_right]
    rintro ⟨hmod, hdiv⟩
    change r % q = 0 at hmod
    change r / q ≤ m at hdiv
    have hdivmod := Nat.div_add_mod r q
    rw [hmod, add_zero] at hdivmod
    have hle : q * (r / q) ≤ q * m := Nat.mul_le_mul_left q hdiv
    rw [hdivmod, mul_comm] at hle
    omega
  · apply le_natDegree_of_ne_zero
    rw [polyQ_coeff, ite_eq_left]
    · exact one_ne_zero
    · exact ⟨Nat.mul_mod_left m q, by rw [Nat.mul_div_cancel m hq]⟩

lemma polyP_natDegree (n : ℕ) : (polyP n).natDegree = 4 ^ n - 1 := by
  unfold polyP
  rw [polyQ_natDegree]
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h4 : 2 ^ n * 2 ^ n = 4 ^ n := by
    rw [← mul_pow]; norm_num
  rw [Nat.sub_mul, one_mul, mul_add, mul_one, h4]
  have hge : 2 ^ n + 1 ≤ 4 ^ n + 2 ^ n := by
    have : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    omega
  omega

lemma polyR_natDegree (n : ℕ) : (polyR n).natDegree = (2 ^ n - 1) * (2 ^ (n + 1) + 1) := by
  unfold polyR
  exact polyQ_natDegree (n + 1) (2 ^ n - 1)

lemma polyQ_zero (n : ℕ) : polyQ n 0 = 1 := by
  simp [polyQ]

/-- Fundamental geometric identity `(1 + X^(2^n + 1)) * Q(n, m) = 1 + X^((m + 1) * (2^n + 1))`. -/
lemma polyQ_mul_one_add_X_pow (n m : ℕ) :
    (1 + X ^ (2 ^ n + 1)) * polyQ n m = 1 + X ^ ((m + 1) * (2 ^ n + 1)) := by
  set q := 2 ^ n + 1
  unfold polyQ
  rw [add_mul, one_mul, Finset.mul_sum]
  have hshift :
      ∑ x ∈ Finset.range (m + 1), (X : (ZMod 2)[X]) ^ q * X ^ (x * q) =
      ∑ x ∈ Finset.range (m + 1), (X : (ZMod 2)[X]) ^ ((x + 1) * q) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← pow_add, add_mul, one_mul, add_comm]
  rw [hshift]
  have h1 :
      ∑ s ∈ Finset.range (m + 1), (X : (ZMod 2)[X]) ^ (s * q) =
      1 + ∑ s ∈ Finset.range m, (X : (ZMod 2)[X]) ^ ((s + 1) * q) := by
    rw [Finset.sum_range_succ', zero_mul, pow_zero, add_comm]
  have h2 :
      ∑ s ∈ Finset.range (m + 1), (X : (ZMod 2)[X]) ^ ((s + 1) * q) =
      (∑ s ∈ Finset.range m, (X : (ZMod 2)[X]) ^ ((s + 1) * q)) + X ^ ((m + 1) * q) :=
    Finset.sum_range_succ _ m
  rw [h1, h2]
  set S : (ZMod 2)[X] := ∑ s ∈ Finset.range m, (X : (ZMod 2)[X]) ^ ((s + 1) * q)
  have : 1 + S + (S + X ^ ((m + 1) * q)) = 1 + (S + S) + X ^ ((m + 1) * q) := by ring
  rw [this, poly_add_self, add_zero]

end PolyCollatz
