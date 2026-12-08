import PolyCollatz.Basic
import PolyCollatz.Truncation

/-!
# Characteristic-2 Lucas Theorem, Geometric Series, and N-Block Decomposition

This module proves:
1. Bitwise submask helpers (`u &&& a = u`) and `submask_sub_iff`.
2. Lucas's theorem over `𝔽₂[X]`: `((X + 1)^a).coeff u = if u &&& a = u then 1 else 0`.
3. Geometric series identities `geom_sum_mul` and `one_add_X_pow_sub_mul_geom`.
4. Exact N-block decomposition `one_add_X_pow_mul_polyQ_blocks` using `HBlock` and `EBlock`,
   and the fundamental identity `X^(a - B) * HBlock a m B = (X + 1)^a + EBlock a (a - B)`.
-/

open Polynomial

namespace PolyCollatz

/-! ### Bitwise submask helpers -/

lemma submask_iff_testBit {u a : ℕ} :
    u &&& a = u ↔ ∀ i, u.testBit i = true → a.testBit i = true := by
  constructor
  · intro h i hi
    have hbit : (u &&& a).testBit i = u.testBit i := by rw [h]
    rw [Nat.testBit_and, hi, Bool.true_and] at hbit
    exact hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hu : u.testBit i with
    | false => simp
    | true => simp [h i hu]

lemma submask_le {u a : ℕ} (h : u &&& a = u) : u ≤ a := by
  rw [← h]
  exact Nat.and_le_right

lemma and_eq_zero_iff_testBit {x y : ℕ} :
    x &&& y = 0 ↔ ∀ i, ¬ (x.testBit i = true ∧ y.testBit i = true) := by
  constructor
  · intro h i ⟨hx, hy⟩
    have hbit : (x &&& y).testBit i = (0 : ℕ).testBit i := by rw [h]
    rw [Nat.testBit_and, hx, hy, Nat.zero_testBit] at hbit
    exact Bool.noConfusion hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hx : x.testBit i <;> cases hy : y.testBit i
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨hx, hy⟩ (h i)

lemma add_eq_or_of_and_eq_zero : ∀ {x y : ℕ}, x &&& y = 0 → x + y = x ||| y := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y h
    by_cases hx : x = 0
    · simp [hx]
    · have hx_lt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)
      have hdiv_and : (x / 2) &&& (y / 2) = 0 := by
        rw [and_eq_zero_iff_testBit] at h ⊢
        intro i ⟨h1, h2⟩
        rw [← Nat.testBit_succ] at h1 h2
        exact h (i + 1) ⟨h1, h2⟩
      have hih : x / 2 + y / 2 = (x / 2) ||| (y / 2) := ih (x / 2) hx_lt hdiv_and
      have h0 : ¬ (x % 2 = 1 ∧ y % 2 = 1) := by
        rintro ⟨hx1, hy1⟩
        rw [and_eq_zero_iff_testBit] at h
        have hx0 : x.testBit 0 = true := by simp [Nat.testBit_zero, hx1]
        have hy0 : y.testBit 0 = true := by simp [Nat.testBit_zero, hy1]
        exact h 0 ⟨hx0, hy0⟩
      have hsum_eq : x + y = 2 * ((x / 2) ||| (y / 2)) + (x % 2 + y % 2) := by omega
      rw [hsum_eq]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or]
      cases i with
      | zero =>
        simp only [Nat.testBit_zero]
        have : (2 * ((x / 2) ||| (y / 2)) + (x % 2 + y % 2)) % 2 = (x % 2 + y % 2) % 2 := by omega
        rw [this]
        rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1 <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1 <;>
          simp_all
      | succ i =>
        have hlt2 : x % 2 + y % 2 < 2 := by omega
        have hdiv2 : (2 * ((x / 2) ||| (y / 2)) + (x % 2 + y % 2)) / 2 = (x / 2) ||| (y / 2) := by
          omega
        rw [Nat.testBit_succ, hdiv2, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]

lemma submask_xor_add {u a : ℕ} (h : u &&& a = u) : u + (a ^^^ u) = a := by
  have hand : u &&& (a ^^^ u) = 0 := by
    rw [and_eq_zero_iff_testBit]
    intro i ⟨hu, hx⟩
    rw [Nat.testBit_xor, hu, Bool.xor_true] at hx
    have ha := submask_iff_testBit.mp h i hu
    rw [ha] at hx
    exact Bool.noConfusion hx
  rw [add_eq_or_of_and_eq_zero hand]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor]
  cases hu : u.testBit i with
  | false => simp
  | true =>
    have ha := submask_iff_testBit.mp h i hu
    simp [ha]

lemma submask_sub_of_submask {u a : ℕ} (h : u &&& a = u) : (a - u) &&& a = a - u := by
  have hsum := submask_xor_add h
  have hsub : a - u = a ^^^ u := by omega
  rw [hsub, submask_iff_testBit]
  intro i hi
  rw [Nat.testBit_xor] at hi
  cases ha : a.testBit i with
  | true => rfl
  | false =>
    have hu : u.testBit i = false := by
      cases hu' : u.testBit i with
      | false => rfl
      | true =>
        have := submask_iff_testBit.mp h i hu'
        rw [ha] at this
        exact Bool.noConfusion this
    rw [ha, hu] at hi
    exact Bool.noConfusion hi

lemma submask_sub_iff {u a : ℕ} (hle : u ≤ a) :
    (a - u) &&& a = a - u ↔ u &&& a = u := by
  constructor
  · intro h
    have h' := submask_sub_of_submask h
    rwa [Nat.sub_sub_self hle] at h'
  · exact submask_sub_of_submask

lemma submask_two_pow_sub_one {x s : ℕ} :
    x &&& (2 ^ s - 1) = x ↔ x < 2 ^ s := by
  rw [submask_iff_testBit]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have hge1 : 0 < x := lt_of_lt_of_le (by positivity) hge
    have hlog : s ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hge
    have htop : x.testBit (Nat.log 2 x) = true := by
      have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (Nat.ne_of_gt hge1)
      have h2 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
      rw [pow_succ] at h2
      have hdiv1 : x / 2 ^ Nat.log 2 x = 1 := by
        apply Nat.div_eq_of_lt_le <;> nlinarith
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1]
      rfl
    have hmask := h (Nat.log 2 x) htop
    rw [Nat.testBit_two_pow_sub_one] at hmask
    simp only [decide_eq_true_eq] at hmask
    omega
  · intro hlt i hi
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    by_contra his
    push Not at his
    have hpow : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) his
    have hge : 2 ^ i ≤ x := Nat.ge_two_pow_of_testBit hi
    omega

lemma submask_block_iff {u A B r : ℕ} (hB : B < 2 ^ r) :
    u &&& (A * 2 ^ r + B) = u ↔
      (u / 2 ^ r) &&& A = u / 2 ^ r ∧ (u % 2 ^ r) &&& B = u % 2 ^ r := by
  have hAB : (A * 2 ^ r) &&& B = 0 := by
    rw [and_eq_zero_iff_testBit]
    intro i ⟨h1, h2⟩
    have hlt : i < r := by
      by_contra hge
      push Not at hge
      have := Nat.ge_two_pow_of_testBit h2
      have := Nat.pow_le_pow_right (n := 2) (by decide) hge
      omega
    have hzero : (A * 2 ^ r).testBit i = false := by
      rw [mul_comm, Nat.testBit_two_pow_mul]
      simp [show ¬ r ≤ i by omega]
    rw [hzero] at h1
    exact Bool.noConfusion h1
  have htest_sum : ∀ i, (A * 2 ^ r + B).testBit i =
      if i < r then B.testBit i else A.testBit (i - r) := by
    intro i
    rw [add_eq_or_of_and_eq_zero hAB, Nat.testBit_or, mul_comm A (2 ^ r),
      Nat.testBit_two_pow_mul]
    by_cases hi : i < r
    · rw [ite_eq_left hi]
      have hnr : ¬ r ≤ i := by omega
      simp [hnr]
    · rw [ite_eq_right hi]
      have hr : r ≤ i := by omega
      have hB0 : B.testBit i = false := by
        cases hb : B.testBit i with
        | false => rfl
        | true =>
          have := Nat.ge_two_pow_of_testBit hb
          have := Nat.pow_le_pow_right (n := 2) (by decide) hr
          omega
      simp [hr, hB0]
  have htest_u : ∀ i, u.testBit i =
      if i < r then (u % 2 ^ r).testBit i else (u / 2 ^ r).testBit (i - r) := by
    intro i
    by_cases hi : i < r
    · rw [ite_eq_left hi, Nat.testBit_mod_two_pow]; simp [hi]
    · rw [ite_eq_right hi, Nat.testBit_div_two_pow]
      congr 1; omega
  rw [submask_iff_testBit, submask_iff_testBit, submask_iff_testBit]
  constructor
  · intro h
    constructor
    · intro j hj
      have h1 := h (j + r) (by
        rw [htest_u, ite_eq_right (by omega), Nat.add_sub_cancel]
        exact hj)
      rw [htest_sum, ite_eq_right (by omega), Nat.add_sub_cancel] at h1
      exact h1
    · intro j hj
      have hjr : j < r := by
        by_contra hge
        push Not at hge
        have h1 := Nat.ge_two_pow_of_testBit hj
        have h2 := Nat.pow_le_pow_right (n := 2) (by decide) hge
        have h3 := Nat.mod_lt u (by positivity : 0 < 2 ^ r)
        omega
      have h1 := h j (by rw [htest_u, ite_eq_left hjr]; exact hj)
      rw [htest_sum, ite_eq_left hjr] at h1
      exact h1
  · rintro ⟨hA, hB'⟩ i hi
    rw [htest_u] at hi
    rw [htest_sum]
    split_ifs at hi ⊢ with hir
    · exact hB' i hi
    · exact hA (i - r) hi

lemma submask_two_pow_sub_two_pow {x r k : ℕ} (hrk : r ≤ k) :
    x &&& (2 ^ k - 2 ^ r) = x ↔ x < 2 ^ k ∧ x % 2 ^ r = 0 := by
  have hdecomp : 2 ^ k - 2 ^ r = (2 ^ (k - r) - 1) * 2 ^ r + 0 := by
    rw [add_zero, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hrk]
  rw [hdecomp, submask_block_iff (by positivity), submask_two_pow_sub_one, Nat.and_zero]
  constructor
  · rintro ⟨hdiv, hmod⟩
    refine ⟨?_, hmod.symm⟩
    have hdm := Nat.div_add_mod x (2 ^ r)
    rw [← hmod, add_zero] at hdm
    have hmul : 2 ^ r * (x / 2 ^ r) < 2 ^ r * 2 ^ (k - r) :=
      Nat.mul_lt_mul_of_pos_left hdiv (by positivity)
    rw [hdm, ← pow_add, Nat.add_sub_of_le hrk] at hmul
    exact hmul
  · rintro ⟨hlt, hmod⟩
    refine ⟨?_, hmod.symm⟩
    have hmul : 2 ^ r * (x / 2 ^ r) < 2 ^ r * 2 ^ (k - r) := by
      have hdm := Nat.div_add_mod x (2 ^ r)
      rw [hmod, add_zero] at hdm
      rw [hdm, ← pow_add, Nat.add_sub_of_le hrk]
      exact hlt
    exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Lucas's Theorem over `𝔽₂[X]` -/

lemma coeff_pow_two_mul_one_add_X (q u : ℕ) :
    ((X + 1 : (ZMod 2)[X]) ^ (2 * q)).coeff u =
      if u % 2 = 0 then ((X + 1 : (ZMod 2)[X]) ^ q).coeff (u / 2) else 0 := by
  have hsq : (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + 1 := by
    simpa using one_add_X_pow_two_pow 1
  have hpow : (X + 1 : (ZMod 2)[X]) ^ (2 * q) = ((X + 1 : (ZMod 2)[X]) ^ q).expand (ZMod 2) 2 := by
    rw [pow_mul, hsq]
    have hexp : expand (ZMod 2) 2 (X + 1 : (ZMod 2)[X]) = X ^ 2 + 1 := by
      simp [expand_X, map_add, map_one]
    rw [← hexp, map_pow]
  rw [hpow, coeff_expand (by decide : 0 < 2)]
  by_cases h : u % 2 = 0
  · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero h), ite_eq_left h]
  · rw [ite_eq_right (fun hd => h (Nat.mod_eq_zero_of_dvd hd)), ite_eq_right h]

/-- **Lucas's Theorem mod 2**: `((X + 1)^a).coeff u = 1` iff `u` is a bitwise submask of `a`. -/
theorem coeff_one_add_X_pow (a u : ℕ) :
    ((X + 1 : (ZMod 2)[X]) ^ a).coeff u = if u &&& a = u then 1 else 0 := by
  induction a using Nat.strong_induction_on generalizing u with
  | ind a ih =>
    by_cases ha : a = 0
    · rw [ha, pow_zero, coeff_one, Nat.and_zero]
      by_cases hu : u = 0 <;> simp [hu, eq_comm]
    · set q := a / 2
      have hq_lt : q < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have ha_eq : a = q * 2 + a % 2 := by omega
      have hsub : u &&& a = u ↔ (u / 2) &&& q = u / 2 ∧ (u % 2) &&& (a % 2) = u % 2 := by
        have := submask_block_iff (u := u) (A := q) (B := a % 2) (r := 1) (by omega)
        simpa [← ha_eq] using this
      rcases Nat.mod_two_eq_zero_or_one a with hmod | hmod
      · have h2q : a = 2 * q := by omega
        rw [h2q, coeff_pow_two_mul_one_add_X, ih q hq_lt, ← h2q]
        simp only [hsub, hmod, Nat.and_zero]
        by_cases hu : u % 2 = 0
        · simp [hu]
        · simp [hu, Ne.symm hu]
      · have h2q1 : a = 2 * q + 1 := by omega
        rw [h2q1, pow_succ', add_mul, one_mul, coeff_add]
        have hX : (X * (X + 1 : (ZMod 2)[X]) ^ (2 * q)).coeff u =
            if u = 0 then 0 else ((X + 1 : (ZMod 2)[X]) ^ (2 * q)).coeff (u - 1) := by
          cases u with
          | zero => simp
          | succ u' => simp
        rw [hX, ← h2q1]
        simp only [hsub, hmod]
        rcases Nat.mod_two_eq_zero_or_one u with hu | hu
        · have hu1 : (u % 2) &&& 1 = u % 2 := by rw [hu]; rfl
          have hfirst : (if u = 0 then (0 : ZMod 2) else ((X + 1 : (ZMod 2)[X]) ^ (2 * q)).coeff (u - 1)) = 0 := by
            by_cases hu0 : u = 0
            · simp [hu0]
            · rw [ite_eq_right hu0, coeff_pow_two_mul_one_add_X, ite_eq_right (by omega)]
          rw [hfirst, zero_add, coeff_pow_two_mul_one_add_X, ite_eq_left hu, ih q hq_lt]
          simp [hu1]
        · have hu0 : u ≠ 0 := by omega
          have hu1 : (u % 2) &&& 1 = u % 2 := by rw [hu]; rfl
          have hdiv_eq : (u - 1) / 2 = u / 2 := by omega
          rw [ite_eq_right hu0, coeff_pow_two_mul_one_add_X, coeff_pow_two_mul_one_add_X,
            ite_eq_left (by omega), ite_eq_right (by omega), add_zero, hdiv_eq, ih q hq_lt]
          simp [hu1]

lemma one_add_X_pow_eq_sum_submask (a : ℕ) :
    (X + 1 : (ZMod 2)[X]) ^ a =
      ∑ u ∈ Finset.range (a + 1), if u &&& a = u then (X : (ZMod 2)[X]) ^ u else 0 := by
  ext r
  rw [coeff_one_add_X_pow, coeff_finset_sum_poly]
  by_cases hr : r &&& a = r
  · have hle : r ≤ a := submask_le hr
    rw [ite_eq_left hr]
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro b _ hne
      split_ifs <;> simp [coeff_X_pow, hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hr]
    symm
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b &&& a = b
    · rw [ite_eq_left hb, coeff_X_pow, ite_eq_right]
      intro hrb; rw [hrb] at hr; exact hr hb
    · rw [ite_eq_right hb, coeff_zero]

/-! ### Geometric series identities over `𝔽₂[X]` -/

/-- `(1 + X^s) * ∑_{i < L} X^{i * s} = 1 + X^{L * s}` in `𝔽₂[X]`. -/
lemma geom_sum_mul (s L : ℕ) :
    (1 + (X : (ZMod 2)[X]) ^ s) * (∑ i ∈ Finset.range L, (X : (ZMod 2)[X]) ^ (i * s)) =
      1 + X ^ (L * s) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hmul : (1 + (X : (ZMod 2)[X]) ^ s) * X ^ (L * s) =
        X ^ (L * s) + X ^ ((L + 1) * s) := by
      rw [add_mul, one_mul, ← pow_add, add_mul, one_mul, add_comm s (L * s)]
    rw [hmul]
    have hrearr : 1 + (X : (ZMod 2)[X]) ^ (L * s) + (X ^ (L * s) + X ^ ((L + 1) * s)) =
        1 + (X ^ (L * s) + X ^ (L * s)) + X ^ ((L + 1) * s) := by ring
    rw [hrearr, poly_add_self, add_zero]

/-- Key TailWindow cancellation identity: if `R = 2^r ≤ N = 2^n`, then
`(X + 1)^(N - R) * (1 + X^(c * R)) = (1 + X^N) * ∑_{i < c} X^(i * R)`. -/
lemma one_add_X_pow_sub_mul_geom {r n c : ℕ} (hrn : r ≤ n) :
    (X + 1 : (ZMod 2)[X]) ^ (2 ^ n - 2 ^ r) * (1 + X ^ (c * 2 ^ r)) =
      (1 + X ^ (2 ^ n)) * (∑ i ∈ Finset.range c, (X : (ZMod 2)[X]) ^ (i * 2 ^ r)) := by
  have hle : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hrn
  rw [← geom_sum_mul (2 ^ r) c, ← mul_assoc]
  have h1 : (1 + (X : (ZMod 2)[X]) ^ (2 ^ r)) = (X + 1) ^ (2 ^ r) := by
    rw [one_add_X_pow_two_pow, add_comm]
  rw [h1, ← pow_add, Nat.sub_add_cancel hle, one_add_X_pow_two_pow, add_comm]

/-! ### Exact N-block decomposition `HBlock` and `EBlock` -/

/-- Block polynomial `H_{a, m, B}(X) = ∑_{u ⪯ a, 0 ≤ B - u ≤ m} X^{B - u}`. -/
noncomputable def HBlock (a m B : ℕ) : (ZMod 2)[X] :=
  ∑ u ∈ Finset.range (a + 1),
    if u &&& a = u ∧ u ≤ B ∧ B - u ≤ m then (X : (ZMod 2)[X]) ^ (B - u) else 0

/-- Low error polynomial `E_{a, L}(X) = ∑_{v ⪯ a, v < L} X^v`. -/
noncomputable def EBlock (a L : ℕ) : (ZMod 2)[X] :=
  ∑ v ∈ Finset.range L, if v &&& a = v then (X : (ZMod 2)[X]) ^ v else 0

lemma coeff_HBlock (a m B r : ℕ) :
    (HBlock a m B).coeff r =
      if r ≤ m ∧ r ≤ B ∧ (B - r) &&& a = B - r then 1 else 0 := by
  unfold HBlock
  rw [coeff_finset_sum_poly]
  by_cases h : r ≤ m ∧ r ≤ B ∧ (B - r) &&& a = B - r
  · rcases h with ⟨hrm, hrB, hsub⟩
    rw [ite_eq_left ⟨hrm, hrB, hsub⟩]
    have hmem : B - r ∈ Finset.range (a + 1) := by
      rw [Finset.mem_range]
      have := submask_le hsub
      omega
    rw [Finset.sum_eq_single (B - r)]
    · have hcond : (B - r) &&& a = B - r ∧ B - r ≤ B ∧ B - (B - r) ≤ m :=
        ⟨hsub, Nat.sub_le B r, by rw [Nat.sub_sub_self hrB]; exact hrm⟩
      rw [ite_eq_left hcond, Nat.sub_sub_self hrB, coeff_X_pow, ite_eq_left rfl]
    · intro u _ hne
      split_ifs with hc
      · rw [coeff_X_pow, ite_eq_right]
        intro hru
        apply hne
        omega
      · simp
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro u _
    split_ifs with hc
    · rw [coeff_X_pow, ite_eq_right]
      intro hru
      apply h
      refine ⟨by omega, by omega, ?_⟩
      have : B - r = u := by omega
      rw [this]; exact hc.1
    · simp

lemma coeff_EBlock (a L v : ℕ) :
    (EBlock a L).coeff v = if v < L ∧ v &&& a = v then 1 else 0 := by
  unfold EBlock
  rw [coeff_finset_sum_poly]
  by_cases h : v < L ∧ v &&& a = v
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single v]
    · simp [h.2]
    · intro b _ hne
      split_ifs <;> simp [coeff_X_pow, hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr h.1) hnot
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    split_ifs with hsub
    · rw [coeff_X_pow, ite_eq_right]
      intro hvb
      apply h
      rw [hvb]; exact ⟨hb, hsub⟩
    · simp

lemma HBlock_natDegree_le (a m B : ℕ) : (HBlock a m B).natDegree ≤ min B m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro r hr
  rw [coeff_HBlock, ite_eq_right]
  omega

lemma HBlock_natDegree_of_le (a : ℕ) {m B : ℕ} (hBm : B ≤ m) :
    (HBlock a m B).natDegree = B := by
  apply le_antisymm
  · exact le_trans (HBlock_natDegree_le a m B) (min_le_left B m)
  · apply le_natDegree_of_ne_zero
    rw [coeff_HBlock, ite_eq_left ⟨hBm, le_rfl, by simp⟩]
    exact one_ne_zero

lemma HBlock_coeff_self (a : ℕ) {m B : ℕ} (hBm : B ≤ m) :
    (HBlock a m B).coeff B = 1 := by
  rw [coeff_HBlock, ite_eq_left ⟨hBm, le_rfl, by simp⟩]

/-- Fundamental `HBlock`–`EBlock` identity: for `B ≤ m` and `B ≤ a`,
`X^(a - B) * HBlock a m B = (X + 1)^a + EBlock a (a - B)`. -/
theorem X_pow_mul_HBlock {a m B : ℕ} (hBm : B ≤ m) (hBa : B ≤ a) :
    X ^ (a - B) * HBlock a m B = (X + 1) ^ a + EBlock a (a - B) := by
  ext v
  rw [coeff_X_pow_mul', coeff_add, coeff_one_add_X_pow, coeff_EBlock]
  by_cases hv : a - B ≤ v
  · rw [ite_eq_left hv, coeff_HBlock]
    have hnotlt : ¬ (v < a - B ∧ v &&& a = v) := by omega
    rw [ite_eq_right hnotlt, add_zero]
    by_cases hva : v ≤ a
    · have hsub1 : v - (a - B) ≤ B := by omega
      have hsub2 : v - (a - B) ≤ m := le_trans hsub1 hBm
      have hdiff : B - (v - (a - B)) = a - v := by omega
      rw [hdiff]
      by_cases hmask : v &&& a = v
      · rw [ite_eq_left ⟨hsub2, hsub1, (submask_sub_iff hva).mpr hmask⟩, ite_eq_left hmask]
      · rw [ite_eq_right (fun h => hmask ((submask_sub_iff hva).mp h.2.2)), ite_eq_right hmask]
    · have hgt : B < v - (a - B) := by omega
      have hnot1 : ¬ (v - (a - B) ≤ m ∧ v - (a - B) ≤ B ∧ (B - (v - (a - B))) &&& a = B - (v - (a - B))) := by
        omega
      have hnot2 : ¬ v &&& a = v := fun h => hva (submask_le h)
      rw [ite_eq_right hnot1, ite_eq_right hnot2]
  · rw [ite_eq_right hv]
    have hlt : v < a - B := by omega
    by_cases hmask : v &&& a = v
    · rw [ite_eq_left hmask, ite_eq_left ⟨hlt, hmask⟩, zmod2_add_self]
    · rw [ite_eq_right hmask, ite_eq_right (fun h => hmask h.2), add_zero]

/-- Exact N-block decomposition of `(X + 1)^(a * 2^n) * Q(n, m)`. -/
theorem one_add_X_pow_mul_polyQ_blocks (n a m : ℕ) :
    (X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n) * polyQ n m =
      ∑ B ∈ Finset.range (a + m + 1), X ^ (B * 2 ^ n) * HBlock a m B := by
  have hpow : (X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n) =
      ∑ u ∈ Finset.range (a + 1), if u &&& a = u then (X : (ZMod 2)[X]) ^ (u * 2 ^ n) else 0 := by
    rw [mul_comm, pow_mul, one_add_X_pow_two_pow]
    have hexp : (X ^ (2 ^ n) + 1 : (ZMod 2)[X]) ^ a =
        ((X + 1 : (ZMod 2)[X]) ^ a).expand (ZMod 2) (2 ^ n) := by
      have h1 : expand (ZMod 2) (2 ^ n) (X + 1 : (ZMod 2)[X]) = X ^ (2 ^ n) + 1 := by
        simp [expand_X, map_add, map_one]
      rw [← h1, map_pow]
    rw [hexp, one_add_X_pow_eq_sum_submask, map_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs
    · simp [map_pow, expand_X, ← pow_mul, mul_comm]
    · simp
  rw [hpow]
  unfold polyQ HBlock
  simp only [Finset.mul_sum, Finset.sum_mul]
  -- Both sides are sums over pairs `(u, s)` with `u ≤ a`, `u &&& a = u`, `s ≤ m` of `X^((u+s)*2^n + s)`.
  trans ∑ u ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (m + 1),
      if u &&& a = u then (X : (ZMod 2)[X]) ^ ((u + s) * 2 ^ n + s) else 0
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hu
    · rw [← pow_add]; congr 1; ring
    · simp
  · symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_range] at hu
    by_cases hmask : u &&& a = u
    · simp only [hmask, true_and]
      have hsplit :
          ∑ B ∈ Finset.range (a + m + 1),
            (if u ≤ B ∧ B - u ≤ m then (X : (ZMod 2)[X]) ^ (B * 2 ^ n) * X ^ (B - u) else 0) =
          ∑ s ∈ Finset.range (m + 1), (X : (ZMod 2)[X]) ^ ((u + s) * 2 ^ n + s) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun B _ => B - u) ?_ ?_ ?_ ?_
        · intro B hB
          rw [Finset.mem_filter, Finset.mem_range] at hB
          rw [Finset.mem_range]; omega
        · intro B₁ hB₁ B₂ hB₂ heq
          rw [Finset.mem_filter] at hB₁ hB₂
          omega
        · intro s hs
          rw [Finset.mem_range] at hs
          refine ⟨u + s, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        · intro B hB
          rw [Finset.mem_filter] at hB
          rw [← pow_add, Nat.add_sub_of_le hB.2.1]
      trans ∑ B ∈ Finset.range (a + m + 1),
          (if u ≤ B ∧ B - u ≤ m then (X : (ZMod 2)[X]) ^ (B * 2 ^ n) * X ^ (B - u) else 0)
      · apply Finset.sum_congr rfl
        intro B _
        split_ifs <;> simp
      · exact hsplit
    · simp only [hmask, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- Two-block coefficient formula: when `m < 2^n` and `b ≤ 2^n`, for any block `B` and offset `r < 2^n`,
only block `B` and (if `B ≥ 1`) block `B - 1` can contribute to degree `B * 2^n + r`. -/
theorem coeff_one_add_X_pow_mul_polyQ_block {n a b m B r : ℕ}
    (hm : m < 2 ^ n) (hb : b ≤ 2 ^ n) (hr : r < 2 ^ n) :
    ((X + 1 : (ZMod 2)[X]) ^ (a * 2 ^ n + b) * polyQ n m).coeff (B * 2 ^ n + r) =
      (if B ≤ a + m then ((X + 1) ^ b * HBlock a m B).coeff r else 0) +
      (if 1 ≤ B ∧ B - 1 ≤ a + m then ((X + 1) ^ b * HBlock a m (B - 1)).coeff (2 ^ n + r) else 0) := by
  set N := 2 ^ n
  have hpow : (X + 1 : (ZMod 2)[X]) ^ (a * N + b) * polyQ n m =
      ∑ k ∈ Finset.range (a + m + 1), X ^ (k * N) * ((X + 1) ^ b * HBlock a m k) := by
    rw [pow_add, mul_comm ((X + 1) ^ (a * N)), mul_assoc, one_add_X_pow_mul_polyQ_blocks,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hpow, coeff_finset_sum_poly]
  have hterm : ∀ k : ℕ,
      (X ^ (k * N) * ((X + 1) ^ b * HBlock a m k)).coeff (B * N + r) =
      if k = B then ((X + 1) ^ b * HBlock a m B).coeff r
      else if B = k + 1 then ((X + 1) ^ b * HBlock a m (B - 1)).coeff (N + r)
      else 0 := by
    intro k
    rw [coeff_X_pow_mul']
    by_cases hkB : k = B
    · rw [hkB, ite_eq_left (by omega), ite_eq_left rfl, Nat.add_sub_cancel_left]
    · rw [ite_eq_right hkB]
      by_cases hkB1 : B = k + 1
      · rw [ite_eq_left hkB1, ite_eq_left (by rw [hkB1]; nlinarith)]
        have hsub : B * N + r - k * N = N + r := by
          rw [hkB1]; ring_nf; omega
        have hkm : B - 1 = k := by omega
        rw [hsub, hkm]
      · rw [ite_eq_right hkB1]
        split_ifs with hle
        · have hk_lt : k + 2 ≤ B := by
            have : k ≤ B := by
              by_contra hgt
              push Not at hgt
              have : (B + 1) * N ≤ k * N := Nat.mul_le_mul_right N hgt
              nlinarith
            omega
          have hdeg_le : ((X + 1 : (ZMod 2)[X]) ^ b * HBlock a m k).natDegree ≤ b + m := by
            have h1 := natDegree_mul_le (p := (X + 1 : (ZMod 2)[X]) ^ b) (q := HBlock a m k)
            have h2 : ((X + 1 : (ZMod 2)[X]) ^ b).natDegree ≤ b := by
              rw [natDegree_pow, natDegree_X_add_one, mul_one]
            have h3 : (HBlock a m k).natDegree ≤ m :=
              le_trans (HBlock_natDegree_le a m k) (min_le_right k m)
            omega
          apply coeff_eq_zero_of_natDegree_lt
          have h2N : 2 * N ≤ B * N - k * N := by
            have hmul : (k + 2) * N ≤ B * N := Nat.mul_le_mul_right N hk_lt
            rw [add_mul] at hmul
            omega
          omega
        · rfl
  simp_rw [hterm]
  have hsum_split :
      (∑ k ∈ Finset.range (a + m + 1),
        if k = B then ((X + 1) ^ b * HBlock a m B).coeff r
        else if B = k + 1 then ((X + 1) ^ b * HBlock a m (B - 1)).coeff (N + r) else 0) =
      (∑ k ∈ Finset.range (a + m + 1),
        if k = B then ((X + 1) ^ b * HBlock a m B).coeff r else 0) +
      (∑ k ∈ Finset.range (a + m + 1),
        if B = k + 1 then ((X + 1) ^ b * HBlock a m (B - 1)).coeff (N + r) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h1 : k = B
    · simp [h1]
    · simp [h1]
  rw [hsum_split]
  congr 1
  · by_cases hB : B ≤ a + m
    · rw [ite_eq_left hB, Finset.sum_eq_single B]
      · simp
      · intro k _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hB]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega)]
  · by_cases hB : 1 ≤ B ∧ B - 1 ≤ a + m
    · rw [ite_eq_left hB, Finset.sum_eq_single (B - 1)]
      · rw [ite_eq_left (by omega)]
      · intro k _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hB]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega)]

end PolyCollatz
