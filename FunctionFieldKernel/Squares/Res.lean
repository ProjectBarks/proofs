/-
Copyright 2026 Brandon Barker.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FunctionFieldKernel.Squares.Ord

/-!
# Squares modulo a finite place
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

set_option autoImplicit false
set_option linter.all false

namespace SquareClasses

open KernelCore

open IsDedekindDomain

variable {K : Type} [Field K] [FFld K] [RatF K] (v : Pl K) {x y : K}

/-- The residue field. -/
abbrev RF := OInt K ⧸ v.asIdeal

noncomputable scoped instance : Field (RF v) := Ideal.Quotient.field v.asIdeal
noncomputable scoped instance : Fintype (RF v) := Fintype.ofFinite _

/-- Reduction of an integer. -/
noncomputable def red : OInt K →+* RF v := Ideal.Quotient.mk v.asIdeal

theorem red_eq_zero {a : OInt K} : red v a = 0 ↔ a ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem

theorem red_surj : Function.Surjective (red v) := Ideal.Quotient.mk_surjective

theorem red_eq_iff {a b : OInt K} : red v a = red v b ↔ a - b ∈ v.asIdeal := Ideal.Quotient.eq

theorem red_ne_zero {a : OInt K} (h : a ∉ v.asIdeal) : red v a ≠ 0 := (red_eq_zero v).not.2 h

/-- `b` is a square modulo `v`. -/
def ResSq (b : OInt K) : Prop := ∃ x : OInt K, x * x - b ∈ v.asIdeal

theorem resSq_iff (b : OInt K) : ResSq v b ↔ IsSquare (red v b) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨red v x, by rw [← map_mul]; exact ((red_eq_iff v).2 hx).symm⟩
  · rintro ⟨r, hr⟩
    obtain ⟨x, rfl⟩ := red_surj v r
    exact ⟨x, (red_eq_iff v).1 (by rw [map_mul, hr])⟩

open Classical in
/-- The residue of an element integral at `v`. -/
noncomputable def res (x : K) : RF v :=
  if h : IntAt v x then red v (exists_frac v h).choose / red v (exists_frac v h).choose_spec.choose
  else 0

theorem res_eq {a d : OInt K} (hd : d ∉ v.asIdeal) (e : x * up d = up a) : res v x = red v a / red v d := by
  have hd0 := coe_ne_zero' (ne_zero_of_notMem v hd)
  have hx : IntAt v x := by
    by_cases hx0 : x = 0
    · rw [hx0]; exact intAt_zero v
    have := ord_coe_nonneg v a
    rw [← e, ord_mul v hx0 hd0, (ord_coe_eq_zero v (ne_zero_of_notMem v hd)).2 hd, add_zero] at this
    exact intAt_of_nonneg v this
  rw [res, dite_eq_left hx]
  obtain ⟨hd', e'⟩ := (exists_frac v hx).choose_spec.choose_spec
  generalize (exists_frac v hx).choose_spec.choose = d' at *
  generalize (exists_frac v hx).choose = a' at *
  rw [div_eq_div_iff (red_ne_zero v hd') (red_ne_zero v hd), ← map_mul, ← map_mul]
  congr 1
  apply OInt.coe_injective (k := K)
  change up (a' * d) = up (a * d')
  simp only [map_mul] at *
  linear_combination up d' * e - up d * e'

theorem res_coe (a : OInt K) : res v (up a) = red v a := by
  have : (1 : OInt K) ∉ v.asIdeal := (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top
  rw [res_eq v this (a := a) (by simp)]; simp

theorem res_one : res v (1 : K) = 1 := by simpa using res_coe v 1
theorem res_zero : res v (0 : K) = 0 := by simpa using res_coe v 0
theorem res_ofNat (n : ℕ) [n.AtLeastTwo] : res v (OfNat.ofNat n : K) = OfNat.ofNat n := by
  have := res_coe v (n : OInt K)
  rwa [up, map_natCast, map_natCast] at this

theorem res_mul (hx : IntAt v x) (hy : IntAt v y) : res v (x * y) = res v x * res v y := by
  obtain ⟨a, d, hd, e⟩ := exists_frac v hx
  obtain ⟨b, f, hf, e'⟩ := exists_frac v hy
  rw [res_eq v hd e, res_eq v hf e', res_eq v (a := a * b) (d := d * f)
    (v.isPrime.mul_notMem hd hf) (by simp only [map_mul, map_add] at *; linear_combination (y * up f) * e + up a * e')]
  simp only [map_mul]; ring

theorem res_add (hx : IntAt v x) (hy : IntAt v y) : res v (x + y) = res v x + res v y := by
  obtain ⟨a, d, hd, e⟩ := exists_frac v hx
  obtain ⟨b, f, hf, e'⟩ := exists_frac v hy
  rw [res_eq v hd e, res_eq v hf e', res_eq v (a := a * f + b * d) (d := d * f)
    (v.isPrime.mul_notMem hd hf) (by simp only [map_mul, map_add] at *; linear_combination up f * e + up d * e')]
  simp only [map_mul, map_add]
  rw [div_add_div _ _ (red_ne_zero v hd) (red_ne_zero v hf)]; ring

theorem res_neg (hx : IntAt v x) : res v (-x) = -res v x := by
  obtain ⟨a, d, hd, e⟩ := exists_frac v hx
  rw [res_eq v hd e, res_eq v (a := -a) hd (by simp only [map_neg] at *; linear_combination -e)]
  simp [neg_div]

theorem res_sub (hx : IntAt v x) (hy : IntAt v y) : res v (x - y) = res v x - res v y := by
  rw [sub_eq_add_neg, res_add v hx (hy.neg v), res_neg v hy, sub_eq_add_neg]

theorem res_eq_zero_iff (hx : IntAt v x) : res v x = 0 ↔ v.valuation K x < 1 := by
  obtain ⟨a, d, hd, e⟩ := exists_frac v hx
  have h1 : v.valuation K (up d) = 1 := (HeightOneSpectrum.valuation_eq_one_iff_notMem v).2 hd
  have h2 : v.valuation K (up a) < 1 ↔ a ∈ v.asIdeal := HeightOneSpectrum.valuation_lt_one_iff_mem v a
  rw [res_eq v hd e, div_eq_zero_iff, or_iff_left (red_ne_zero v hd), red_eq_zero,
    ← h2, ← e, map_mul, h1, mul_one]

theorem res_ne_zero (hx : x ≠ 0) (h : ord v x = 0) : res v x ≠ 0 := by
  rw [Ne, res_eq_zero_iff v (intAt_of_nonneg v h.ge), (ord_eq_zero_iff v hx).1 h]
  exact lt_irrefl _

theorem res_eq_zero_of_pos (hx : x ≠ 0) (h : 0 < ord v x) : res v x = 0 :=
  (res_eq_zero_iff v (intAt_of_nonneg v h.le)).2 (by
    simpa using (ord_lt_ord v one_ne_zero hx).1 (by simpa using h))

theorem ord_eq_zero_of_res (hx : IntAt v x) (h : res v x ≠ 0) : x ≠ 0 ∧ ord v x = 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; exact h (res_zero v)
  exact ⟨hx0, (ord_nonneg v hx).antisymm' (not_lt.1 fun h' => h (res_eq_zero_of_pos v hx0 h'))⟩

theorem res_inv (hx : x ≠ 0) (h : ord v x = 0) : res v x⁻¹ = (res v x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← res_mul v (intAt_of_nonneg v (by simp [h])) (intAt_of_nonneg v h.ge), inv_mul_cancel₀ hx,
    res_one]

theorem res_div (hx : IntAt v x) (hy : y ≠ 0) (h : ord v y = 0) : res v (x / y) = res v x / res v y := by
  rw [div_eq_mul_inv, res_mul v hx (intAt_of_nonneg v (by simp [h])), res_inv v hy h,
    div_eq_mul_inv]

/-- `x` is a unit at `v` whose residue is a square. -/
def UnitSq (x : K) : Prop := x ≠ 0 ∧ ord v x = 0 ∧ IsSquare (res v x)

/-- `x` is a square times a unit at `v` whose residue is a square. -/
def SqAt (x : K) : Prop := ∃ c : K, c ≠ 0 ∧ UnitSq v (x * (c * c))

theorem UnitSq.sqAt (h : UnitSq v x) : SqAt v x := ⟨1, one_ne_zero, by simpa using h⟩

theorem SqAt.ne_zero (h : SqAt v x) : x ≠ 0 := by
  obtain ⟨c, -, h, -⟩ := h; exact left_ne_zero_of_mul h

theorem SqAt.even (h : SqAt v x) : Even (ord v x) := by
  have hx := h.ne_zero v
  obtain ⟨c, hc, -, h, -⟩ := h
  rw [ord_mul v hx (mul_ne_zero hc hc), ord_mul v hc hc] at h
  exact ⟨-ord v c, by omega⟩

theorem UnitSq.mul (hx : UnitSq v x) (hy : UnitSq v y) : UnitSq v (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, by rw [ord_mul v hx.1 hy.1, hx.2.1, hy.2.1, add_zero], by
    rw [res_mul v (intAt_of_nonneg v hx.2.1.ge) (intAt_of_nonneg v hy.2.1.ge)]
    exact hx.2.2.mul hy.2.2⟩

theorem SqAt.mul (hx : SqAt v x) (hy : SqAt v y) : SqAt v (x * y) := by
  obtain ⟨c, hc, h⟩ := hx
  obtain ⟨d, hd, h'⟩ := hy
  refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
  convert h.mul v h' using 1; ring

theorem sqAt_sq (hx : x ≠ 0) : SqAt v (x * x) :=
  ⟨x⁻¹, inv_ne_zero hx, by
    rw [show x * x * (x⁻¹ * x⁻¹) = 1 by field_simp]
    exact ⟨one_ne_zero, ord_one v, by rw [res_one]; exact IsSquare.one⟩⟩

theorem sqAt_of_isSquare (hx : x ≠ 0) (h : IsSquare x) : SqAt v x := by
  obtain ⟨c, rfl⟩ := h; exact sqAt_sq v (left_ne_zero_of_mul hx)

theorem sqAt_mul_sq (hy : y ≠ 0) : SqAt v (x * (y * y)) ↔ SqAt v x := by
  refine ⟨fun h => ?_, fun h => h.mul v (sqAt_sq v hy)⟩
  obtain ⟨c, hc, h⟩ := h
  exact ⟨y * c, mul_ne_zero hy hc, by convert h using 1; ring⟩

theorem sqAt_mul_iff (hy : SqAt v y) : SqAt v (x * y) ↔ SqAt v x := by
  refine ⟨fun h => ?_, fun h => h.mul v hy⟩
  have := h.mul v hy
  rwa [mul_assoc, sqAt_mul_sq v (hy.ne_zero v)] at this

theorem sqAt_iff_unitSq (hx : x ≠ 0) (h : ord v x = 0) : SqAt v x ↔ UnitSq v x := by
  refine ⟨?_, UnitSq.sqAt v⟩
  rintro ⟨c, hc, -, h1, h2⟩
  rw [ord_mul v hx (mul_ne_zero hc hc), ord_mul v hc hc] at h1
  have hc1 : ord v c = 0 := by omega
  have ic := intAt_of_nonneg v hc1.ge
  rw [res_mul v (intAt_of_nonneg v h.ge) (ic.mul v ic), res_mul v ic ic] at h2
  obtain ⟨r, hr⟩ := h2
  have := res_ne_zero v hc hc1
  exact ⟨hx, h, r / res v c, by field_simp; linear_combination hr⟩

/-- An element of even valuation is a unit up to a square. -/
theorem exists_unit_rep (hx : x ≠ 0) (h : Even (ord v x)) :
    ∃ c : K, c ≠ 0 ∧ ord v (x * (c * c)) = 0 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨π, hπ, e⟩ := exists_unif v
  have hπ' := coe_ne_zero' hπ
  have hc : (up π) ^ (-m) ≠ 0 := zpow_ne_zero _ hπ'
  refine ⟨_, hc, ?_⟩
  rw [ord_mul v hx (mul_ne_zero hc hc), ord_mul v hc hc, ord_zpow, e]; omega

/-! ### Multiplicativity of the quadratic character -/

theorem isSquare_mul_iff_field {F : Type} [Field F] [Fintype F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  classical
  have key : ∀ c : F, c ≠ 0 → (quadraticChar F c = 1 ∧ IsSquare c) ∨
      (quadraticChar F c = -1 ∧ ¬ IsSquare c) := fun c hc => by
    by_cases h : IsSquare c
    · exact Or.inl ⟨(quadraticChar_one_iff_isSquare hc).2 h, h⟩
    · exact Or.inr ⟨quadraticChar_neg_one_iff_not_isSquare.2 h, h⟩
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha hb), map_mul]
  rcases key a ha with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases key b hb with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
    simp [e1, e2, h1, h2]

theorem sqAt_mul_iff_iff (hx : x ≠ 0) (hy : y ≠ 0) (ex : Even (ord v x)) (ey : Even (ord v y)) :
    SqAt v (x * y) ↔ (SqAt v x ↔ SqAt v y) := by
  obtain ⟨c, hc, h1⟩ := exists_unit_rep v hx ex
  obtain ⟨d, hd, h2⟩ := exists_unit_rep v hy ey
  rw [← sqAt_mul_sq v hc (x := x), ← sqAt_mul_sq v hd (x := y), ← sqAt_mul_sq v (mul_ne_zero hc hd)
    (x := x * y), show x * y * (c * d * (c * d)) = x * (c * c) * (y * (d * d)) by ring]
  have hx' := mul_ne_zero hx (mul_ne_zero hc hc)
  have hy' := mul_ne_zero hy (mul_ne_zero hd hd)
  rw [sqAt_iff_unitSq v hx' h1, sqAt_iff_unitSq v hy' h2, sqAt_iff_unitSq v (mul_ne_zero hx' hy')
    (by rw [ord_mul v hx' hy', h1, h2, add_zero])]
  simp only [UnitSq, res_mul v (intAt_of_nonneg v h1.ge) (intAt_of_nonneg v h2.ge)]
  rw [isSquare_mul_iff_field (res_ne_zero v hx' h1) (res_ne_zero v hy' h2)]
  simp [hx, hy, hc, hd, h1, h2, ord_mul v hx' hy']

theorem sqAt_coe_iff {a : OInt K} (ha : a ∉ v.asIdeal) : SqAt v (up a) ↔ ResSq v a := by
  have ha0 := ne_zero_of_notMem v ha
  have h := (ord_coe_eq_zero v ha0).2 ha
  rw [sqAt_iff_unitSq v (coe_ne_zero' ha0) h, resSq_iff, UnitSq, res_coe]
  simp [ha0, h]

end SquareClasses
