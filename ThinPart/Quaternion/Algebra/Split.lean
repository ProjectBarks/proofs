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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Algebra.Basic

@[expose] public section

set_option linter.all false

/-!
# Splitting of quaternion algebras over a field of characteristic zero
-/

set_option linter.unusedSectionVars false

namespace GapTheory.QF.Algebra

/-- `(a, b)_F` splits: `b` is a norm from `F(√a)`. -/
def Splits {F : Type} [CommRing F] (a b : F) : Prop := ∃ x y : F, x ^ 2 - a * y ^ 2 = b

/-- `2 × 2` matrices. -/
abbrev M2 (F : Type) := Matrix (Fin 2) (Fin 2) F

section Field

variable {F : Type} [Field F] {a b : F}

theorem splits_of_sq {c : F} (h : c ^ 2 = b) : Splits a b := ⟨c, 0, by simpa using h⟩

variable [CharZero F]

theorem splits_of_sq_left (ha : a ≠ 0) {c : F} (h : c ^ 2 = a) : Splits a b := by
  have hc : c ≠ 0 := by rintro rfl; exact ha (by simpa using h.symm)
  refine ⟨(b + 1) / 2, (b - 1) / 2 / c, ?_⟩
  rw [← h]; field_simp; ring

theorem splits_iff_isotropic (ha : a ≠ 0) (_hb : b ≠ 0) :
    Splits a b ↔ ∃ x : Q F a b, x ≠ 0 ∧ nrd x = 0 := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨⟨x, y, 1, 0⟩, fun e => one_ne_zero (congrArg QuaternionAlgebra.imJ e), ?_⟩
    simp [nrd, h]
  · rintro ⟨⟨t, u, v, w⟩, hne, h⟩
    simp only [nrd] at h
    by_cases hd : v ^ 2 - a * w ^ 2 = 0
    · by_cases hvw : v = 0 ∧ w = 0
      · obtain ⟨rfl, rfl⟩ := hvw
        have hu : u ≠ 0 := by
          rintro rfl
          have : t = 0 := by simpa using h
          exact hne (by subst this; rfl)
        exact splits_of_sq_left ha (c := t / u) (by field_simp; linear_combination h)
      · have hw : w ≠ 0 := by
          rintro rfl
          exact hvw ⟨by simpa using hd, rfl⟩
        exact splits_of_sq_left ha (c := v / w) (by field_simp; linear_combination hd)
    · refine ⟨(t * v - a * u * w) / (v ^ 2 - a * w ^ 2), (u * v - t * w) / (v ^ 2 - a * w ^ 2), ?_⟩
      generalize hD : v ^ 2 - a * w ^ 2 = D at hd ⊢
      field_simp
      subst hD
      linear_combination (v ^ 2 - a * w ^ 2) * h

theorem splits_comm (ha : a ≠ 0) (hb : b ≠ 0) : Splits a b ↔ Splits b a := by
  rw [splits_iff_isotropic ha hb, splits_iff_isotropic hb ha]
  constructor
  · rintro ⟨⟨t, u, v, w⟩, hne, h⟩
    refine ⟨⟨t, v, u, w⟩, fun e => hne ?_, by simp only [nrd] at h ⊢; linear_combination h⟩
    cases e; rfl
  · rintro ⟨⟨t, u, v, w⟩, hne, h⟩
    refine ⟨⟨t, v, u, w⟩, fun e => hne ?_, by simp only [nrd] at h ⊢; linear_combination h⟩
    cases e; rfl

theorem nrd_ne_zero_of_not_splits (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ Splits a b) {x : Q F a b}
    (hx : x ≠ 0) : nrd x ≠ 0 := fun e => h ((splits_iff_isotropic ha hb).2 ⟨x, hx, e⟩)

theorem splits_map {E : Type} [Field E] (f : F →+* E) (h : Splits a b) : Splits (f a) (f b) := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨f x, f y, by rw [← h]; simp⟩

/-- A nonscalar element whose square is `d` exists only if `d` is a nonsquare in a division algebra. -/
theorem not_sq_of_not_splits (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ Splits a b) {x : Q F a b} {d : F}
    (hx : x ≠ sc x.re) (hd : x * x = sc d) (c : F) : c ^ 2 ≠ d := by
  rintro rfl
  have h1 : nrd ((x - sc c) * (x + sc c)) = 0 := by
    have : (x - sc c) * (x + sc c) = 0 := by
      rw [sub_mul, mul_add, mul_add, hd, mul_sc, sc_mul, sc_mul, sc_smul, ← sq]; abel
    rw [this, nrd_zero]
  rw [nrd_mul, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact hx (QuaternionAlgebra.eq_re_of_eq_coe (sub_eq_zero.1 (by_contra fun e =>
      nrd_ne_zero_of_not_splits ha hb h e h1) : x = sc c))
  · have : x = sc (-c) := by
      rw [eq_neg_of_add_eq_zero_left (by_contra fun e => nrd_ne_zero_of_not_splits ha hb h e h1)]
      ext <;> simp
    exact hx (QuaternionAlgebra.eq_re_of_eq_coe this)

/-! ### The isomorphism with matrices -/

/-- The matrix of a quaternion under the splitting given by `b = s² - a t²`. -/
def toM (s t : F) (x : Q F a b) : M2 F :=
  !![x.re + s * x.imJ + a * t * x.imK, a * x.imI - a * t * x.imJ - a * s * x.imK;
     x.imI + t * x.imJ + s * x.imK, x.re - s * x.imJ - a * t * x.imK]

/-- The inverse of `toM`. -/
def ofM (s t : F) (m : M2 F) : Q F a b :=
  ⟨(m 0 0 + m 1 1) / 2, (m 0 1 / a + m 1 0) / 2,
    (s * ((m 0 0 - m 1 1) / 2) + a * t * ((m 0 1 / a - m 1 0) / 2)) / b,
    (-t * ((m 0 0 - m 1 1) / 2) - s * ((m 0 1 / a - m 1 0) / 2)) / b⟩

theorem det_toM {s t : F} (h : s ^ 2 - a * t ^ 2 = b) (x : Q F a b) : (toM s t x).det = nrd x := by
  subst h; simp [toM, nrd, Matrix.det_fin_two]; ring

theorem trace_toM (s t : F) (x : Q F a b) : (toM s t x).trace = trd x := by
  simp [toM, trd, Matrix.trace_fin_two]; ring

/-- The splitting isomorphism attached to `b = s² - a t²`. -/
def splitEquiv (ha : a ≠ 0) (hb : b ≠ 0) (s t : F) (h : s ^ 2 - a * t ^ 2 = b) :
    Q F a b ≃ₐ[F] M2 F where
  toFun := toM s t
  invFun := ofM s t
  left_inv x := by
    ext <;> simp [toM, ofM] <;> field_simp <;> first
      | ring1
      | linear_combination (2 * x.imJ) * h
      | linear_combination (2 * x.imK) * h
  right_inv m := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toM, ofM] <;> field_simp <;> first
      | linear_combination (m 0 0 - m 1 1) * h
      | linear_combination (m 0 1 - a * m 1 0) * h
      | linear_combination (a * m 1 0 - m 0 1) * h
      | linear_combination (m 1 1 - m 0 0) * h
  map_mul' x y := by
    subst h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toM] <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toM, QuaternionAlgebra.algebraMap_eq, Matrix.algebraMap_eq_diagonal]

theorem splits_iff_equiv (ha : a ≠ 0) (hb : b ≠ 0) :
    Splits a b ↔ Nonempty (Q F a b ≃ₐ[F] M2 F) := by
  constructor
  · rintro ⟨s, t, h⟩; exact ⟨splitEquiv ha hb s t h⟩
  · rintro ⟨e⟩
    refine (splits_iff_isotropic ha hb).2 ⟨e.symm !![0, 1; 0, 0], fun h0 => ?_, ?_⟩
    · have := congrArg (fun m : M2 F => m 0 1) (e.apply_symm_apply !![0, 1; 0, 0])
      simp [h0] at this
    · have h2 : e.symm !![0, 1; 0, 0] * e.symm !![0, 1; 0, 0] = 0 := by
        rw [← map_mul, ← map_zero e.symm]; congr 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have := congrArg nrd h2
      simpa using this

/-! ### Invariance of trace and norm under any isomorphism -/

theorem m2_sq (m : M2 F) : m * m = m.trace • m - m.det • (1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
    Matrix.trace_fin_two] <;> ring

/-- Any isomorphism with matrices preserves reduced trace and norm. -/
theorem equiv_trace_det (e : Q F a b ≃ₐ[F] M2 F) (x : Q F a b) :
    (e x).trace = trd x ∧ (e x).det = nrd x := by
  have hsc : ∀ r : F, e (sc r) = r • (1 : M2 F) := fun r => by
    rw [sc_eq, AlgEquiv.commutes, _root_.Algebra.algebraMap_eq_smul_one]
  by_cases hx : x = sc x.re
  · rw [hx, hsc]; simp [trd]; ring
  · have h1 := congrArg e (sq_eq x)
    rw [map_mul, map_sub, map_smul, hsc, m2_sq] at h1
    have h2 : ((e x).trace - trd x) • e x = ((e x).det - nrd x) • (1 : M2 F) := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_sub_eq_sub]; exact h1
    have h3 : (e x).trace - trd x = 0 := by
      by_contra hne
      apply hx
      have h4 : e x = e (sc (((e x).trace - trd x)⁻¹ * ((e x).det - nrd x))) := by
        rw [hsc, mul_smul, ← h2, inv_smul_smul₀ hne]
      exact QuaternionAlgebra.eq_re_of_eq_coe (e.injective h4)
    rw [h3, zero_smul] at h2
    have h5 := congrFun (congrFun h2 0) 0
    simp at h5
    exact ⟨sub_eq_zero.1 h3, sub_eq_zero.1 h5.symm⟩

theorem equiv_det (e : Q F a b ≃ₐ[F] M2 F) (x : Q F a b) : (e x).det = nrd x :=
  (equiv_trace_det e x).2
theorem equiv_trace (e : Q F a b ≃ₐ[F] M2 F) (x : Q F a b) : (e x).trace = trd x :=
  (equiv_trace_det e x).1

/-- The induced isomorphism of norm-one groups. -/
def slEquiv (e : Q F a b ≃ₐ[F] M2 F) : SL1 a b ≃* Matrix.SpecialLinearGroup (Fin 2) F where
  toFun g := ⟨e g.val, by rw [equiv_det, g.norm_eq]⟩
  invFun g := ⟨e.symm g.1, by rw [← equiv_det e, AlgEquiv.apply_symm_apply]; exact g.2⟩
  left_inv g := SL1.ext (e.symm_apply_apply _)
  right_inv g := Subtype.ext (e.apply_symm_apply _)
  map_mul' g h := Subtype.ext (map_mul e _ _)

@[simp] theorem slEquiv_apply (e : Q F a b ≃ₐ[F] M2 F) (g : SL1 a b) :
    ((slEquiv e g : Matrix.SpecialLinearGroup (Fin 2) F) : M2 F) = e g.val := rfl

end Field

/-! ### Real and complex numbers -/

theorem splits_real_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : Splits a b ↔ 0 < a ∨ 0 < b := by
  constructor
  · rintro ⟨x, y, h⟩
    by_contra hc
    push Not at hc
    have ha' := lt_of_le_of_ne hc.1 ha
    have hb' := lt_of_le_of_ne hc.2 hb
    nlinarith [sq_nonneg x, mul_nonneg (neg_nonneg.2 hc.1) (sq_nonneg y)]
  · rintro (h | h)
    · exact splits_of_sq_left ha (Real.sq_sqrt h.le)
    · exact splits_of_sq (Real.sq_sqrt h.le)

theorem splits_complex (a b : ℂ) : Splits a b := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) two_pos
  exact splits_of_sq hc

end GapTheory.QF.Algebra
