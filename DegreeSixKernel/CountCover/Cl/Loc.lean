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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CountCover.Cl.Shim
public import DegreeSixKernel.CountCover.HM.TernaryPlaces
public import DegreeSixKernel.CountCover.HM.HasseMinkowskiTernary
public import DegreeSixKernel.CountCover.HM.Isotropic
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Isotropy of indefinite unimodular ternary forms -/

set_option linter.all false

namespace CountCover.Cl.Iv

open Matrix Finset CountCover.Cl.BB

attribute [local instance] Classical.propDecidable

noncomputable section

open CountCover.HM

section Ring
variable {R S : Type} [CommRing R] [CommRing S]

theorem qf_pb (P A : M3 R) (x : Fin 3 → R) : qf (pb P A) x = qf A (P *ᵥ x) := by
  rw [qf, qf, pb, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem det_pb (P A : M3 R) : (pb P A).det = P.det ^ 2 * A.det := by
  rw [pb, det_mul, det_mul, det_transpose]; ring

theorem map_pb (φ : R →+* S) (P A : M3 R) : (pb P A).map φ = pb (P.map φ) (A.map φ) := by
  rw [pb, Matrix.map_mul, Matrix.map_mul]; rfl

theorem map_castM (φ : R →+* S) (A : M3 ℤ) : (castM R A).map φ = castM S A := by
  ext i j; simp [castM]

theorem det_castM {A : M3 ℤ} (hA : Unimod A) : (castM R A).det = 1 := by
  have := (Int.castRingHom R).map_det A
  rw [hA.2, map_one] at this; exact this.symm

theorem symm_castM {A : M3 ℤ} (hA : Unimod A) : (castM R A).IsSymm :=
  (show A.IsSymm from hA.1).map _

theorem qf_diag (d x : Fin 3 → R) :
    qf (diagonal d) x = d 0 * x 0 ^ 2 + d 1 * x 1 ^ 2 + d 2 * x 2 ^ 2 := by
  simp [qf, dotProduct, Fin.sum_univ_three, mulVec_diagonal]; ring

/-- `A` has a nonzero isotropic vector. -/
def Isot (A : M3 R) : Prop := ∃ x, x ≠ 0 ∧ qf A x = 0

/-- The diagonal form has a nonzero zero. -/
def Iso3 (a b c : R) : Prop :=
  ∃ x y z : R, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0

theorem isot_diag (d : Fin 3 → R) : Isot (diagonal d) ↔ Iso3 (d 0) (d 1) (d 2) := by
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x 0, x 1, x 2, fun h' => hx ?_, by rwa [qf_diag] at h⟩
    funext i; fin_cases i; exacts [h'.1, h'.2.1, h'.2.2]
  · rintro ⟨x, y, z, h, h0⟩
    exact ⟨![x, y, z], fun e => h ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩, by rwa [qf_diag]⟩

theorem mulVec_ne_zero' {P : M3 R} (hP : IsUnit P.det) {x : Fin 3 → R} (hx : x ≠ 0) :
    P *ᵥ x ≠ 0 := fun e => hx (by
  have := congrArg (P⁻¹ *ᵥ ·) e
  simpa [mulVec_mulVec, nonsing_inv_mul _ hP] using this)

theorem Isot.of_pb {P A B : M3 R} (hP : IsUnit P.det) (h : pb P A = B) (hB : Isot B) : Isot A := by
  obtain ⟨x, hx, h0⟩ := hB
  exact ⟨P *ᵥ x, mulVec_ne_zero' hP hx, by rw [← qf_pb, h, h0]⟩

theorem Isot.to_pb {P A B : M3 R} (hP : IsUnit P.det) (h : pb P A = B) (hA : Isot A) : Isot B :=
  hA.of_pb (P := P⁻¹) (isUnit_nonsing_inv_det _ hP) (by
    have : pb P⁻¹ (pb P A) = pb (P * P⁻¹) A := by simp only [pb, transpose_mul, Matrix.mul_assoc]
    rw [← h, this, mul_nonsing_inv _ hP]; simp [pb])

theorem isUnit_det_map (φ : R →+* S) {P : M3 R} (hP : IsUnit P.det) : IsUnit (P.map φ).det :=
  isUnit_det_of_right_inverse (B := P⁻¹.map φ) (by
    rw [← Matrix.map_mul, mul_nonsing_inv _ hP, Matrix.map_one _ (map_zero _) (map_one _)])

theorem pb_map_diag (φ : R →+* S) {A : M3 ℤ} {P : M3 R} {d : Fin 3 → R}
    (h : pb P (castM R A) = diagonal d) :
    pb (P.map φ) (castM S A) = diagonal fun i => φ (d i) := by
  rw [← map_castM φ, ← map_pb, h, diagonal_map (map_zero _)]

end Ring

/-- Unimodular ternary forms are isotropic over `ℚ_p` for odd `p`. -/
theorem isot_padic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {A : M3 ℤ} (hA : Unimod A) :
    Isot (castM ℚ_[p] A) := by
  set M := castM ℤ_[p] A
  have hM : M.IsSymm := symm_castM hA
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_of_isUnit_two
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hM)
    (PadicInt.isUnit_two hp)
  let w := v.reindex (v.indexEquiv (Pi.basisFun ℤ_[p] (Fin 3)))
  have hw : M.toBilin'.iIsOrtho w := fun i j hij ↦ by
    simpa only [Function.onFun, w, Module.Basis.reindex_apply] using
      hv ((v.indexEquiv (Pi.basisFun ℤ_[p] (Fin 3))).symm.injective.ne hij)
  have key := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun ℤ_[p] (Fin 3)) w
    M.toBilin'
  rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin',
    hw.toMatrix_eq_diagonal] at key
  set P := (Pi.basisFun ℤ_[p] (Fin 3)).toMatrix w
  have hP : IsUnit P.det := (Pi.basisFun ℤ_[p] (Fin 3)).isUnit_det w
  have key' : pb P M = diagonal fun i => M.toBilin' (w i) (w i) := key
  have hu : ∀ i, IsUnit (M.toBilin' (w i) (w i)) := by
    have : IsUnit (pb P M).det := by rw [det_pb, det_castM hA, mul_one]; exact hP.pow 2
    rw [key', det_diagonal] at this
    exact IsUnit.prod_univ_iff.1 this
  obtain ⟨x, hx, h0⟩ := HilbertSymbol.diagonal_unit_isotropic p hp (n := 3) (by norm_num)
    fun i => (hu i).unit
  let φ : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  refine Isot.of_pb (isUnit_det_map φ hP) (pb_map_diag φ key') ⟨x, hx, ?_⟩
  rw [qf_diag]
  rw [Fin.sum_univ_three] at h0
  exact h0

theorem iso3_real {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hprod : 0 < a * b * c) (hneg : a < 0 ∨ b < 0 ∨ c < 0) : Iso3 (a : ℝ) b c := by
  have key : ∀ {u v : ℚ}, u * v < 0 → ∃ s t : ℝ, s ≠ 0 ∧ (u : ℝ) * s ^ 2 + v * t ^ 2 = 0 := by
    intro u v h
    have h' : (u : ℝ) * v < 0 := by exact_mod_cast h
    refine ⟨√|((v : ℝ))|, √|(u : ℝ)|, ?_, ?_⟩
    · exact (Real.sqrt_pos.2 (abs_pos.2 (right_ne_zero_of_mul h'.ne))).ne'
    rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    rcases mul_neg_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_neg h2]; ring
    · rw [abs_of_neg h1, abs_of_pos h2]; ring
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  by_cases h1 : a * b < 0
  · obtain ⟨s, t, hs, e⟩ := key h1
    exact ⟨s, t, 0, fun h => hs h.1, by linear_combination e⟩
  have h2 : 0 < a * b := (not_lt.1 h1).lt_of_ne hab.symm
  have hc' : 0 < c := pos_of_mul_pos_right hprod h2.le
  have ha' : a < 0 := by
    rcases hneg with h | h | h
    · exact h
    · exact neg_of_mul_pos_left h2 h.le
    · linarith
  obtain ⟨s, t, hs, e⟩ := key (mul_neg_of_neg_of_pos ha' hc')
  exact ⟨s, 0, t, fun h => hs h.1, by linear_combination e⟩

/-- A rational diagonalization with a negative entry makes the form isotropic. -/
theorem isot_rat {A : M3 ℤ} (hA : Unimod A) {P : M3 ℚ} {d : Fin 3 → ℚ} (hP : IsUnit P.det)
    (h : pb P (castM ℚ A) = diagonal d) (hneg : d 0 < 0 ∨ d 1 < 0 ∨ d 2 < 0) :
    Isot (castM ℚ A) := by
  have hprod : 0 < d 0 * d 1 * d 2 := by
    have := det_pb P (castM ℚ A)
    rw [h, det_castM hA, mul_one, det_diagonal, Fin.prod_univ_three] at this
    rw [this]; exact sq_pos_of_ne_zero hP.ne_zero
  have h0 : d 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod.ne')
  have h1 : d 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod.ne')
  have h2 : d 2 ≠ 0 := right_ne_zero_of_mul hprod.ne'
  have hG := Rat.Place.exists_ternary_eq_zero_of_forall_ne h0 h1 h2
    (.finite ⟨2, Nat.prime_two⟩) (fun v hv => by
      cases v with
      | infinite => exact iso3_real h0 h1 h2 hprod hneg
      | finite p =>
        have : Fact p.1.Prime := ⟨p.2⟩
        have hp : p.1 ≠ 2 := fun e => hv (by congr 1; exact Subtype.ext e)
        let φ := Rat.castHom ℚ_[p.1]
        exact (isot_diag fun k => (d k : ℚ_[p.1])).1
          ((isot_padic hp hA).to_pb (isUnit_det_map φ hP) (pb_map_diag φ h)))
  exact Isot.of_pb hP h ((isot_diag d).2 (Rat.exists_ternary_eq_zero_of_forall_local h0 h1
    h2 (hG .infinite) fun p _ => hG (.finite ⟨p, Fact.out⟩)))

end

end CountCover.Cl.Iv
end
