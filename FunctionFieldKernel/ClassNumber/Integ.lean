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

public import Mathlib

/-! The ring of integers of `K(√F)`, for `F` squarefree in an integrally closed domain `R`
in which `2` is a unit, is `R[√F]`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ClassNumber

open Polynomial
open scoped QuadraticAlgebra

noncomputable section

section Coords

variable {K L : Type} [Field K] [Field L] [_root_.Algebra K L] {F : K} {α : L}

/-- The embedding `K[√F] → L` sending `√F` to `α`. -/
def liftRad (hα : α ^ 2 = algebraMap K L F) : QuadraticAlgebra K F 0 →ₐ[K] L :=
  QuadraticAlgebra.lift ⟨α, by
    rw [← sq, hα, zero_smul, add_zero, _root_.Algebra.algebraMap_eq_smul_one]⟩

theorem liftRad_apply (hα : α ^ 2 = algebraMap K L F) (w : QuadraticAlgebra K F 0) :
    liftRad hα w = algebraMap K L w.re + algebraMap K L w.im * α := by
  show w.re • (1 : L) + w.im • α = _
  rw [← _root_.Algebra.algebraMap_eq_smul_one, _root_.Algebra.smul_def]

theorem liftRad_bijective (h : Module.finrank K L = 2) (hF : ¬ IsSquare F)
    (hα : α ^ 2 = algebraMap K L F) : Function.Bijective (liftRad hα) := by
  have : Fact (∀ r : K, r ^ 2 ≠ F + 0 * r) := ⟨fun r hr => hF ⟨r, by rw [← sq, hr]; ring⟩⟩
  have : Module.Finite K L := Module.finite_of_finrank_eq_succ h
  have hinj : Function.Injective (liftRad hα) := (liftRad hα).toRingHom.injective
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (liftRad hα).toLinearMap) (by rw [h, QuadraticAlgebra.finrank_eq_two])).1 hinj

/-- Coordinates on `L = K(√F)`. -/
def coords (h : Module.finrank K L = 2) (hF : ¬ IsSquare F) (hα : α ^ 2 = algebraMap K L F) :
    QuadraticAlgebra K F 0 ≃ₐ[K] L :=
  AlgEquiv.ofBijective _ (liftRad_bijective h hF hα)

end Coords

section Int

variable {R K L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [DecompositionMonoid R] [Field K]
  [_root_.Algebra R K] [IsFractionRing R K] [Field L] [_root_.Algebra K L] [_root_.Algebra R L]
  [IsScalarTower R K L] {F : R}

/-- Conjugation of `L`. -/
def conjL {F : K} (e : QuadraticAlgebra K F 0 ≃ₐ[K] L) : L →+* L :=
  e.toRingEquiv.toRingHom.comp ((starRingEnd (QuadraticAlgebra K F 0)).comp
    e.symm.toRingEquiv.toRingHom)

theorem conjL_apply {F : K} (e : QuadraticAlgebra K F 0 ≃ₐ[K] L) (w : QuadraticAlgebra K F 0) :
    conjL e (e w) = e (star w) := by
  change e (star (e.symm (e w))) = _
  rw [e.symm_apply_apply]

theorem e_C {F : K} (e : QuadraticAlgebra K F 0 ≃ₐ[K] L) (x : K) :
    e ⟨x, 0⟩ = algebraMap K L x := e.commutes x

theorem isIntegral_conjL {F : K} (e : QuadraticAlgebra K F 0 ≃ₐ[K] L) {z : L}
    (hz : IsIntegral R z) : IsIntegral R (conjL e z) := by
  refine hz.map_of_comp_eq (RingHom.id R) _ (RingHom.ext fun r => ?_)
  simp only [RingHom.comp_apply, RingHom.id_apply, IsScalarTower.algebraMap_apply R K L]
  rw [← e_C e, conjL_apply]; congr 1; apply QuadraticAlgebra.ext <;> simp

theorem exists_of_int {x : K} (h : IsIntegral R (algebraMap K L x)) :
    ∃ r : R, algebraMap R K r = x :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (A := K) (B := L)).1 h)

/-- `X² - t X + n`. -/
def qp (t n : R) : R[X] := X ^ 2 + (C (-t) * X + C n)

theorem qp_monic (t n : R) : (qp t n).Monic :=
  monic_X_pow_add ((degree_add_le _ _).trans_lt (max_lt
    ((degree_mul_le _ _).trans_lt (by
      refine (add_le_add degree_C_le degree_X_le).trans_lt ?_; norm_num))
    (degree_C_le.trans_lt (by norm_num))))

theorem isIntegral_of_qp (t n : R) {z : L}
    (h : z ^ 2 - algebraMap R L t * z + algebraMap R L n = 0) : IsIntegral R z :=
  ⟨qp t n, qp_monic t n, by
    rw [← aeval_def]; simp only [qp, map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg]
    linear_combination h⟩

variable (e : QuadraticAlgebra K (algebraMap R K F) 0 ≃ₐ[K] L)

/-- The embedding `R[√F] → L`. -/
def embR : QuadraticAlgebra R F 0 →+* L :=
  e.toRingEquiv.toRingHom.comp
    { toFun := fun w => ⟨algebraMap R K w.re, algebraMap R K w.im⟩
      map_one' := by apply QuadraticAlgebra.ext <;> simp
      map_mul' := fun x y => by apply QuadraticAlgebra.ext <;> simp
      map_zero' := by apply QuadraticAlgebra.ext <;> simp
      map_add' := fun x y => by apply QuadraticAlgebra.ext <;> simp }

theorem embR_apply (w : QuadraticAlgebra R F 0) :
    embR e w = e ⟨algebraMap R K w.re, algebraMap R K w.im⟩ := rfl

theorem embR_injective : Function.Injective (embR e) := fun x y h => by
  have := e.injective h
  exact QuadraticAlgebra.ext (IsFractionRing.injective R K (congrArg QuadraticAlgebra.re this))
    (IsFractionRing.injective R K (congrArg QuadraticAlgebra.im this))

theorem isIntegral_embR (w : QuadraticAlgebra R F 0) : IsIntegral R (embR e w) := by
  refine isIntegral_of_qp (w.re + w.re) (w.re ^ 2 - F * w.im ^ 2) ?_
  rw [IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R K L, ← e_C e,
    ← e_C e, embR_apply, ← map_pow, ← map_mul, ← map_sub, ← map_add, ← map_zero e]
  congr 1
  apply QuadraticAlgebra.ext <;> simp [sq] <;> ring

theorem exists_embR (h2 : IsUnit (2 : R)) (hF : Squarefree F) {z : L} (hz : IsIntegral R z) :
    ∃ w, embR e w = z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
  have hc := isIntegral_conjL e hz
  rw [conjL_apply] at hc
  obtain ⟨t, ht⟩ := exists_of_int (R := R) (x := 2 * x) (by
    rw [← e_C e]
    convert hz.add hc using 1
    rw [← map_add]; congr 1; apply QuadraticAlgebra.ext <;> simp; ring)
  obtain ⟨n, hn⟩ := exists_of_int (R := R) (x := x ^ 2 - algebraMap R K F * y ^ 2) (by
    rw [← e_C e]
    convert hz.mul hc using 1
    rw [← map_mul]; congr 1; apply QuadraticAlgebra.ext <;> simp <;> ring)
  obtain ⟨c, hc2⟩ := h2.exists_right_inv
  have hx : algebraMap R K (c * t) = x := by
    have : algebraMap R K c * 2 = 1 := by
      rw [← map_ofNat (algebraMap R K) 2, ← map_mul, mul_comm, hc2, map_one]
    rw [map_mul, ht, ← mul_assoc, this, one_mul]
  set d := (c * t) ^ 2 - n
  have hd : algebraMap R K d = algebraMap R K F * y ^ 2 := by
    rw [map_sub, map_pow, hx, hn]; ring
  obtain ⟨s, hs⟩ : ∃ s : R, algebraMap R K s = algebraMap R K F * y := by
    refine IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.of_pow two_pos ?_)
    rw [mul_pow, sq (algebraMap R K F), mul_assoc, ← hd, ← map_mul]; exact isIntegral_algebraMap
  obtain ⟨y', rfl⟩ : F ∣ s := (hF.dvd_pow_iff_dvd two_ne_zero).1 ⟨d, by
    apply IsFractionRing.injective R K
    rw [map_pow, hs, map_mul, hd]; ring⟩
  have hF0 : algebraMap R K F ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hF.ne_zero
  rw [map_mul] at hs
  exact ⟨⟨c * t, y'⟩, by rw [embR_apply]; simp only [hx, mul_left_cancel₀ hF0 hs]⟩

end Int

end

end ClassNumber
