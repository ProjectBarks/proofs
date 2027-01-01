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
public import DegreeSixKernel.KernelCore.Ord.Basic
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Subfields of a central division algebra -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KernelCore.Loc

open TauCeti TensorProduct Polynomial Module Subalgebra

noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [Algebra F D]
  [Algebra.IsCentral F D] [FiniteDimensional F D]

/-- Evaluation `F[X]/(p) → D` at a root of `p`. -/
def liftD {A : Type} [Ring A] [Algebra F A] (p : F[X]) (x : A) (h : aeval x p = 0) :
    AdjoinRoot p →ₐ[F] A :=
  Ideal.Quotient.liftₐ _ (aeval x) fun q hq ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hq
    rw [map_mul, h, zero_mul]

@[simp] theorem liftD_root {A : Type} [Ring A] [Algebra F A] (p : F[X]) (x : A)
    (h : aeval x p = 0) : liftD p x h (AdjoinRoot.root p) = x := aeval_X x

theorem finrank_adjoinRoot {p : F[X]} (hp : p ≠ 0) : finrank F (AdjoinRoot p) = p.natDegree := by
  rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]

/-- Two embeddings of a field into `D` are conjugate. -/
theorem exists_conj_emb {L : Type} [Field L] [Algebra F L] (f g : L →ₐ[F] D) :
    ∃ u : Dˣ, ∀ y, g y = u * f y * ↑u⁻¹ := by
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := L ⊗[F] D)
    (M := BaseChangeModule f) (N := BaseChangeModule g) F
    (by rw [BaseChangeModule.finrank_eq, BaseChangeModule.finrank_eq])
  set u := (BaseChangeModule.of g).symm (e (BaseChangeModule.of f 1)) with hu
  have key : ∀ l z, e (BaseChangeModule.of f (z * f l)) = BaseChangeModule.of g (z * u * g l) := by
    intro l z
    have : BaseChangeModule.of f (z * f l) = (l ⊗ₜ[F] z) • BaseChangeModule.of f 1 := by simp
    rw [this, map_smul, ← (BaseChangeModule.of g).apply_symm_apply (e _),
      BaseChangeModule.smul_of]
  have hne : u ≠ 0 := fun h0 ↦ by
    have := key 1 1
    simp only [map_one, mul_one, h0, mul_zero, map_zero, EmbeddingLike.map_eq_zero_iff] at this
    exact one_ne_zero this
  refine ⟨Units.mk0 u⁻¹ (inv_ne_zero hne), fun y ↦ ?_⟩
  have h1 := key y 1
  have h2 := key 1 (f y)
  simp only [one_mul, map_one, mul_one] at h1 h2
  rw [h1] at h2
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val]
  rw [inv_inv, mul_assoc, ← (BaseChangeModule.of g).injective h2]; simp [hne]

/-- Conjugation by a unit. -/
def conjHom (u : Dˣ) : D →ₐ[F] D where
  toFun x := u * x * ↑u⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, Units.mul_inv_cancel_right]

theorem conjHom_apply (u : Dˣ) (x : D) : conjHom (F := F) u x = u * x * ↑u⁻¹ := rfl

variable {L : Type} [Field L] [Algebra F L]

/-- The image of a maximal subfield is its own centralizer. -/
theorem mem_range_of_commute (f : L →ₐ[F] D) (hL : finrank F L = TauCeti.Algebra.deg F D)
    {z : D} (hz : ∀ y, f y * z = z * f y) : ∃ y, f y = z := by
  have h := (AlgHom.range_eq_centralizer_iff_finrank_mul_finrank_eq L f).2
    (by rw [hL, ← sq, TauCeti.Algebra.deg_sq])
  have : z ∈ f.range := by
    rw [h, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨y, rfl⟩; exact hz y
  exact this

/-- Some conjugate of `g` sends `w` to `x`, when `x` and `w` share an irreducible polynomial. -/
theorem exists_emb_apply (g : L →ₐ[F] D) {p : F[X]} (hp : Irreducible p) {w : L} {x : D}
    (hw : aeval w p = 0) (hx : aeval x p = 0) : ∃ g' : L →ₐ[F] D, g' w = x := by
  have : Fact (Irreducible p) := ⟨hp⟩
  obtain ⟨u, hu⟩ := exists_conj_emb (g.comp (liftD p w hw)) (liftD p x hx)
  refine ⟨(conjHom u).comp g, ?_⟩
  simpa [conjHom_apply] using (hu (AdjoinRoot.root p)).symm

open scoped IsMulCommutative in
/-- Every element of `D` lies in a maximal subfield. -/
theorem exists_maxSub (x : D) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra F M) (f : M →ₐ[F] D) (y : M),
      FiniteDimensional F M ∧ finrank F M = TauCeti.Algebra.deg F D ∧ f y = x := by
  let L : Subalgebra F D := Algebra.adjoin F {x}
  let : Field L := (IsField.of_isDomain_of_finite F L).toField
  let C := centralizer F (L : Set D)
  let : DivisionRing C := divisionRingOfFiniteDimensional F C
  let : Algebra.IsCentral L C := L.isCentral_centralizer
  let : Module.Finite L C := Module.Finite.of_restrictScalars_finite F L C
  obtain ⟨M, _, _, i, _, _, hM, -⟩
 :=
    TauCeti.Algebra.exists_isSplittingField_isSeparable_finrank_eq_deg L C
  let : Algebra F M := ((algebraMap L M).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfin : FiniteDimensional F M := Module.Finite.trans L M
  refine ⟨M, inferInstance, inferInstance, C.val.comp (i.restrictScalars F),
    algebraMap L M ⟨x, Algebra.self_mem_adjoin_singleton F x⟩, hfin, ?_, ?_⟩
  · have hC := finrank_mul_finrank_centralizer_of_isField L (Field.toIsField L)
    rw [← Module.finrank_mul_finrank F L C, ← TauCeti.Algebra.deg_sq L C,
      ← TauCeti.Algebra.deg_sq F D] at hC
    rw [← Module.finrank_mul_finrank F L M, hM]
    exact Nat.pow_left_injective two_ne_zero (show _ ^ 2 = _ ^ 2 by rw [mul_pow, ← hC]; ring)

  · simp [C]

end

end KernelCore.Loc
end
