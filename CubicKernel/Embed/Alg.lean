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

public import CubicKernel.Base
public import CubicKernel.Embed.Coc
public import CubicKernel.Algebra.Basic

@[expose] public section

/-! # The cocycle of a cubic division algebra over `ℚ` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.EM

open TauCeti TensorProduct Polynomial

noncomputable section

/-! ## Generic facts -/

section Gen

variable {K A E L : Type} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A]

theorem split_of_triv [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Field L] [Algebra K L] [Algebra L E] [IsScalarTower K L E]
    (Φ : E ⊗[K] A ≃ₐ[E] Mat E)
    (h : (1 : TwoCocycle L E).Cohomologous ((cocycleOfSplitting Φ).restrict L)) :
    TauCeti.Algebra.IsSplittingField K A L := by
  have := FiniteDimensional.right K L E
  have := IsGalois.tower_top_of_isGalois K L E
  rw [← BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField, MonoidHom.mem_ker,
    ← BrauerGroup.crossedProductClass_cocycleOfSplitting Φ,
    BrauerGroup.baseChange_crossedProductClass]
  exact BrauerGroup.crossedProductClass_eq_one_iff.2 h

theorem split_up {M : Type} [Field L] [Algebra K L] [Field M] [Algebra K M] (ι : L →ₐ[K] M)
    (h : TauCeti.Algebra.IsSplittingField K A L) : TauCeti.Algebra.IsSplittingField K A M :=
  let _ : Algebra L M := ι.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algHom ι
  TauCeti.Algebra.IsSplittingField.of_isScalarTower K A L h M

variable (K A) in
/-- A finite Galois splitting field containing a given finite separable extension. -/
theorem exists_galois [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ E : IntermediateField K (SeparableClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      TauCeti.Algebra.IsSplittingField K A E ∧ Nonempty (L →ₐ[K] E) := by
  obtain ⟨E₀, _, _, h₀⟩ := TauCeti.Algebra.exists_finiteGalois_splittingField K A
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have : FiniteDimensional K σ.fieldRange := σ.toLinearMap.finiteDimensional_range
  let E := E₀ ⊔ IntermediateField.normalClosure K σ.fieldRange (SeparableClosure K)
  have : IsGalois K E := IsGalois.mk
  have hL : σ.fieldRange ≤ E := σ.fieldRange.le_normalClosure.trans le_sup_right
  exact ⟨E, inferInstance, inferInstance,
    split_up (IntermediateField.inclusion (le_sup_left : E₀ ≤ E)) h₀,
    ⟨(IntermediateField.inclusion hL).comp σ.equivFieldRange.toAlgHom⟩⟩

end Gen

/-! ## Over `ℚ` -/

variable {D : Type} [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
  [FiniteDimensional ℚ D]

theorem nonempty_mat (hD : Module.finrank ℚ D = 9) {L : Type} [Field L] [Algebra ℚ L]
    (h : TauCeti.Algebra.IsSplittingField ℚ D L) : Nonempty (L ⊗[ℚ] D ≃ₐ[L] Mat L) := by
  have := h.nonempty_algEquiv_matrix_deg
  rwa [TauCeti.Algebra.deg_eq_of_finrank_eq_sq (n := 3) hD] at this

/-- Postcompose with a ring homomorphism. -/
def push {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (f : K →+* L)
    (φ : D →ₐ[ℚ] Mat K) : D →ₐ[ℚ] Mat L :=
  (f.mapMatrix.comp φ.toRingHom).toRatAlgHom

theorem push_apply {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (f : K →+* L)
    (φ : D →ₐ[ℚ] Mat K) (a : D) : push f φ a = (φ a).map f := rfl

theorem exists_scalar (hD : Module.finrank ℚ D = 9) {M : Type} [Field M] [Algebra ℚ M]
    (ψ : D →ₐ[ℚ] Mat M) (z : Mat M) (hz : ∀ a, ψ a * z = z * ψ a) : ∃ s : M, z = s • 1 := by
  have key : ∀ t : M ⊗[ℚ] D, CubicKernel.Arith.extendHom ψ t * z = z * CubicKernel.Arith.extendHom ψ t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul k a => rw [CubicKernel.Arith.extendHom_tmul, smul_mul_assoc, mul_smul_comm, hz]
    | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  obtain ⟨s, hs⟩ := Matrix.mem_range_scalar_of_commute_single (M := z) fun i j _ ↦ by
    obtain ⟨t, ht⟩ := (CubicKernel.Arith.extendHom_bijective hD ψ).2 (Matrix.single i j 1)
    rw [← ht]; exact key t
  exact ⟨s, by rw [← hs, smul_one_eq]⟩

theorem dies (hD : Module.finrank ℚ D = 9) {E F : Type} [Field E] [Algebra ℚ E] [Field F]
    [Algebra ℚ F] (Φ : E ⊗[ℚ] D ≃ₐ[E] Mat E) (ψ : D →ₐ[ℚ] Mat F) :
    Dies (cocycleOfSplitting Φ) F := by
  intro M _ _ ι r hr
  let _ : Algebra ℚ M := ((algebraMap F M).comp (algebraMap ℚ F)).toAlgebra
  let φ' := push ι (CubicKernel.Arith.restrictHom Φ)
  let ψ' := push (algebraMap F M) ψ
  obtain ⟨u, hu⟩ := CubicKernel.Arith.exists_conj ψ' φ'
  refine dies_of Φ ι r hr ψ u u.isUnit (fun a ↦ ?_) fun w hw ↦ ?_
  · change φ' a * u = u * ψ' a
    rw [hu, Units.inv_mul_cancel_right]
  · obtain ⟨s, hs⟩ := exists_scalar hD ψ' (((u⁻¹ : (Mat M)ˣ) : Mat M) * w) fun a ↦ by
      have h1 : φ' a * w = w * ψ' a := hw a
      rw [hu] at h1
      rw [mul_assoc, ← h1]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    exact ⟨s, by rw [← mul_one (u : Mat M), ← mul_smul_comm, ← hs, Units.mul_inv_cancel_left]⟩

/-- A root of `p` in a cubic splitting field gives a root in `D`. -/
theorem exists_root (hD : Module.finrank ℚ D = 9) {L : Type} [Field L] [Algebra ℚ L]
    (hL : Module.finrank ℚ L = 3) (ψ : D →ₐ[ℚ] Mat L) {p : ℚ[X]} {θ : L}
    (hθ : aeval θ p = 0) : ∃ x : D, aeval x p = 0 := by
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
  let e : Fin 3 → L := Pi.single 0 1
  let ev : D →ₗ[ℚ] (Fin 3 → L) :=
    { toFun := fun x ↦ (ψ x).mulVec e
      map_add' := fun x y ↦ by rw [map_add, Matrix.add_mulVec]
      map_smul' := fun q x ↦ by
        rw [map_smul, ← algebraMap_smul L q (ψ x), Matrix.smul_mulVec, algebraMap_smul]; rfl

 }
  have hev : ∀ x, ev x = (ψ x).mulVec e := fun _ ↦ rfl
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h0
    have : (ψ (x⁻¹ * x)).mulVec e = 0 := by
      rw [map_mul, ← Matrix.mulVec_mulVec, ← hev, hx, Matrix.mulVec_zero]
    rw [inv_mul_cancel₀ h0, map_one, Matrix.one_mulVec] at this
    simpa [e] using congrFun this 0
  have hsurj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hD, Module.finrank_pi_fintype]; simp [hL])).1 hinj
  obtain ⟨y, hy⟩ := hsurj (θ • e)
  have hpow : ∀ n : ℕ, ev (y ^ n) = θ ^ n • e := by
    intro n
    induction n with
    | zero => rw [hev, pow_zero, pow_zero, map_one, Matrix.one_mulVec, one_smul]
    | succ n ih =>
      rw [pow_succ', hev, map_mul, ← Matrix.mulVec_mulVec, ← hev, ih, Matrix.mulVec_smul, ← hev,
        hy, smul_smul, ← pow_succ]
  have hall : ∀ q : ℚ[X], ev (aeval y q) = aeval θ q • e := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_smul]
    | monomial n a => rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, map_smul, hpow,
        ← Algebra.smul_def, smul_assoc]
  exact ⟨y, hinj (by rw [hall, hθ, zero_smul, map_zero])⟩

end

end CubicKernel.Layers.EM
