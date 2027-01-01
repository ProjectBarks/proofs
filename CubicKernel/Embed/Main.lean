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
public import CubicKernel.Embed.Alg
public import CubicKernel.Embed.Glob

@[expose] public section

/-! # Embedding a cubic field in a cubic division algebra -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.EM

open TauCeti TauCeti.ClassFieldTheory NumberField IsDedekindDomain Polynomial TensorProduct

noncomputable section

/-- The Hasse principle for Brauer classes. -/
def Hasse : Prop := ∀ (L : Type) [Field L] [NumberField L] (x : Br L), brLocalization L x = 0 → x = 0

section Gen

variable {K A E L : Type} [Field K] [NumberField K] [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A] [Field E] [Algebra K E] [FiniteDimensional K E]
  [IsGalois K E] [Field L] [NumberField L] [Algebra K L]

theorem split_of_loc (hH : Hasse) (Φ : E ⊗[K] A ≃ₐ[E] Mat E) (ι : L →ₐ[K] E) {a b c : ℤ}
    {θ : L} (hθ : ev a b c θ = 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), Dies (cocycleOfSplitting Φ) (v.adicCompletion K) ∨
      ∀ z : v.adicCompletion K, ev a b c z ≠ 0) :
    TauCeti.Algebra.IsSplittingField K A L := by
  have : NumberField E := .of_module_finite K E
  let _ : Algebra L E := ι.toRingHom.toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algHom ι
  refine split_of_triv Φ (restrict_triv L _ (hH L _ (loc_bc_eq_zero _ (br_cube _ (cube_triv Φ))
    hθ fun v ↦ (h v).imp_left (baseChange_br_loc _ v))))

variable (K A) in
theorem exists_split (hH : Hasse) {a b c : ℤ} (hirr : ∀ z : K, ev a b c z ≠ 0)
    (h : ∀ (E : Type) [Field E] [Algebra K E] (Φ : E ⊗[K] A ≃ₐ[E] Mat E)
      (v : HeightOneSpectrum (𝓞 K)), Dies (cocycleOfSplitting Φ) (v.adicCompletion K) ∨
      ∀ z : v.adicCompletion K, ev a b c z ≠ 0)
    (hmat : ∀ (E : Type) [Field E] [Algebra K E], TauCeti.Algebra.IsSplittingField K A E →
      Nonempty (E ⊗[K] A ≃ₐ[E] Mat E)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (θ : L), Module.finrank K L = 3 ∧
      ev a b c θ = 0 ∧ TauCeti.Algebra.IsSplittingField K A L := by
  have : Fact (Irreducible (pol a b c : K[X])) := ⟨pol_irr hirr⟩
  let L := AdjoinRoot (pol a b c : K[X])
  have hL : Module.finrank K L = 3 := by
    rw [(AdjoinRoot.powerBasis (pol_monic a b c).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      pol_natDegree]
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have : NumberField L := .of_module_finite K L
  have hθ : ev a b c (AdjoinRoot.root (pol a b c : K[X])) = 0 := by
    rw [← aeval_pol a b c (R := K), AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨E, _, _, hE, ⟨ι⟩⟩ := exists_galois K A (L := L)
  obtain ⟨Φ⟩ := hmat E hE
  exact ⟨L, inferInstance, inferInstance, _, hL, hθ, split_of_loc hH Φ ι hθ (h E Φ)⟩

end Gen

variable {D : Type} [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
  [FiniteDimensional ℚ D]

theorem exists_root_of_loc (hH : Hasse) (hD : Module.finrank ℚ D = 9) {a b c : ℤ}
    (hirr : ∀ z : ℚ, ev a b c z ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ), Nonempty (D →ₐ[ℚ] Mat (v.adicCompletion ℚ)) ∨
      ∀ z : v.adicCompletion ℚ, ev a b c z ≠ 0) : ∃ x : D, ev a b c x = 0 := by
  obtain ⟨L, _, _, θ, hL, hθ, hs⟩ := exists_split ℚ D hH hirr
    (fun E _ _ Φ v ↦ (h v).imp_left fun ⟨ψ⟩ ↦ dies hD Φ ψ) fun E _ _ ↦ nonempty_mat hD
  obtain ⟨ψ⟩ := nonempty_mat hD hs
  obtain ⟨x, hx⟩ := exists_root hD hL (CubicKernel.Arith.restrictHom ψ) ((aeval_pol a b c θ).trans hθ)
  exact ⟨x, (aeval_pol a b c _).symm.trans hx⟩

end

end CubicKernel.Layers.EM
