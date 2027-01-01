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
public import DegreeSixKernel.KernelCore.MN.Core
public import DegreeSixKernel.KernelCore.MN.Adjust
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Composita with a cyclic extension -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.MN

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Polynomial IntermediateField TauCeti.ClassFieldTheory
open TauCeti.IntermediateField
open scoped Pointwise AdicCompletionExtension

noncomputable section
theorem exists_root {F A : Type} [Field F] [Field A] [Algebra F A] {f : F[X]}
    (hs : (f.map (algebraMap F A)).Splits) (hd : f.natDegree ≠ 0) : ∃ x : A, aeval x f = 0 := by
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
    rw [degree_map]; exact fun h ↦ hd (natDegree_eq_of_degree_eq_some h))
  exact ⟨x, by rwa [aeval_def, eval₂_eq_eval_map]⟩

theorem map_map_alg {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L]
    [Algebra F L] [IsScalarTower F K L] (f : F[X]) :
    (f.map (algebraMap F K)).map (algebraMap K L) = f.map (algebraMap F L) := by
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

section Comp

variable (F K L E : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [Field L] [NumberField L] [Algebra F L] [Field E] [NumberField E] [Algebra F E]
  [Algebra K E] [Algebra L E] [IsScalarTower F K E] [IsScalarTower F L E]

/-- `E` is generated over `L` by the image of `K`. -/
def Gen : Prop := adjoin L (Set.range (algebraMap K E)) = ⊤

/-- Restriction `Gal(E/L) → Gal(K/F)`. -/
abbrev restr [Normal F K] : (E ≃ₐ[L] E) →* (K ≃ₐ[F] K) := restrictRestrictAlgEquivMapHom F K L E

variable {F K L E}

theorem restr_comm [Normal F K] (σ : E ≃ₐ[L] E) (x : K) :
    algebraMap K E (restr F K L E σ x) = σ (algebraMap K E x) :=
  AlgEquiv.restrictNormal_commutes (MulSemiringAction.toAlgAut (E ≃ₐ[L] E) F E σ) K x

theorem Gen.restr_inj [Normal F K] (h : Gen K L E) : Function.Injective (restr F K L E) := by
  refine (injective_iff_map_eq_one _).2 fun σ hσ ↦ algEquiv_eq_one_of_adjoin_eq_top h ?_
  rintro _ ⟨x, rfl⟩
  rw [← restr_comm (F := F), hσ]; rfl

theorem Gen.isGalois (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [Algebra F E] [IsScalarTower F K E] [IsScalarTower F L E] [IsGalois F K] (h : Gen K L E) :
    IsGalois L E := by
  obtain ⟨p, hp, hs⟩ := IsGalois.is_separable_splitting_field F K
  have hsp : (p.map (algebraMap F K)).Splits := IsSplittingField.splits K p
  have : (p.map (algebraMap F L)).IsSplittingField L E := by
    rw [isSplittingField_iff_intermediateField, map_map_alg]
    refine ⟨hsp.of_isScalarTower E, ?_⟩
    have h' : (p.map (algebraMap F L)).rootSet E = p.rootSet E := by simp
    rw [h', ← top_le_iff, ← h, adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ adjoin F (p.rootSet K) :=
      (isSplittingField_iff_intermediateField.1 hs).2 ▸ mem_top
    have : algebraMap K E x ∈ (adjoin F (p.rootSet K)).map (IsScalarTower.toAlgHom F K E) :=
      ⟨x, hx, rfl⟩
    rw [adjoin_map, hsp.image_rootSet] at this
    exact (adjoin_le_iff (F := F) (T := (adjoin L (p.rootSet E)).restrictScalars F)).2
      (subset_adjoin L _) this
  exact IsGalois.of_separable_splitting_field (F := L) (E := E) (p := p.map (algebraMap F L)) hp.map

theorem Gen.isCyclic (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [Algebra F E] [IsScalarTower F K E] [IsScalarTower F L E] [IsGalois F K]
    [IsCyclic (K ≃ₐ[F] K)] (h : Gen K L E) : IsCyclic (E ≃ₐ[L] E) :=
  isCyclic_of_injective _ (h.restr_inj (F := F))

theorem Gen.dvd (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [Algebra F E] [IsScalarTower F K E] [IsScalarTower F L E] [IsGalois F K] (h : Gen K L E) :
    Module.finrank L E ∣ Module.finrank F K := by
  have := h.isGalois F
  rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_dvd_of_injective _ (h.restr_inj (F := F))

/-- An element of `K` fixed by the image of restriction comes from `L`. -/
theorem exists_of_fixed [Normal F K] [IsGalois L E] {x : K}
    (hx : ∀ σ : E ≃ₐ[L] E, restr F K L E σ x = x) :
    ∃ y : L, algebraMap L E y = algebraMap K E x :=
  (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ by rw [← restr_comm (F := F), hx]

end Comp

/-- Existence of a compositum of `K` and `L` over `F`. -/
theorem with_comp (F K L : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] [Field L] [NumberField L] [Algebra F L] {P : Prop}
    (H : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra K E] [Algebra L E]
      [IsScalarTower F K E] [IsScalarTower F L E], Gen K L E → P) : P := by
  obtain ⟨p, hp, hs⟩ := IsGalois.is_separable_splitting_field F K
  have hsp : (p.map (algebraMap F K)).Splits := IsSplittingField.splits K p
  let E := (p.map (algebraMap F L)).SplittingField
  have hE : (p.map (algebraMap F E)).Splits :=
    map_map_alg (K := L) (L := E) p ▸ SplittingField.splits (p.map (algebraMap F L))
  let ι : K →ₐ[F] E := IsSplittingField.lift K p hE
  let _ : Algebra K E := ι.toRingHom.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  refine H E ?_
  have h' : (p.map (algebraMap F L)).rootSet E = p.rootSet E := by simp
  have htop := (isSplittingField_iff_intermediateField.1
    (inferInstance : (p.map (algebraMap F L)).IsSplittingField L E)).2
  rw [h', ← hsp.image_rootSet ι] at htop
  exact top_le_iff.1 (htop ▸ adjoin.mono _ _ _ (Set.image_subset_range _ _))

end
end KernelCore.MN
end
