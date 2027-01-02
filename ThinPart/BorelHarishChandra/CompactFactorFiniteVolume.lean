/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/CompactFactorFiniteVolume.lean, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/CompactFactorFiniteVolume.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.SubgroupRelativeEquiv
public import ThinPart.BorelHarishChandra.Compact.ProductHaarCoordinates
public import ThinPart.BorelHarishChandra.Compact.ProductFiniteMeasure

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Compact Factor Finite Volume -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.CompactFactorFiniteVolume.Construction

noncomputable section

/-! Finite right Haar volume survives multiplication by a compact
factor inside a closed ambient subgroup. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Pointwise

theorem relative_compact_factor_inverseHaar_lt_top
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (H K P : Subgroup G) (hH : IsClosed (H : Set G))
    (hK : IsCompact (K : Set G)) (hP : IsClosed (P : Set G))
    (hKH : K ≤ H) (hPH : P ≤ H) (hKP : K ⊓ P = ⊥)
    (hcover : ∀ g ∈ H, ∃ k ∈ K, ∃ p ∈ P, k * p = g)
    (μ : Measure H) [IsHaarMeasure μ] (ν : Measure P) [IsHaarMeasure ν]
    (S : Set P) (hS : ν.inv S < ⊤) :
    μ.inv (Set.range (Subgroup.inclusion hKH) * (Subgroup.inclusion hPH '' S)) < ⊤ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace P := hP.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H := hH.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : SecondCountableTopology K := hK.isClosed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : SecondCountableTopology P := hP.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let f : (K.comap H.subtype) × (P.comap H.subtype) → H := fun x => x.1.val * x.2.val
  let e₀ := (RelativeSubgroupProductCoordinates.Construction.relative_compact_closed_product_isHomeomorph H K P hH hK hP hKH hPH hKP hcover).homeomorph f
  let e₁ : K × P ≃ₜ H :=
    ((SubgroupRelativeEquiv.Construction.subgroupRelativeEquiv H K hKH).toHomeomorph.prodCongr
      (SubgroupRelativeEquiv.Construction.subgroupRelativeEquiv H P hPH).toHomeomorph).trans e₀
  let e : K × P ≃ₜ H := ((Homeomorph.refl K).prodCongr (Homeomorph.inv P)).trans e₁
  have he : ∀ x : K × P,
      e x = Subgroup.inclusion hKH x.1 * (Subgroup.inclusion hPH x.2)⁻¹ := fun _ => rfl
  have hα : Continuous (Subgroup.inclusion hKH) := continuous_subtype_val.subtype_mk _
  let νK := haar (G := K)
  obtain ⟨c, hc⟩ := Compact.ProductHaarCoordinates.Construction.inverseHaar_compact_product_coordinates (Subgroup.inclusion hKH)
    (Subgroup.inclusion hPH) hα e he μ νK ν
  exact Compact.ProductFiniteMeasure.Construction.compact_product_image_measure_lt_top (Subgroup.inclusion hKH) (Subgroup.inclusion hPH)
    e.toMeasurableEquiv he μ.inv νK ν c hc S hS

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.CompactFactorFiniteVolume.Construction
