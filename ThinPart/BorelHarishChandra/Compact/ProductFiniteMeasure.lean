/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/ProductFiniteMeasure.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/ProductFiniteMeasure.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.InvariantMeasureCoordinates
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Product Finite Measure -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Compact.ProductFiniteMeasure.Construction

noncomputable section

/-! A finite-measure set in the noncompact coordinate has finite
measure after multiplication by the full compact coordinate. -/

open scoped Pointwise NNReal ENNReal
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set

theorem compact_product_image_measure_lt_top
    {A P G : Type*} [Group A] [Group P] [Group G]
    [MeasurableSpace A] [MeasurableSpace P] [MeasurableSpace G] [MeasurableInv P]
    (α : A →* G) (β : P →* G) (e : A × P ≃ᵐ G)
    (he : ∀ x : A × P, e x = α x.1 * (β x.2)⁻¹)
    (μ : Measure G) (νA : Measure A) [IsFiniteMeasure νA] (νP : Measure P) [SFinite νP]
    (c : ℝ≥0) (hmap : μ.map e.symm = c • νA.prod νP)
    (S : Set P) (hS : νP.inv S < ⊤) : μ (Set.range α * (β '' S)) < ⊤ := by
  have himage : e '' (Set.univ ×ˢ S⁻¹) = Set.range α * (β '' S) := by
    ext g
    constructor
    · rintro ⟨⟨a, p⟩, ⟨_, hp⟩, rfl⟩
      refine ⟨α a, ⟨a, rfl⟩, β p⁻¹, ⟨p⁻¹, hp, rfl⟩, ?_⟩
      rw [he, map_inv]
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨(a, p⁻¹), ⟨Set.mem_univ _, ?_⟩, ?_⟩
      · change p⁻¹⁻¹ ∈ S
        simpa only [inv_inv] using hp
      · rw [he, map_inv, inv_inv]
  have hm : μ (Set.range α * (β '' S)) = (c : ℝ≥0∞) * (νA Set.univ * νP.inv S) := by
    calc
      μ (Set.range α * (β '' S)) = (μ.map e.symm) (Set.univ ×ˢ S⁻¹) := by
        have hpre : e.symm ⁻¹' (Set.univ ×ˢ S⁻¹) = e '' (Set.univ ×ˢ S⁻¹) :=
          (e.toEquiv.image_eq_preimage_symm _).symm
        rw [e.symm.map_apply, hpre, himage]
      _ = (c : ℝ≥0∞) * (νA Set.univ * νP.inv S) := by
        rw [hmap, Measure.smul_apply, Measure.prod_prod, Measure.inv_apply]
        rfl
  rw [hm]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top (measure_lt_top νA Set.univ) hS)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Compact.ProductFiniteMeasure.Construction
