/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/HaarFromHomeomorphicCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/HaarFromHomeomorphicCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.InvariantMeasureCoordinates
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Haar From Homeomorphic Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.HaarFromHomeomorphicCoordinates.Construction

noncomputable section

/-! A homeomorphic coordinate chart carrying a measure finite on
compact sets, positive on open sets, and invariant under translations
pushes that measure to Haar measure on the group. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem isHaarMeasure_of_homeomorphic_coordinates
    {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (e : X ≃ₜ G) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [IsOpenPosMeasure μ]
    (τ : G → X → X) (hτ : ∀ g, MeasurePreserving (τ g) μ μ)
    (he : ∀ g x, e (τ g x) = g * e x) : IsHaarMeasure (μ.map e) := by
  have hleft : IsMulLeftInvariant (μ.map e) := by
    apply InvariantMeasureCoordinates.Construction.isMulLeftInvariant_map_inverse_of_equivariant e.symm.toMeasurableEquiv μ τ hτ
    intro g h
    apply e.injective
    change e (e.symm (g * h)) = e (τ g (e.symm h))
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hpos : IsOpenPosMeasure (μ.map e) := e.continuous.isOpenPosMeasure_map e.surjective
  refine
    { toIsMulLeftInvariant := hleft
      toIsOpenPosMeasure := hpos
      lt_top_of_isCompact := ?_ }
  intro K hK
  have hmap : (μ.map e) K = μ (e ⁻¹' K) := e.toMeasurableEquiv.map_apply K
  rw [hmap]
  have hpre : e ⁻¹' K = e.symm '' K := (e.toEquiv.symm.image_eq_preimage_symm K).symm
  rw [hpre]
  exact (hK.image e.symm.continuous).measure_lt_top

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.HaarFromHomeomorphicCoordinates.Construction
