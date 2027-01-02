/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/RightInvariantMeasureCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/RightInvariantMeasureCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Right Invariant Measure Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.RightInvariantMeasureCoordinates.Construction

noncomputable section

/-! Coordinate transformations that preserve a source measure and
represent right translations give a right-invariant image measure. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem isMulRightInvariant_map_of_coordinates
    {X G : Type*} [MeasurableSpace X] [Group G] [MeasurableSpace G] [MeasurableMul G]
    (e : X ≃ᵐ G) (μ : Measure X) (τ : G → X → X)
    (hτ : ∀ g, MeasurePreserving (τ g) μ μ)
    (he : ∀ g x, e (τ g x) = e x * g) : IsMulRightInvariant (μ.map e) := by
  constructor
  intro g
  have hcomp : (· * g) ∘ e = e ∘ τ g := funext (fun x => (he g x).symm)
  rw [Measure.map_map (measurable_mul_const g) e.measurable, hcomp,
    ← Measure.map_map e.measurable (hτ g).measurable, (hτ g).map_eq]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.RightInvariantMeasureCoordinates.Construction
