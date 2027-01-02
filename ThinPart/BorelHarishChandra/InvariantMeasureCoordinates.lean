/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/InvariantMeasureCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/InvariantMeasureCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Invariant Measure Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.InvariantMeasureCoordinates.Construction

noncomputable section

/-! Transporting invariant measure through equivariant measurable
coordinates gives left-invariant measure on the coordinate group. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem isMulLeftInvariant_map_inverse_of_equivariant
    {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H] [MeasurableSpace X]
    (e : H ≃ᵐ X) (μ : Measure X) (τ : H → X → X)
    (hτ : ∀ h, MeasurePreserving (τ h) μ μ)
    (he : ∀ h x, e (h * x) = τ h (e x)) : IsMulLeftInvariant (μ.map e.symm) := by
  constructor
  intro h
  have hinv : (h * ·) ∘ e.symm = e.symm ∘ τ h := by
    funext x
    apply e.injective
    rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply, he, e.apply_symm_apply]
  rw [Measure.map_map (measurable_const_mul h) e.symm.measurable, hinv,
    ← Measure.map_map e.symm.measurable (hτ h).measurable, (hτ h).map_eq]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.InvariantMeasureCoordinates.Construction
