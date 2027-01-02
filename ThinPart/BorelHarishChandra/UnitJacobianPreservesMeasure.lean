/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UnitJacobianPreservesMeasure.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UnitJacobianPreservesMeasure.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Unit Jacobian Preserves Measure -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.UnitJacobianPreservesMeasure.Construction

noncomputable section

/-! A differentiable homeomorphism with determinant-one derivative
preserves additive Haar measure. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem measurePreserving_homeomorph_of_det_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₜ E) (μ : Measure E) [IsAddHaarMeasure μ]
    (D : E → E →L[ℝ] E) (hD : ∀ x, HasFDerivAt e (D x) x)
    (hdet : ∀ x, (D x).toLinearMap.det = 1) : MeasurePreserving e μ μ := by
  refine ⟨e.continuous.measurable, ?_⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar μ
    (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (hD x).hasFDerivWithinAt) e.injective.injOn
  simpa only [Measure.restrict_univ, hdet, abs_one, ENNReal.ofReal_one,
    withDensity_const, one_smul, Set.image_univ, e.surjective.range_eq] using h

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.UnitJacobianPreservesMeasure.Construction
