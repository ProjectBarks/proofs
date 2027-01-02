/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/ContinuousDensity.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/ContinuousDensity.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Continuous Density -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Positive.ContinuousDensity.Construction

noncomputable section

/-! A continuous strictly positive real density preserves local
finiteness and positivity on open sets. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped ENNReal

theorem isOpenPosMeasure_withDensity_positive
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsOpenPosMeasure μ] (f : X → ℝ≥0∞)
    (hf : Measurable f) (hpos : ∀ x, f x ≠ 0) : IsOpenPosMeasure (μ.withDensity f) := by
  constructor
  intro U hU hUn hz
  have hz' := (withDensity_apply_eq_zero hf).mp hz
  apply hU.measure_ne_zero μ hUn
  have hset : {x | f x ≠ 0} = Set.univ := Set.eq_univ_of_forall hpos
  rwa [hset, Set.univ_inter] at hz'

theorem continuous_positive_density_finite_on_compacts
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] (f : X → ℝ) (hf : Continuous f) :
    IsFiniteMeasureOnCompacts (μ.withDensity (fun x => ENNReal.ofReal (f x))) := by
  let := IsLocallyFiniteMeasure.withDensity_ofReal (μ := μ) hf
  infer_instance

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Positive.ContinuousDensity.Construction
