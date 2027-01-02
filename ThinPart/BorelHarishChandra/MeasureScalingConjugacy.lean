/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/MeasureScalingConjugacy.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/MeasureScalingConjugacy.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Measure.Map

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Measure Scaling Conjugacy -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.MeasureScalingConjugacy.Construction

noncomputable section

/-! Measure scaling transfers through a measurable conjugacy. -/

open _root_.MeasureTheory
open scoped ENNReal

theorem measure_scaling_of_semiconjugacy
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (e : X → Y) (he : Measurable e)
    (f : X → X) (hf : Measurable f) (g : Y → Y) (hg : Measurable g)
    (hcomp : ∀ x, g (e x) = e (f x)) (c : ℝ≥0∞) (hscale : μ.map f = c • μ) :
    (μ.map e).map g = c • μ.map e := by
  rw [Measure.map_map hg he, show g ∘ e = e ∘ f from funext hcomp,
    ← Measure.map_map he hf, hscale, Measure.map_smul _ he.aemeasurable]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.MeasureScalingConjugacy.Construction
