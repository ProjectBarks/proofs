/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ExponentialLinearCharacter.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ExponentialLinearCharacter.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import ThinPart.BorelHarishChandra.MultiplicativeMeasurableSpace

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Exponential Linear Character -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.ExponentialLinearCharacter.Construction

noncomputable section

/-! A real linear functional exponentiates to a positive measurable
character of its additive group, written multiplicatively. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped ENNReal

def exponentialLinearCharacter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) : Multiplicative E →* ℝ≥0∞ where
  toFun x := ENNReal.ofReal (Real.exp (f x.toAdd))
  map_one' := by simp
  map_mul' x y := by
    change ENNReal.ofReal (Real.exp (f (x.toAdd + y.toAdd))) = _
    rw [map_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem exponentialLinearCharacter_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] ℝ) : Continuous (exponentialLinearCharacter f) :=
  ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp f.continuous_of_finiteDimensional)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.ExponentialLinearCharacter.Construction
