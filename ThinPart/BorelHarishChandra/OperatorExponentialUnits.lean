/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorExponentialUnits.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorExponentialUnits.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Weight.RaisingExponential

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Operator Exponential Units -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorExponentialUnits.Construction

noncomputable section

/-! The continuous operator exponential as a unit, with its inverse
and multiplication formulas. -/

open NormedSpace

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

def operatorExpUnit (X : L →L[ℝ] L) : (L →L[ℝ] L)ˣ := (Bracket.ExponentialEquiv.Construction.continuousLinearMapExpEquiv X).toUnit

theorem operatorExpUnit_val (X : L →L[ℝ] L) : (operatorExpUnit X : L →L[ℝ] L) = exp X := rfl

theorem operatorExpUnit_inv_val (X : L →L[ℝ] L) : (↑(operatorExpUnit X)⁻¹ : L →L[ℝ] L) = exp (-X) := rfl

theorem operatorExpUnit_zero : operatorExpUnit (0 : L →L[ℝ] L) = 1 := by
  apply Units.ext
  exact exp_zero

theorem operatorExpUnit_neg (X : L →L[ℝ] L) : operatorExpUnit (-X) = (operatorExpUnit X)⁻¹ := by
  apply Units.ext
  rfl

theorem operatorExpUnit_add (X Y : L →L[ℝ] L) (hXY : Commute X Y) :
    operatorExpUnit (X + Y) = operatorExpUnit X * operatorExpUnit Y := by
  let : NormedAlgebra ℚ (L →L[ℝ] L) := NormedAlgebra.restrictScalars ℚ ℝ (L →L[ℝ] L)
  apply Units.ext
  exact exp_add_of_commute hXY

theorem operatorExpUnit_continuous : Continuous (operatorExpUnit (L := L)) := by
  let : NormedAlgebra ℚ (L →L[ℝ] L) := NormedAlgebra.restrictScalars ℚ ℝ (L →L[ℝ] L)
  apply Units.continuous_iff.mpr
  change Continuous (fun X : L →L[ℝ] L => exp X) ∧ Continuous (fun X : L →L[ℝ] L => exp (-X))
  exact ⟨exp_continuous, exp_continuous.comp continuous_neg⟩

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorExponentialUnits.Construction
