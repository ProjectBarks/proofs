/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ContinuousOperatorExponentialDeterminant.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ContinuousOperatorExponentialDeterminant.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bracket.ExponentialEquiv
public import Mathlib
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Continuous Operator Exponential Determinant -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.ContinuousOperatorExponentialDeterminant.Construction

noncomputable section

/-! The determinant of a finite-dimensional real operator exponential
is the exponential of its trace. -/

open scoped Classical _root_.Matrix.Norms.Operator
open NormedSpace

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

def continuousEndMatrix {m : ℕ} (b : Module.Basis (Fin m) ℝ L) :
    (L →L[ℝ] L) →ₐ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun A := LinearMap.toMatrix b b A.toLinearMap
  map_zero' := by simp
  map_one' := by simp
  map_add' A C := by simp
  map_mul' A C := by
    change LinearMap.toMatrix b b (A.toLinearMap.comp C.toLinearMap) = _
    exact LinearMap.toMatrix_comp b b b A.toLinearMap C.toLinearMap
  commutes' c := by
    change LinearMap.toMatrix b b (c • LinearMap.id) = algebraMap ℝ _ c
    simp [Algebra.algebraMap_eq_smul_one]

theorem continuousEndMatrix_continuous {m : ℕ} (b : Module.Basis (Fin m) ℝ L) :
    Continuous (continuousEndMatrix b) :=
  (continuousEndMatrix b).toLinearMap.continuous_of_finiteDimensional

theorem continuousOperator_exp_det (A : L →L[ℝ] L) :
    LinearMap.det (exp A).toLinearMap = exp (LinearMap.trace ℝ L A.toLinearMap) := by
  let : CompleteSpace L := FiniteDimensional.complete ℝ L
  let : NormedAlgebra ℚ (L →L[ℝ] L) := NormedAlgebra.restrictScalars ℚ ℝ (L →L[ℝ] L)
  let b := Module.finBasis ℝ L
  have he := NormedSpace.map_exp (continuousEndMatrix b) (continuousEndMatrix_continuous b) A
  have hd := congrArg Matrix.det he
  change (LinearMap.toMatrix b b (exp A).toLinearMap).det =
    (exp (LinearMap.toMatrix b b A.toLinearMap)).det at hd
  rw [LinearMap.det_toMatrix, Matrix.det_exp, ← LinearMap.trace_eq_matrix_trace] at hd
  exact hd

theorem continuousOperator_exp_det_one_of_trace_zero (A : L →L[ℝ] L)
    (hA : LinearMap.trace ℝ L A.toLinearMap = 0) : LinearMap.det (exp A).toLinearMap = 1 := by
  rw [continuousOperator_exp_det, hA, exp_zero]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.ContinuousOperatorExponentialDeterminant.Construction
