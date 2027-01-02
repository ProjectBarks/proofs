/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/QuadraticBilinearRemainder.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/QuadraticBilinearRemainder.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Quadratic Bilinear Remainder -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.QuadraticBilinearRemainder.Construction

noncomputable section

/-! The linearized equation at a zero of a continuous quadratic map
is bounded by the quadratic remainder at every nearby zero. -/

theorem bilinear_quadratic_linearization_eq_neg
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : V →L[ℝ] V →L[ℝ] F) (b x : V) (hb : Q b b = 0) (hx : Q (b + x) (b + x) = 0) :
    Q b x + Q x b = -Q x x := by
  simp only [map_add, add_apply, hb, zero_add] at hx
  apply eq_neg_iff_add_eq_zero.mpr
  convert hx using 1
  abel

theorem bilinear_quadratic_linearization_norm_bound
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : V →L[ℝ] V →L[ℝ] F) (b x : V) (hb : Q b b = 0) (hx : Q (b + x) (b + x) = 0) :
    ‖Q b x + Q x b‖ ≤ ‖Q‖ * ‖x‖ ^ 2 := by
  rw [bilinear_quadratic_linearization_eq_neg Q b x hb hx, norm_neg]
  convert ContinuousLinearMap.le_opNorm₂ Q x x using 1
  ring

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.QuadraticBilinearRemainder.Construction
