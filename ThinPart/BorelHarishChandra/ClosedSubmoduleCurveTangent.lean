/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ClosedSubmoduleCurveTangent.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ClosedSubmoduleCurveTangent.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Closed Submodule Curve Tangent -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.ClosedSubmoduleCurveTangent.Construction

noncomputable section

/-! Tangent vectors to curves lying in an affine translate of a closed
linear subspace belong to that subspace. -/

open scoped _root_.Topology
open Filter

theorem closed_submodule_curve_tangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Submodule ℝ E) (hP : IsClosed (P : Set E))
    (f : ℝ → E) (v : E) (a : ℝ) (hf : HasDerivAt f v a)
    (hmem : ∀ t, f t - f a ∈ P) : v ∈ P := by
  apply hP.mem_of_tendsto hf.tendsto_slope_zero
  exact Eventually.of_forall (fun t => P.smul_mem t⁻¹ (hmem (a + t)))

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.ClosedSubmoduleCurveTangent.Construction
