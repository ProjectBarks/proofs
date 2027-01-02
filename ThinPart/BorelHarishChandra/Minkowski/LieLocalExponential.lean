/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Minkowski/LieLocalExponential.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Minkowski/LieLocalExponential.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bilinear.StabilizerLocalImage
public import ThinPart.BorelHarishChandra.Bilinear.DerivationExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Lie Local Exponential -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Minkowski.LieLocalExponential.Construction

noncomputable section

/-! Every sufficiently small real Minkowski Lie automorphism is the
exponential of an intrinsic adjoint operator. -/

open scoped Classical _root_.NumberField _root_.Matrix.Norms.Elementwise _root_.Topology
open NormedSpace Filter

theorem hasStrictFDerivAt_exp_linear_zero
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (a : E →L[ℝ] A) :
    HasStrictFDerivAt (fun x => exp (a x)) a 0 := by
  have he : HasStrictFDerivAt exp (1 : A →L[ℝ] A) (a 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using
    (HasStrictFDerivAt.comp (0 : E) (f := a) (g := exp) he a.hasStrictFDerivAt)


end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Minkowski.LieLocalExponential.Construction
