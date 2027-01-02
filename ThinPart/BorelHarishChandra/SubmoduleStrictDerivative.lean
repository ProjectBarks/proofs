/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SubmoduleStrictDerivative.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SubmoduleStrictDerivative.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.Linear

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Submodule Strict Derivative -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.SubmoduleStrictDerivative.Construction

noncomputable section

/-! Strict derivatives of maps into a submodule can be checked after
the isometric inclusion into the ambient normed space. -/

theorem hasStrictFDerivAt_submodule
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Submodule ℝ F) (f : E → P) (f' : E →L[ℝ] P) (a : E)
    (h : HasStrictFDerivAt (fun x => (f x).val) (P.subtypeL.comp f') a) :
    HasStrictFDerivAt f f' a := by
  exact HasStrictFDerivAt.of_comp_of_isEmbedding
    (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.continuousAt)
    P.subtypeL.hasStrictFDerivAt Topology.IsEmbedding.subtypeVal h (Filter.Eventually.of_forall (fun _ => rfl))

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.SubmoduleStrictDerivative.Construction
