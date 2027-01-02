/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Weight/RaisingSplitFlowInverse.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Weight/RaisingSplitFlowInverse.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Weight.RaisingSplitFlow
public import ThinPart.BorelHarishChandra.Split.ConjugationBracketOperators

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Raising Split Flow Inverse -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Weight.RaisingSplitFlowInverse.Construction

noncomputable section

/-! Reversing the split parameter inverts its action on the
weight-raising operator space. -/

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

theorem weightRaisingSplitFlow_inverse {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (H : L →L[ℝ] L) (hH : H.toLinearMap.IsSymmetric)
    (w : Fin m → ℝ) (heig : ∀ i, H (b i) = w i • b i) (t : ℝ)
    (X : Positive.DerivationNilpotence.Construction.weightRaisingOperators b w) :
    RaisingSplitFlow.Construction.weightRaisingSplitFlow b H hH w heig (-t) (RaisingSplitFlow.Construction.weightRaisingSplitFlow b H hH w heig t X) = X := by
  apply Subtype.ext
  rw [RaisingSplitFlow.Construction.weightRaisingSplitFlow_val, RaisingSplitFlow.Construction.weightRaisingSplitFlow_val]
  exact Split.ConjugationBracketOperators.Construction.split_conjugation_inverse H X.val t

theorem weightRaisingSplitFlow_symm_apply {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (H : L →L[ℝ] L) (hH : H.toLinearMap.IsSymmetric)
    (w : Fin m → ℝ) (heig : ∀ i, H (b i) = w i • b i) (t : ℝ)
    (X : Positive.DerivationNilpotence.Construction.weightRaisingOperators b w) :
    (RaisingSplitFlow.Construction.weightRaisingSplitFlow b H hH w heig t).symm X =
      RaisingSplitFlow.Construction.weightRaisingSplitFlow b H hH w heig (-t) X := by
  have hi := weightRaisingSplitFlow_inverse b H hH w heig t
    ((RaisingSplitFlow.Construction.weightRaisingSplitFlow b H hH w heig t).symm X)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hi
  exact hi.symm

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Weight.RaisingSplitFlowInverse.Construction
