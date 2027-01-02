/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/RegularSplitCentralizer.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/RegularSplitCentralizer.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.KillingSplit

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Regular Split Centralizer -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! Every regular element of the fixed split subspace has that
subspace as its symmetric derivation centralizer. -/

theorem KillingSplit.Construction.KillingSplitWeightData.regular_symmetric_centralizer
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {B : L →L[ℝ] L →L[ℝ] L} (d : KillingSplit.Construction.KillingSplitWeightData B) (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate)
    (A : d.subspace) (hA : ∀ i, d.weight i A = 0 ↔ d.weight i = 0) :
    ∀ X ∈ RegularSymmetricDerivation.Construction.symmetricDerivationSubmodule B, Commute A.val X ↔ X ∈ d.subspace := by
  apply RegularWeightsCentralizer.Construction.killing_regular_weights_centralizer B hB hK d.subspace d.le_symmetric d.commute
    _ d.basis d.weight d.eigenvector A hA
  intro X hX hc
  exact (d.centralizer X hX).mp (hc d.regularElement.val d.regularElement.property).symm

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
