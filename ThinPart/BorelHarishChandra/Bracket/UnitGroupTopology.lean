/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/UnitGroupTopology.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/UnitGroupTopology.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UnipotentBracketGroup
public import ThinPart.BorelHarishChandra.ContinuousEndMatrixEquiv

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Unit Group Topology -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitGroupTopology.Construction

noncomputable section

/-! The finite-dimensional bracket automorphism group is locally
compact and second countable. -/

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

theorem bracketUnitGroup_locallyCompact (B : L →L[ℝ] L →L[ℝ] L) :
    LocallyCompactSpace (UnipotentBracketGroup.Construction.continuousBracketUnitGroup B) := by
  let : LocallyCompactSpace (L →L[ℝ] L)ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  exact (UnipotentBracketGroup.Construction.continuousBracketUnitGroup_isClosed B).isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem bracketUnitGroup_secondCountable (B : L →L[ℝ] L →L[ℝ] L) :
    SecondCountableTopology (UnipotentBracketGroup.Construction.continuousBracketUnitGroup B) := by
  let : SecondCountableTopology (L →L[ℝ] L)ˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  exact (UnipotentBracketGroup.Construction.continuousBracketUnitGroup_isClosed B).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitGroupTopology.Construction
