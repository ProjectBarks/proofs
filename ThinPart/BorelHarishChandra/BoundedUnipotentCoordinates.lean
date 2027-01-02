/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/BoundedUnipotentCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/BoundedUnipotentCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OrderedTriangularCompatibility

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Bounded Unipotent Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! Bounded matrix coordinates define compact subsets of the
intrinsic unipotent group in an ordered split eigenbasis. -/

open scoped Classical

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

def KillingSplit.Construction.KillingSplitWeightData.boundedUnipotentSet (d : KillingSplit.Construction.KillingSplitWeightData B) (c : ℝ) :
    Set (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)) :=
  {g | ∀ i j, |ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix d.basis.toBasis g.val.val i j| ≤ c}

theorem KillingSplit.Construction.KillingSplitWeightData.boundedUnipotentSet_isCompact (d : KillingSplit.Construction.KillingSplitWeightData B)
    (hd : Antitone (fun i => d.weight i d.regularElement)) (c : ℝ) :
    IsCompact (d.boundedUnipotentSet c) := by
  let N := UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)
  let f : N → (Matrix (Fin (Module.finrank ℝ L)) (Fin (Module.finrank ℝ L)) ℝ)ˣ :=
    fun g => ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv d.basis.toBasis g.val
  have hf : Topology.IsClosedEmbedding f :=
    (ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv d.basis.toBasis).toHomeomorph.isClosedEmbedding.comp
      (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup_isClosed B d.basis _).isClosedEmbedding_subtypeVal
  have he : d.boundedUnipotentSet c = f ⁻¹' {g |
      UpperUnitriangularMatrices.Construction.IsUpperUnitriangular g.val ∧ ∀ i j, |g.val i j| ≤ c} := by
    ext g
    exact ⟨fun h => ⟨d.ordered_unipotent_matrix_upper hd g, h⟩, fun h => h.2⟩
  rw [he]
  exact hf.isCompact_preimage (UpperUnitriangularMatrices.Construction.bounded_upper_unitriangular_isCompact _ c)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
