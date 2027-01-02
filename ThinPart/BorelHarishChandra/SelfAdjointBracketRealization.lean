/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SelfAdjointBracketRealization.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SelfAdjointBracketRealization.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.KillingBracketCartanRealization
public import ThinPart.BorelHarishChandra.VolumeNormalizedCoordinates
public import ThinPart.BorelHarishChandra.VolumeBracketActionOrbit

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Self Adjoint Bracket Realization -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.SelfAdjointBracketRealization.Construction

noncomputable section

/-! Every real Killing bracket has an adjoint-stable realization by a
volume-preserving change of coordinates on its original space. -/

open _root_.ContinuousLinearMap
open scoped OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitAction.Construction.BracketAction

theorem exists_volume_selfAdjoint_bracket_realization
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    (B : L →L[ℝ] L →L[ℝ] L) (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate) :
    ∃ a : VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L), ContinuousBracketConstraints.Construction.IsContinuousLieBracket (a • B) ∧
      (ContinuousInnerDerivations.Construction.continuousBracketKillingForm (a • B)).Nondegenerate ∧
      ∀ g : L ≃L[ℝ] L, ContinuousBracketChange.Construction.continuousBracketChange g (a • B) = a • B →
        ∀ x y, adjoint g.toContinuousLinearMap ((a • B) x y) =
          (a • B) (adjoint g.toContinuousLinearMap x) (adjoint g.toContinuousLinearMap y) := by
  let : CompleteSpace L := FiniteDimensional.complete ℝ L
  obtain ⟨e, he⟩ := KillingBracketCartanRealization.Construction.exists_killing_selfAdjoint_coordinate_automorphism B hB hK
  obtain ⟨f, hf, hfe⟩ := VolumeNormalizedCoordinates.Construction.exists_volume_normalized_coordinates e
  let a : VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L) := ⟨f.toUnit, hf⟩
  have hC : a • B = Positive.Killing.Construction.continuousBracketTransport f B := by ext x y; rfl
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [hC]
    exact Positive.Killing.Construction.continuousBracketTransport_isLie f B hB
  · rw [hC]
    exact Positive.Killing.Construction.continuousBracketTransport_killing_nondegenerate f B hK
  · rw [hC]
    apply KillingBracketCartanRealization.Construction.transported_bracket_adjoint_stable B f
    intro g hg
    obtain ⟨h, hh, hadj⟩ := he g hg
    exact ⟨h, hh, by rwa [hfe]⟩

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.SelfAdjointBracketRealization.Construction
