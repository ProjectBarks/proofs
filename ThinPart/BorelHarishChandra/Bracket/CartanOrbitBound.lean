/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/CartanOrbitBound.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/CartanOrbitBound.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.VolumeBracketActionOrbit
public import ThinPart.BorelHarishChandra.OperatorCartanInvolution
public import ThinPart.BorelHarishChandra.ClosedOrbitBoundedRepresentatives

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Cartan Orbit Bound -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.CartanOrbitBound.Construction

noncomputable section

/-! On an adjoint-stable Killing bracket orbit, transpose-inverse takes
bounded orbit portions to bounded orbit portions. -/

open _root_.ContinuousLinearMap
open scoped OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitAction.Construction.BracketAction

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

local instance cartanOrbit_complete : CompleteSpace L := FiniteDimensional.complete ℝ L
local instance cartanOrbitEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance cartanOrbitEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance cartanOrbitEnd_finite : FiniteDimensional ℝ (L →L[ℝ] L) := inferInstance
local instance cartanOrbitBilinear_normed : NormedAddCommGroup (L →L[ℝ] L →L[ℝ] L) := inferInstance
local instance cartanOrbitBilinear_space : NormedSpace ℝ (L →L[ℝ] L →L[ℝ] L) := inferInstance
local instance cartanOrbitBilinear_finite : FiniteDimensional ℝ (L →L[ℝ] L →L[ℝ] L) := inferInstance

theorem volumeOperatorCartanHom_preserves_bracket_stabilizer
    (B : L →L[ℝ] L →L[ℝ] L)
    (hadj : ∀ g : L ≃L[ℝ] L, ContinuousBracketChange.Construction.continuousBracketChange g B = B →
      ∀ x y, adjoint g.toContinuousLinearMap (B x y) =
        B (adjoint g.toContinuousLinearMap x) (adjoint g.toContinuousLinearMap y))
    (g : VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L)) (hg : g • B = B) :
    OperatorCartanInvolution.Construction.volumeOperatorCartanHom g • B = B := by
  have hmem : g.val ∈ UnipotentBracketGroup.Construction.continuousBracketUnitGroup B := (VolumeBracketActionOrbit.Construction.bracket_unit_smul_eq_iff B g.val).mp hg
  have hinv := (UnipotentBracketGroup.Construction.continuousBracketUnitGroup B).inv_mem hmem
  have he := (VolumeBracketActionOrbit.Construction.bracket_unit_smul_eq_iff B g.val⁻¹).mpr hinv
  apply (VolumeBracketActionOrbit.Construction.bracket_unit_smul_eq_iff B (OperatorCartanInvolution.Construction.operatorCartanHom g.val)).mpr
  exact hadj (ContinuousLinearEquiv.ofUnit g.val⁻¹) he

theorem bracket_cartan_orbit_bound
    (B : L →L[ℝ] L →L[ℝ] L) (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate)
    (hadj : ∀ g : L ≃L[ℝ] L, ContinuousBracketChange.Construction.continuousBracketChange g B = B →
      ∀ x y, adjoint g.toContinuousLinearMap (B x y) =
        B (adjoint g.toContinuousLinearMap x) (adjoint g.toContinuousLinearMap y))
    (R : ℝ) : ∃ T : ℝ, ∀ g : VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L),
      ‖g • B‖ ≤ R → ‖OperatorCartanInvolution.Construction.volumeOperatorCartanHom g • B‖ ≤ T := by
  let : LocallyCompactSpace (L →L[ℝ] L)ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let : SecondCountableTopology (L →L[ℝ] L)ˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace (VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L)) :=
    VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits_isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology (VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L)) :=
    VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits_isClosed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  exact ClosedOrbitBoundedRepresentatives.Construction.closed_orbit_stabilizer_preserving_map_bound OperatorCartanInvolution.Construction.volumeOperatorCartanHom
    OperatorCartanInvolution.Construction.volumeOperatorCartanHom_continuous B (VolumeBracketActionOrbit.Construction.volume_operator_orbit_isClosed B hB hK)
    (volumeOperatorCartanHom_preserves_bracket_stabilizer B hadj) R

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.CartanOrbitBound.Construction
