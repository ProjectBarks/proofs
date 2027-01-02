/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/VolumeBracketActionOrbit.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/VolumeBracketActionOrbit.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bracket.UnitAction
public import ThinPart.BorelHarishChandra.UnipotentBracketGroup

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Volume Bracket Action Orbit -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.VolumeBracketActionOrbit.Construction

noncomputable section

/-! The volume-preserving operator action has the previously constructed
closed bracket orbit, and its stabilizer is the bracket automorphism group. -/

open Set MulAction
open scoped OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitAction.Construction.BracketAction

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
theorem volume_operator_orbit_eq (B : L →L[ℝ] L →L[ℝ] L) :
    orbit (VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L)) B = Bracket.OrbitMinimum.Construction.bracketVolumeOrbit B := by
  ext C
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨ContinuousLinearEquiv.ofUnit g.val, g.property, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e.toUnit, he⟩, rfl⟩

theorem volume_operator_orbit_isClosed
    (B : L →L[ℝ] L →L[ℝ] L) (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate) :
    IsClosed (orbit (VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L)) B) := by
  rw [volume_operator_orbit_eq]
  exact Bracket.OrbitMinimum.Construction.bracketVolumeOrbit_isClosed B hB hK

omit [FiniteDimensional ℝ L] in
theorem bracket_unit_smul_eq_iff (B : L →L[ℝ] L →L[ℝ] L) (g : (L →L[ℝ] L)ˣ) :
    g • B = B ↔ g ∈ UnipotentBracketGroup.Construction.continuousBracketUnitGroup B := by
  constructor
  · intro h x y
    have he := DFunLike.congr_fun (DFunLike.congr_fun h (g.val x)) (g.val y)
    change g.val (B ((g⁻¹).val (g.val x)) ((g⁻¹).val (g.val y))) = _ at he
    simpa only [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      Units.inv_mul, one_apply_eq_self] using he
  · intro h
    ext x y
    change g.val (B ((g⁻¹).val x) ((g⁻¹).val y)) = B x y
    rw [h, UnipotentBracketGroup.Construction.continuousLinearUnit_apply_inv_apply, UnipotentBracketGroup.Construction.continuousLinearUnit_apply_inv_apply]

theorem bracket_unit_volume_preserving
    (B : L →L[ℝ] L →L[ℝ] L) (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate)
    (g : (L →L[ℝ] L)ˣ) (hg : g ∈ UnipotentBracketGroup.Construction.continuousBracketUnitGroup B) :
    g ∈ VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits := by
  apply Bracket.KillingDeterminant.Construction.abs_det_one_of_bracketKillingDeterminant_eq (Module.finBasis ℝ L)
    (ContinuousLinearEquiv.ofUnit g) B hK
  exact congrArg (Bracket.KillingDeterminant.Construction.bracketKillingDeterminant (Module.finBasis ℝ L) ·)
    ((bracket_unit_smul_eq_iff B g).mpr hg)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.VolumeBracketActionOrbit.Construction
