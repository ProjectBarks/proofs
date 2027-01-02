/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/UnitAction.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/UnitAction.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.VolumePreservingOperatorUnits
public import ThinPart.BorelHarishChandra.ContinuousFrameOperator

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Unit Action -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitAction.Construction.BracketAction

noncomputable section

/-! The change-of-basis action of continuous operator units on
bilinear operations, in a separate scope from ordinary module actions. -/

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

local instance actionEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance actionEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance actionBilinear_normed : NormedAddCommGroup (L →L[ℝ] L →L[ℝ] L) := inferInstance
local instance actionBilinear_space : NormedSpace ℝ (L →L[ℝ] L →L[ℝ] L) := inferInstance

scoped instance (priority := 2000) bracketSMul : SMul (L →L[ℝ] L)ˣ (L →L[ℝ] L →L[ℝ] L) where
  smul g B := ContinuousBracketChange.Construction.continuousBracketChange (ContinuousLinearEquiv.ofUnit g) B

open scoped OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitAction.Construction.BracketAction

scoped instance bracketMulAction : MulAction (L →L[ℝ] L)ˣ (L →L[ℝ] L →L[ℝ] L) where
  one_smul B := by ext x y; rfl
  mul_smul g h B := by ext x y; rfl

scoped instance : ContinuousSMul (L →L[ℝ] L)ˣ (L →L[ℝ] L →L[ℝ] L) := by
  constructor
  apply continuous_clm_apply.mpr
  intro x
  apply continuous_clm_apply.mpr
  intro y
  change Continuous (fun z : (L →L[ℝ] L)ˣ × (L →L[ℝ] L →L[ℝ] L) =>
    z.1.val (z.2 ((z.1⁻¹).val x) ((z.1⁻¹).val y)))
  exact (Units.continuous_val.comp continuous_fst).clm_apply
    ((continuous_snd.clm_apply
      ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).clm_apply continuous_const)).clm_apply
      ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).clm_apply continuous_const))

scoped instance (priority := 2000) volumeBracketSMul :
    SMul (VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L)) (L →L[ℝ] L →L[ℝ] L) where
  smul g B := g.val • B

scoped instance volumeBracketMulAction :
    MulAction (VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L)) (L →L[ℝ] L →L[ℝ] L) where
  one_smul B := one_smul (M := (L →L[ℝ] L)ˣ) B
  mul_smul g h B := mul_smul g.val h.val B

scoped instance : ContinuousSMul (VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L))
    (L →L[ℝ] L →L[ℝ] L) := by
  constructor
  exact (continuous_subtype_val.comp continuous_fst).smul continuous_snd

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitAction.Construction.BracketAction
