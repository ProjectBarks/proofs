/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ContinuousBracketRepresentation.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ContinuousBracketRepresentation.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bilinear.ChangeRepresentation

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Continuous Bracket Representation -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.ContinuousBracketRepresentation.Construction

noncomputable section

/-! The infinitesimal change-of-basis representation on continuous
bilinear operations agrees with the bracket derivation defect. -/

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

local instance repEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance repEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance repBilinear_normed : NormedAddCommGroup (L →L[ℝ] L →L[ℝ] L) := inferInstance
local instance repBilinear_space : NormedSpace ℝ (L →L[ℝ] L →L[ℝ] L) := inferInstance
local instance repBilinear_finite : FiniteDimensional ℝ (L →L[ℝ] L →L[ℝ] L) := inferInstance

def continuousBilinearChangeInfinitesimal (A : L →L[ℝ] L) :
    (L →L[ℝ] L →L[ℝ] L) →L[ℝ] (L →L[ℝ] L →L[ℝ] L) :=
  ((ContinuousBracketChange.Construction.finiteBilinearEquiv.toLinearMap.comp (Bilinear.ChangeRepresentation.Construction.bilinearChangeInfinitesimal A.toLinearMap)).comp
    ContinuousBracketChange.Construction.finiteBilinearEquiv.symm.toLinearMap).toContinuousLinearMap

theorem continuousBilinearChangeInfinitesimal_apply
    (A : L →L[ℝ] L) (B : L →L[ℝ] L →L[ℝ] L) :
    continuousBilinearChangeInfinitesimal A B = Lie.AutomorphismTransversal.Construction.continuousBilinearDerivationDefect B A := by
  ext x y
  rfl

def continuousBracketRepresentation : (L →L[ℝ] L) →ₗ[ℝ]
    ((L →L[ℝ] L →L[ℝ] L) →L[ℝ] (L →L[ℝ] L →L[ℝ] L)) where
  toFun := continuousBilinearChangeInfinitesimal
  map_add' A C := by
    ext B x y
    simp only [add_apply, continuousBilinearChangeInfinitesimal_apply, map_add]
  map_smul' c A := by
    ext B x y
    simp only [smul_apply, continuousBilinearChangeInfinitesimal_apply, map_smul, RingHom.id_apply]

theorem continuousBracketRepresentation_apply
    (A : L →L[ℝ] L) (B : L →L[ℝ] L →L[ℝ] L) :
    continuousBracketRepresentation A B = Lie.AutomorphismTransversal.Construction.continuousBilinearDerivationDefect B A :=
  continuousBilinearChangeInfinitesimal_apply A B

theorem continuousBracketRepresentation_algebraic
    (A : L →L[ℝ] L) (B : L →L[ℝ] L →L[ℝ] L) :
    ContinuousBracketChange.Construction.finiteBilinearEquiv.symm (continuousBracketRepresentation A B) =
      Bilinear.ChangeRepresentation.Construction.bilinearChangeInfinitesimal A.toLinearMap (ContinuousBracketChange.Construction.finiteBilinearEquiv.symm B) := by
  ext x y
  rfl

theorem continuousBracketRepresentation_commutator (A C : L →L[ℝ] L) :
    continuousBracketRepresentation (A * C - C * A) =
      continuousBracketRepresentation A * continuousBracketRepresentation C -
        continuousBracketRepresentation C * continuousBracketRepresentation A := by
  apply ContinuousLinearMap.ext
  intro B
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  simp only [sub_apply, mul_apply_eq_comp, continuousBracketRepresentation_apply,
    Lie.AutomorphismTransversal.Construction.continuousBilinearDerivationDefect_apply, map_sub, sub_apply]
  abel

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.ContinuousBracketRepresentation.Construction
