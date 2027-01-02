/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/TranslationDerivative.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/TranslationDerivative.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Positive.TranslationCoordinates
public import ThinPart.BorelHarishChandra.Positive.DerivativeFactorization
public import ThinPart.BorelHarishChandra.TranslatedChartDerivative

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Translation Derivative -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! In exponential coordinates, every left translation of the
unipotent subgroup has derivative with determinant one. -/

open NormedSpace

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

local instance Positive.TranslationDerivative.Construction.translationDerivative_complete : CompleteSpace L := FiniteDimensional.complete ℝ L
local instance Positive.TranslationDerivative.Construction.translationDerivativeEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance Positive.TranslationDerivative.Construction.translationDerivativeEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance Positive.TranslationDerivative.Construction.translationDerivativeEnd_finite : FiniteDimensional ℝ (L →L[ℝ] L) := inferInstance

def KillingSplit.Construction.KillingSplitWeightData.positiveTranslationDifferential (d : KillingSplit.Construction.KillingSplitWeightData B)
    (g : UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))
    (X : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) :
    DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val →L[ℝ]
      DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val :=
  (d.positiveLeftDifferentialEquiv (d.positiveLeftTranslation g X)).symm.toContinuousLinearMap.comp
    (d.positiveLeftDifferentialEquiv X).toContinuousLinearMap

theorem KillingSplit.Construction.KillingSplitWeightData.positiveLeftTranslation_hasFDerivAt (d : KillingSplit.Construction.KillingSplitWeightData B)
    (g : UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))
    (X : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) :
    HasFDerivAt (d.positiveLeftTranslation g) (d.positiveTranslationDifferential g X) X := by
  apply TranslatedChartDerivative.Construction.translated_chart_hasFDerivAt
    (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val).subtypeL Subtype.val_injective
    (fun Y => exp Y.val) d.positiveLeftDifferentialEquiv
  · intro Y
    rw [← d.positiveExpDifferential_factor]
    exact (d.positive_exp_hasStrictFDerivAt Y).hasFDerivAt
  · intro Y
    exact (OperatorExponentialUnits.Construction.operatorExpUnit Y.val).isUnit
  · exact d.positiveLeftTranslation_exp_val g

theorem KillingSplit.Construction.KillingSplitWeightData.positiveTranslationDifferential_det (d : KillingSplit.Construction.KillingSplitWeightData B)
    (g : UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))
    (X : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) :
    (d.positiveTranslationDifferential g X).toLinearMap.det = 1 := by
  change LinearMap.det
    ((d.positiveLeftDifferentialEquiv (d.positiveLeftTranslation g X)).toLinearEquiv.symm.toLinearMap.comp
      (d.positiveLeftDifferentialEquiv X).toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp, LinearEquiv.det_coe_symm,
    d.positiveLeftDifferentialEquiv_det, d.positiveLeftDifferentialEquiv_det, inv_one, one_mul]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
