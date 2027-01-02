/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UnipotentExponentialHaar.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UnipotentExponentialHaar.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Positive.TranslationDerivative
public import ThinPart.BorelHarishChandra.UnitJacobianPreservesMeasure
public import ThinPart.BorelHarishChandra.HaarFromHomeomorphicCoordinates

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Unipotent Exponential Haar -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! Exponential coordinates carry additive Haar measure on the positive
derivations to Haar measure on the full unipotent bracket subgroup. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

local instance UnipotentExponentialHaar.Construction.exponentialHaarEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance UnipotentExponentialHaar.Construction.exponentialHaarEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance UnipotentExponentialHaar.Construction.exponentialHaarEnd_finite : FiniteDimensional ℝ (L →L[ℝ] L) := inferInstance

variable (d : KillingSplit.Construction.KillingSplitWeightData B)
  [MeasurableSpace (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val)]
  [BorelSpace (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val)]

theorem KillingSplit.Construction.KillingSplitWeightData.positiveLeftTranslation_measurePreserving
    (μ : Measure (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val)) [IsAddHaarMeasure μ]
    (g : UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)) :
    MeasurePreserving (d.positiveLeftTranslation g) μ μ :=
  UnitJacobianPreservesMeasure.Construction.measurePreserving_homeomorph_of_det_one (d.positiveLeftTranslation g) μ
    (d.positiveTranslationDifferential g) (d.positiveLeftTranslation_hasFDerivAt g)
    (d.positiveTranslationDifferential_det g)

variable [MeasurableSpace (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))]
  [BorelSpace (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))]

theorem KillingSplit.Construction.KillingSplitWeightData.positiveUnipotentExp_isHaarMeasure
    (μ : Measure (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val)) [IsAddHaarMeasure μ] :
    IsHaarMeasure (μ.map d.positiveUnipotentExpHomeomorph) :=
  HaarFromHomeomorphicCoordinates.Construction.isHaarMeasure_of_homeomorphic_coordinates d.positiveUnipotentExpHomeomorph μ
    (fun g => d.positiveLeftTranslation g) (d.positiveLeftTranslation_measurePreserving μ)
    d.positiveLeftTranslation_exp

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
