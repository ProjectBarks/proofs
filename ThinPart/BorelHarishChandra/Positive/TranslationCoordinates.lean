/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/TranslationCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/TranslationCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UnipotentExponentialHomeomorph

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Translation Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! Left translations of the unipotent subgroup in exponential
coordinates form explicit homeomorphisms of the positive derivations. -/

open NormedSpace

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

def KillingSplit.Construction.KillingSplitWeightData.positiveLeftTranslation (d : KillingSplit.Construction.KillingSplitWeightData B)
    (g : UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)) :
    DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val ≃ₜ
      DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val :=
  d.positiveUnipotentExpHomeomorph.trans
    ((Homeomorph.mulLeft g).trans d.positiveUnipotentExpHomeomorph.symm)

theorem KillingSplit.Construction.KillingSplitWeightData.positiveLeftTranslation_exp (d : KillingSplit.Construction.KillingSplitWeightData B)
    (g : UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))
    (X : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) :
    d.positiveUnipotentExpHomeomorph (d.positiveLeftTranslation g X) =
      g * d.positiveUnipotentExpHomeomorph X := by
  exact d.positiveUnipotentExpHomeomorph.apply_symm_apply _

theorem KillingSplit.Construction.KillingSplitWeightData.positiveLeftTranslation_exp_val (d : KillingSplit.Construction.KillingSplitWeightData B)
    (g : UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))
    (X : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) :
    exp (d.positiveLeftTranslation g X).val = g.val.val * exp X.val :=
  congrArg (fun h => h.val.val) (d.positiveLeftTranslation_exp g X)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
