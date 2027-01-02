/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/FilteredExponentialCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/FilteredExponentialCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Split.UnipotentProductCoordinates
public import ThinPart.BorelHarishChandra.CommutingExponentialHomeomorph
public import ThinPart.BorelHarishChandra.UnipotentExponentialHomeomorph

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Filtered Exponential Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! The split filtered group has global coordinates in the product
of its symmetric split subspace and positive derivation space. -/

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

def KillingSplit.Construction.KillingSplitWeightData.splitExponentialHomeomorph (d : KillingSplit.Construction.KillingSplitWeightData B) :
    d.subspace × (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) ≃ₜ
      Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement) d.subspace d.commute :=
  ((CommutingExponentialHomeomorph.Construction.commutingExponentialHomeomorph d.subspace (fun _ hX => (d.le_symmetric hX).1) d.commute).prodCongr
    d.positiveUnipotentExpHomeomorph).trans d.splitUnipotentHomeomorph

theorem KillingSplit.Construction.KillingSplitWeightData.splitExponentialHomeomorph_val
    (d : KillingSplit.Construction.KillingSplitWeightData B)
    (x : d.subspace × (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val)) :
    (d.splitExponentialHomeomorph x).val = OperatorExponentialUnits.Construction.operatorExpUnit x.1.val * OperatorExponentialUnits.Construction.operatorExpUnit x.2.val := rfl

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
