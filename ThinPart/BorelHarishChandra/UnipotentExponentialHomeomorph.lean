/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UnipotentExponentialHomeomorph.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UnipotentExponentialHomeomorph.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Positive.UnipotentSplitFlow
public import ThinPart.BorelHarishChandra.ContractingInverseContinuity

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Unipotent Exponential Homeomorph -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! Exponential coordinates identify the entire unipotent bracket
group homeomorphically with its positive derivation space. -/

open scoped _root_.Topology
open Filter

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

theorem KillingSplit.Construction.KillingSplitWeightData.positiveUnipotentLog_continuous
    (d : KillingSplit.Construction.KillingSplitWeightData B) : Continuous d.positiveUnipotentExpEquiv.symm :=
  ContractingInverseContinuity.Construction.continuous_inverse_of_contracting_equivariance d.positiveUnipotentExpEquiv
    (fun t : ℝ => d.positiveSplitFlow t) (fun t : ℝ => d.positiveSplitFlow (-t))
    d.unipotentSplitFlow (fun t => (d.positiveSplitFlow (-t)).continuous)
    d.unipotentSplitFlow_continuous d.positiveSplitFlow_inverse
    d.positiveUnipotentExp_splitFlow atTop 1 d.unipotentSplitFlow_contracts
    d.positiveLog_eventually_continuousAt

def KillingSplit.Construction.KillingSplitWeightData.positiveUnipotentExpHomeomorph (d : KillingSplit.Construction.KillingSplitWeightData B) :
    DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val ≃ₜ
      UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement) where
  toEquiv := d.positiveUnipotentExpEquiv
  continuous_toFun := d.positiveUnipotentExp_continuous
  continuous_invFun := d.positiveUnipotentLog_continuous

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
