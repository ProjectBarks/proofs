/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/UnipotentProductData.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/UnipotentProductData.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Ambient.UnipotentTripleProduct
public import ThinPart.BorelHarishChandra.ZeroWeightBlockCentralizer
public import ThinPart.BorelHarishChandra.Positive.SplitConjugation

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Unipotent Product Data -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! A bundled three-factor decomposition of the ambient upper
unipotent group, obtained from the proved complementary product theorem. -/

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

structure Ambient.UnipotentProductData.Construction.AmbientUnipotentProductData (d : KillingSplit.Construction.KillingSplitWeightData B)
    (hd : Antitone (fun i => d.weight i d.regularElement)) where
  complement : Submodule ℝ (Positive.DerivationNilpotence.Construction.weightRaisingOperators d.basis (fun i => d.weight i d.regularElement))
  isCompl : IsCompl complement (Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising B d.basis d.regularElement.val
    (fun i => d.weight i d.regularElement))
  invariant : ∀ A X, X ∈ complement → d.ambientPositiveConjugation A X ∈ complement
  product : (UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection (fun i => d.weight i d.regularElement) hd).range ×
    (complement × UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)) ≃ₜ
    UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup (Module.finrank ℝ L)
  product_val : ∀ p, (product p).val = p.1.val.val *
    ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv d.basis.toBasis (OperatorExponentialUnits.Construction.operatorExpUnit p.2.1.val.val) *
    ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv d.basis.toBasis p.2.2.val

theorem KillingSplit.Construction.KillingSplitWeightData.ambientUnipotentProductData_nonempty
    (d : KillingSplit.Construction.KillingSplitWeightData B) (hd : Antitone (fun i => d.weight i d.regularElement)) :
    Nonempty (Ambient.UnipotentProductData.Construction.AmbientUnipotentProductData d hd) := by
  obtain ⟨U, hU, hInv, e, he⟩ := d.exists_ambient_unipotent_triple_product hd
  exact ⟨⟨U, hU, hInv, e, he⟩⟩

def Ambient.UnipotentProductData.Construction.AmbientUnipotentProductData.intrinsicProjection {d : KillingSplit.Construction.KillingSplitWeightData B}
    {hd : Antitone (fun i => d.weight i d.regularElement)} (p : Ambient.UnipotentProductData.Construction.AmbientUnipotentProductData d hd) :
    UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup (Module.finrank ℝ L) →
      UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement) :=
  fun n => (p.product.symm n).2.2

theorem Ambient.UnipotentProductData.Construction.AmbientUnipotentProductData.intrinsicProjection_continuous {d : KillingSplit.Construction.KillingSplitWeightData B}
    {hd : Antitone (fun i => d.weight i d.regularElement)} (p : Ambient.UnipotentProductData.Construction.AmbientUnipotentProductData d hd) :
    Continuous p.intrinsicProjection := p.product.symm.continuous.snd.snd

def KillingSplit.Construction.KillingSplitWeightData.intrinsicUpperInclusion (d : KillingSplit.Construction.KillingSplitWeightData B)
    (hd : Antitone (fun i => d.weight i d.regularElement)) :
    UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement) →*
      UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup (Module.finrank ℝ L) where
  toFun n := ⟨ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv d.basis.toBasis n.val, d.ordered_unipotent_matrix_upper hd n⟩
  map_one' := by apply Subtype.ext; exact map_one (ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv d.basis.toBasis)
  map_mul' n m := by apply Subtype.ext; exact map_mul (ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv d.basis.toBasis) n.val m.val

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
