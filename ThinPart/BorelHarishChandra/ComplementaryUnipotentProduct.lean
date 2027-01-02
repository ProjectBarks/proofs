/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ComplementaryUnipotentProduct.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ComplementaryUnipotentProduct.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Positive.DerivationProductCoordinates
public import ThinPart.BorelHarishChandra.Split.InvariantProductCoordinates
public import ThinPart.BorelHarishChandra.NilSubmoduleAffineHomeomorphism
public import ThinPart.BorelHarishChandra.UnipotentExponentialHomeomorph

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Complementary Unipotent Product -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! The ambient positive unipotent group is a product of a derived
complementary exponential factor and the intrinsic unipotent group. -/

open NormedSpace

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

local instance ComplementaryUnipotentProduct.Construction.complementaryProductEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance ComplementaryUnipotentProduct.Construction.complementaryProductEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance ComplementaryUnipotentProduct.Construction.complementaryProductEnd_finite : FiniteDimensional ℝ (L →L[ℝ] L) := inferInstance
local instance ComplementaryUnipotentProduct.Construction.complementaryProduct_complete : CompleteSpace L := FiniteDimensional.complete ℝ L

theorem KillingSplit.Construction.KillingSplitWeightData.exists_complementary_unipotent_product (d : KillingSplit.Construction.KillingSplitWeightData B) :
    ∃ U : Submodule ℝ (Positive.DerivationNilpotence.Construction.weightRaisingOperators d.basis (fun i => d.weight i d.regularElement)),
      IsCompl U (Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising B d.basis d.regularElement.val
        (fun i => d.weight i d.regularElement)) ∧
      (∀ A X, X ∈ U → d.ambientPositiveConjugation A X ∈ U) ∧
      ∃ e : U × UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement) ≃ₜ
        UnipotentBracketGroup.Construction.weightRaisingUnitGroup d.basis (fun i => d.weight i d.regularElement),
        ∀ p, (e p).val = OperatorExponentialUnits.Construction.operatorExpUnit p.1.val.val * p.2.val := by
  let w := fun i => d.weight i d.regularElement
  let W := Positive.DerivationNilpotence.Construction.weightRaisingOperators d.basis w
  let V := Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising B d.basis d.regularElement.val w
  let : NormedAddCommGroup W := inferInstance
  let : NormedSpace ℝ W := inferInstance
  let : NormedAddCommGroup V := inferInstance
  let : NormedSpace ℝ V := inferInstance
  let : FiniteDimensional ℝ V := inferInstance
  let : NormedAddCommGroup (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) := inferInstance
  let : NormedSpace ℝ (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) := inferInstance
  let : FiniteDimensional ℝ (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) := inferInstance
  obtain ⟨U, hUV, hU, e, he⟩ := d.exists_split_invariant_product_coordinates
  have hVW : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val ≤ W :=
    Positive.DerivationNilpotence.Construction.positiveBracketDerivations_le_weightRaising B d.basis d.regularElement.val
      (d.le_symmetric d.regularElement.property).1 w (fun i => d.eigenvector i d.regularElement)
  let jlin : V ≃ₗ[ℝ] DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val :=
    Submodule.comapSubtypeEquivOfLe hVW
  let j : V ≃L[ℝ] DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val := jlin.toContinuousLinearEquiv
  let k := d.positiveUnipotentExpHomeomorph.symm.trans j.symm.toHomeomorph
  let u : W ≃ₜ UnipotentBracketGroup.Construction.weightRaisingUnitGroup d.basis w := NilSubmoduleAffineHomeomorphism.Construction.nilSubmoduleAffineHomeomorph W
    (fun X hX Y hY => Weight.RaisingMultiplication.Construction.weightRaisingOperators_mul d.basis w X Y hX hY)
    (Positive.DerivationNilpotence.Construction.weightRaisingOperators_isNilpotent d.basis w)
  let f := (((Homeomorph.refl U).prodCongr k).trans e).trans u
  refine ⟨U, hUV, hU, f, fun p => ?_⟩
  apply Units.ext
  have hy : exp (k p.2).val.val = p.2.val.val := by
    exact congrArg (fun n => n.val.val) (d.positiveUnipotentExpHomeomorph.apply_symm_apply p.2)
  have hv : (f p).val.val = 1 + (e (p.1, k p.2)).val :=
    NilSubmoduleAffineHomeomorphism.Construction.nilSubmoduleAddOne_val W _ _ (e (p.1, k p.2))
  rw [hv, he, hy]
  change 1 + (exp p.1.val.val * p.2.val.val - 1) = exp p.1.val.val * p.2.val.val
  abel

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
