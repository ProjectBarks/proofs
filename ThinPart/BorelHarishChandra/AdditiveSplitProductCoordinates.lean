/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/AdditiveSplitProductCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/AdditiveSplitProductCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Split.FilteredExponentialCoordinates
public import ThinPart.BorelHarishChandra.Positive.SplitConjugation

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Additive Split Product Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! The split filtered group in additive split and unipotent group
coordinates, with the conjugation identity needed for its Haar density. -/

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

def KillingSplit.Construction.KillingSplitWeightData.additiveSplitHom (d : KillingSplit.Construction.KillingSplitWeightData B) :
    Multiplicative d.subspace →*
      Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement) d.subspace d.commute :=
  d.splitSection.comp (CommutingExponentialSubgroup.Construction.commutingExponentialHom d.subspace d.commute).rangeRestrict

def KillingSplit.Construction.KillingSplitWeightData.unipotentSplitHom (d : KillingSplit.Construction.KillingSplitWeightData B) :
    UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement) →*
      Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement) d.subspace d.commute :=
  Subgroup.inclusion (Split.FilteredFactorInclusions.Construction.unipotentBracketUnitGroup_le_splitFiltered B d.basis
    (fun i => d.weight i d.regularElement) d.subspace d.commute)

def KillingSplit.Construction.KillingSplitWeightData.additiveSplitProductHomeomorph (d : KillingSplit.Construction.KillingSplitWeightData B) :
    Multiplicative d.subspace × UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement) ≃ₜ
      Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement) d.subspace d.commute :=
  ((CommutingExponentialHomeomorph.Construction.commutingExponentialHomeomorph d.subspace (fun _ hX => (d.le_symmetric hX).1) d.commute).prodCongr
    (Homeomorph.refl _)).trans d.splitUnipotentHomeomorph

theorem KillingSplit.Construction.KillingSplitWeightData.additiveSplitProductHomeomorph_mul (d : KillingSplit.Construction.KillingSplitWeightData B)
    (x : Multiplicative d.subspace × UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)) :
    d.additiveSplitProductHomeomorph x = d.additiveSplitHom x.1 * d.unipotentSplitHom x.2 := by
  apply Subtype.ext
  rfl

theorem KillingSplit.Construction.KillingSplitWeightData.additiveSplitProduct_conjugation (d : KillingSplit.Construction.KillingSplitWeightData B)
    (A : Multiplicative d.subspace)
    (n : UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)) :
    d.unipotentSplitHom (d.unipotentConjugation (-A.toAdd) n) =
      (d.additiveSplitHom A)⁻¹ * d.unipotentSplitHom n * d.additiveSplitHom A := by
  apply Subtype.ext
  apply Units.ext
  change (d.unipotentConjugation (-A.toAdd) n).val.val =
    NormedSpace.exp (-A.toAdd.val) * n.val.val * NormedSpace.exp A.toAdd.val
  simpa only [Submodule.coe_neg, neg_neg] using d.unipotentConjugation_val (-A.toAdd) n

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
