/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/UnipotentProductCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/UnipotentProductCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Split.FilteredSection
public import ThinPart.BorelHarishChandra.Split.ExtensionCoordinates

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Unipotent Product Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! The split filtered subgroup is homeomorphic to the product
of its split exponential and unipotent subgroups. -/

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

def KillingSplit.Construction.KillingSplitWeightData.unipotentKernelHomeomorph (d : KillingSplit.Construction.KillingSplitWeightData B) :
    (Split.FilteredProjection.Construction.splitFilteredProjection B d.basis.toBasis (fun i => d.weight i d.regularElement) d.subspace d.commute).ker ≃ₜ
      UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement) where
  toFun x := ⟨x.val.val, (Split.FilteredProjection.Construction.splitFilteredProjection_eq_one_iff B d.basis (fun i => d.weight i d.regularElement)
    d.subspace d.commute x.val).mp x.property⟩
  invFun n := ⟨⟨n.val, Split.FilteredFactorInclusions.Construction.unipotentBracketUnitGroup_le_splitFiltered B d.basis
    (fun i => d.weight i d.regularElement) d.subspace d.commute n.property⟩,
    (Split.FilteredProjection.Construction.splitFilteredProjection_eq_one_iff B d.basis (fun i => d.weight i d.regularElement)
      d.subspace d.commute _).mpr n.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv n := by apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def KillingSplit.Construction.KillingSplitWeightData.splitUnipotentHomeomorph (d : KillingSplit.Construction.KillingSplitWeightData B) :
    (CommutingExponentialSubgroup.Construction.commutingExponentialSubgroup d.subspace d.commute) ×
      (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)) ≃ₜ
        Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement) d.subspace d.commute :=
  ((Homeomorph.refl _).prodCongr d.unipotentKernelHomeomorph.symm).trans
    (Split.ExtensionCoordinates.Construction.splitExtensionHomeomorph
      (Split.FilteredProjection.Construction.splitFilteredProjection B d.basis.toBasis (fun i => d.weight i d.regularElement) d.subspace d.commute)
      d.splitSection (Split.FilteredProjection.Construction.splitFilteredProjection_continuous _ _ _ _ _) d.splitSection_continuous
      d.splitSection_rightInverse)

theorem KillingSplit.Construction.KillingSplitWeightData.splitUnipotentHomeomorph_val
    (d : KillingSplit.Construction.KillingSplitWeightData B)
    (x : (CommutingExponentialSubgroup.Construction.commutingExponentialSubgroup d.subspace d.commute) ×
      (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))) :
    (d.splitUnipotentHomeomorph x).val = x.1.val * x.2.val := rfl

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
