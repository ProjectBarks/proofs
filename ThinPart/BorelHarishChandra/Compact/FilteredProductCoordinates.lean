/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/FilteredProductCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/FilteredProductCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.RelativeSubgroupProductCoordinates
public import ThinPart.BorelHarishChandra.Compact.SplitFilteredDisjoint
public import ThinPart.BorelHarishChandra.WeightedGlobalIwasawa

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Filtered Product Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! Global topological product coordinates for the compact and
split filtered factors of an adjoint-stable bracket automorphism group. -/

open _root_.ContinuousLinearMap

theorem KillingSplit.Construction.KillingSplitWeightData.compact_filtered_product_isHomeomorph
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {B : L →L[ℝ] L →L[ℝ] L} (d : KillingSplit.Construction.KillingSplitWeightData B)
    (hadj : ∀ g : L ≃L[ℝ] L, ContinuousBracketChange.Construction.continuousBracketChange g B = B →
      ∀ x y, adjoint g.toContinuousLinearMap (B x y) =
        B (adjoint g.toContinuousLinearMap x) (adjoint g.toContinuousLinearMap y))
    (hDadj : ∀ X, Lie.AutomorphismTransversal.Construction.continuousBilinearDerivationDefect B X = 0 →
      Lie.AutomorphismTransversal.Construction.continuousBilinearDerivationDefect B (adjoint X) = 0) :
    IsHomeomorph (fun x :
      ((OrthogonalBracketUnitCompactness.Construction.orthogonalBracketUnitGroup B).comap (UnipotentBracketGroup.Construction.continuousBracketUnitGroup B).subtype) ×
      ((Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement)
        d.subspace d.commute).comap (UnipotentBracketGroup.Construction.continuousBracketUnitGroup B).subtype) => x.1.val * x.2.val) := by
  apply RelativeSubgroupProductCoordinates.Construction.relative_compact_closed_product_isHomeomorph (UnipotentBracketGroup.Construction.continuousBracketUnitGroup B)
    (OrthogonalBracketUnitCompactness.Construction.orthogonalBracketUnitGroup B)
    (Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement) d.subspace d.commute)
    (UnipotentBracketGroup.Construction.continuousBracketUnitGroup_isClosed B) (OrthogonalBracketUnitCompactness.Construction.orthogonalBracketUnitGroup_isCompact B)
    (Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup_isClosed B d.basis.toBasis (fun i => d.weight i d.regularElement)
      d.subspace (fun X hX => (d.le_symmetric hX).1) d.commute)
    (fun _ hg => hg.1) (fun _ hg => hg.1)
    (Compact.SplitFilteredDisjoint.Construction.orthogonal_splitFiltered_inf_eq_bot B d.basis (fun i => d.weight i d.regularElement)
      d.subspace (fun X hX => (d.le_symmetric hX).1) d.commute)
  intro g hg
  exact GlobalSplitFilteredProduct.Construction.bracket_global_splitFiltered_product B hadj d.subspace d.regularElement.val d.le_symmetric d.commute
    d.regularElement.property (d.linear_iwasawa hDadj) d.basis (fun i => d.weight i d.regularElement)
    (fun i => d.eigenvector i d.regularElement) g hg

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
