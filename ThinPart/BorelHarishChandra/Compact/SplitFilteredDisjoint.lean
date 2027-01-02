/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/SplitFilteredDisjoint.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/SplitFilteredDisjoint.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OrthogonalFilteredProjection
public import ThinPart.BorelHarishChandra.OrthogonalSymmetricExponential
public import ThinPart.BorelHarishChandra.Split.FilteredBracketGroup

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Split Filtered Disjoint -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Compact.SplitFilteredDisjoint.Construction

noncomputable section

/-! The compact orthogonal factor and the closed split filtered
factor intersect only in the identity. -/

theorem orthogonal_splitFiltered_inf_eq_bot
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (B : L →L[ℝ] L →L[ℝ] L) (b : OrthonormalBasis (Fin m) ℝ L) (w : Fin m → ℝ)
    (a : Submodule ℝ (L →L[ℝ] L)) (ha : ∀ X ∈ a, X.toLinearMap.IsSymmetric)
    (hc : ∀ X ∈ a, ∀ Y ∈ a, Commute X Y) :
    OrthogonalBracketUnitCompactness.Construction.orthogonalBracketUnitGroup B ⊓ Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B b.toBasis w a hc = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  obtain ⟨_, hF, hproj⟩ := (Split.FilteredBracketGroup.Construction.mem_splitFilteredBracketUnitGroup_iff B b.toBasis w a hc g).mp hg.2
  rw [OrthogonalFilteredProjection.Construction.orthogonal_filtered_operator_projection_eq B b w g hg.1 hF] at hproj
  obtain ⟨X, hX⟩ := hproj
  change OperatorExponentialUnits.Construction.operatorExpUnit X.toAdd.val = g at hX
  have hk : OperatorExponentialUnits.Construction.operatorExpUnit X.toAdd.val ∈ OrthogonalBracketUnitCompactness.Construction.orthogonalBracketUnitGroup B := hX.symm ▸ hg.1
  have hzero := OrthogonalSymmetricExponential.Construction.symmetric_exponential_orthogonal_eq_zero X.toAdd.val
    (ha X.toAdd.val X.toAdd.property) hk.2
  change g = 1
  rw [← hX, hzero, OperatorExponentialUnits.Construction.operatorExpUnit_zero]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Compact.SplitFilteredDisjoint.Construction
