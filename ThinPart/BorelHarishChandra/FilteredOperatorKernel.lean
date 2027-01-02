/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/FilteredOperatorKernel.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/FilteredOperatorKernel.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UnipotentFilteredUnits
public import ThinPart.BorelHarishChandra.Weight.ProjectionKernel

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Filtered Operator Kernel -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.FilteredOperatorKernel.Construction

noncomputable section

/-! Identity block projection characterizes the unipotent part of
the filtered operator group. -/

open scoped Classical _root_.Matrix.Norms.Operator

theorem filtered_unit_mem_weightRaising_of_projection_one
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (w : Fin m → ℝ)
    (g : FilteredOperatorProjection.Construction.weightFilteredOperatorUnits b.toBasis w)
    (hg : FilteredOperatorProjection.Construction.weightBlockOperatorUnitProjection b.toBasis w g = 1) :
    g.val ∈ UnipotentBracketGroup.Construction.weightRaisingUnitGroup b w := by
  have he := FilteredOperatorProjection.Construction.weightBlockOperatorUnitProjection_matrix b.toBasis w g
  rw [hg, Units.val_one, map_one] at he
  have hM : Matrix.BlockTriangular (α := OrderDual ℝ)
      (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis (g.val : L →L[ℝ] L)) w := g.property.1
  apply (OperatorWeightMatrix.Construction.weightRaising_matrix_iff b w ((g.val : L →L[ℝ] L) - 1)).mpr
  intro i j hij
  rw [map_sub, map_one]
  exact Weight.ProjectionKernel.Construction.matrix_filtered_projection_sub_one w _ hM he.symm i j hij

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.FilteredOperatorKernel.Construction
