/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/CommutingFilteredUnits.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/CommutingFilteredUnits.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OperatorWeightMatrix
public import ThinPart.BorelHarishChandra.FilteredOperatorProjection

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Commuting Filtered Units -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.CommutingFilteredUnits.Construction

noncomputable section

/-! Operators commuting with the symmetric weight operator preserve
the filtration and are fixed by diagonal-block projection. -/

open scoped Classical _root_.Matrix.Norms.Operator
open _root_.ContinuousLinearMap

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

theorem commuting_unit_mem_weightFiltered {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ L) (w : Fin m → ℝ)
    (H : L →L[ℝ] L) (hH : H.toLinearMap.IsSymmetric) (heig : ∀ i, H (b i) = w i • b i)
    (g : (L →L[ℝ] L)ˣ) (hHg : Commute H (g : L →L[ℝ] L)) :
    g ∈ FilteredOperatorProjection.Construction.weightFilteredOperatorUnits b.toBasis w := by
  have ht (X : L →L[ℝ] L) (hX : Commute H X) :
      Matrix.BlockTriangular (α := OrderDual ℝ) (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis X) w := by
    intro i j hij
    exact OperatorWeightMatrix.Construction.commuting_operator_weight_matrix b w H hH heig X hX i j (ne_of_lt hij)
  constructor
  · change Matrix.BlockTriangular (α := OrderDual ℝ)
      (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis (g : L →L[ℝ] L)) w
    exact ht _ hHg
  · change Matrix.BlockTriangular (α := OrderDual ℝ)
      ((↑((ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis g)⁻¹)) : Matrix (Fin m) (Fin m) ℝ) w
    rw [← map_inv, ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv_val]
    exact ht _ (Commute.units_inv_right hHg)

theorem commuting_unit_weightBlockProjection_eq {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ L) (w : Fin m → ℝ)
    (H : L →L[ℝ] L) (hH : H.toLinearMap.IsSymmetric) (heig : ∀ i, H (b i) = w i • b i)
    (g : FilteredOperatorProjection.Construction.weightFilteredOperatorUnits b.toBasis w) (hHg : Commute H (g.val : L →L[ℝ] L)) :
    FilteredOperatorProjection.Construction.weightBlockOperatorUnitProjection b.toBasis w g = g.val := by
  apply Units.ext
  apply (ContinuousEndMatrixEquiv.Construction.continuousEndMatrix_bijective b.toBasis).1
  exact (FilteredOperatorProjection.Construction.weightBlockOperatorUnitProjection_matrix b.toBasis w g).trans
    (OperatorWeightMatrix.Construction.commuting_operator_weightBlockProjection b w H hH heig (g.val : L →L[ℝ] L) hHg)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.CommutingFilteredUnits.Construction
