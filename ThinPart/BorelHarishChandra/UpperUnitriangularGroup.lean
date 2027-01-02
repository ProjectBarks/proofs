/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UpperUnitriangularGroup.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UpperUnitriangularGroup.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UpperUnitriangularMatrices
public import ThinPart.BorelHarishChandra.FilteredMatrixUnitProjection

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Upper Unitriangular Group -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.UpperUnitriangularGroup.Construction

noncomputable section

/-! The standard upper unitriangular group preserves every decreasing
weight filtration; its weight-block projection is unitriangular. -/

open scoped Classical

def upperUnitriangularMatrixGroup (n : ℕ) : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ where
  carrier := {g | UpperUnitriangularMatrices.Construction.IsUpperUnitriangular g.val}
  one_mem' := ⟨Matrix.blockTriangular_one, fun i => Matrix.one_apply_eq i⟩
  mul_mem' := fun hg hh => hg.mul hh
  inv_mem' {g} hg := hg.unit_inv g

theorem upperUnitriangularMatrixGroup_isClosed (n : ℕ) :
    IsClosed (upperUnitriangularMatrixGroup n : Set (Matrix (Fin n) (Fin n) ℝ)ˣ) :=
  (UpperUnitriangularMatrices.Construction.isClosed_upper_unitriangular n).preimage Units.continuous_val

theorem upper_triangular_ordered_weight_filtered {n : ℕ}
    (w : Fin n → ℝ) (hw : Antitone w) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsUpperTriangular) : Matrix.BlockTriangular (α := OrderDual ℝ) M w := by
  intro i j hij
  have hji : j < i := by
    by_contra hn
    exact (not_lt_of_ge (hw (le_of_not_gt hn))) hij
  exact hM hji

def upperUnitriangularFilteredHom {n : ℕ} (w : Fin n → ℝ) (hw : Antitone w) :
    upperUnitriangularMatrixGroup n →* FilteredMatrixUnitProjection.Construction.weightFilteredMatrixUnits w :=
  Subgroup.inclusion (by
    intro g hg
    exact ⟨upper_triangular_ordered_weight_filtered w hw g.val hg.1,
      upper_triangular_ordered_weight_filtered w hw (g⁻¹).val (hg.unit_inv g).1⟩)

theorem weightBlockProjection_upper_unitriangular {n : ℕ} (w : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : UpperUnitriangularMatrices.Construction.IsUpperUnitriangular M) :
    UpperUnitriangularMatrices.Construction.IsUpperUnitriangular (Weight.BlockProjection.Construction.weightBlockProjection w M) := by
  constructor
  · intro i j hij
    rw [Weight.BlockProjection.Construction.weightBlockProjection_apply, hM.1 hij]
    split_ifs <;> rfl
  · intro i
    rw [Weight.BlockProjection.Construction.weightBlockProjection_apply, ite_eq_left rfl, hM.2 i]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.UpperUnitriangularGroup.Construction
