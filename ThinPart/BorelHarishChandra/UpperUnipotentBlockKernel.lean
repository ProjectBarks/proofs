/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UpperUnipotentBlockKernel.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UpperUnipotentBlockKernel.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UpperUnipotentBlockRetraction
public import ThinPart.BorelHarishChandra.Weight.ProjectionKernel

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Upper Unipotent Block Kernel -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.UpperUnipotentBlockKernel.Construction

noncomputable section

/-! The equal-weight block retraction has precisely the strict
weight-raising kernel and the equal-weight block image. -/

open scoped Classical

theorem upperUnitriangularBlockProjection_kernel_iff {n : ℕ}
    (w : Fin n → ℝ) (hw : Antitone w) (g : UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup n) :
    g ∈ (UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection w hw).ker ↔
      ∀ i j, w i ≤ w j → (g.val.val - 1) i j = 0 := by
  constructor
  · intro hg
    have he : Weight.BlockProjection.Construction.weightBlockProjection w g.val.val = 1 :=
      congrArg (fun x : UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup n => x.val.val) hg
    exact Weight.ProjectionKernel.Construction.matrix_filtered_projection_sub_one w g.val.val
      (UpperUnitriangularGroup.Construction.upper_triangular_ordered_weight_filtered w hw g.val.val g.property.1) he
  · intro hg
    change UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection w hw g = 1
    apply Subtype.ext
    apply Units.ext
    ext i j
    change Weight.BlockProjection.Construction.weightBlockProjection w g.val.val i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [Weight.BlockProjection.Construction.weightBlockProjection_apply]
    by_cases hij : w i = w j
    · rw [ite_eq_left hij]
      exact sub_eq_zero.mp (hg i j hij.le)
    · rw [ite_eq_right hij, Matrix.one_apply_ne (fun he => hij (congrArg w he))]

theorem upperUnitriangularBlockProjection_range_iff {n : ℕ}
    (w : Fin n → ℝ) (hw : Antitone w) (g : UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup n) :
    g ∈ (UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection w hw).range ↔
      ∀ i j, w i ≠ w j → g.val.val i j = 0 := by
  constructor
  · rintro ⟨h, rfl⟩ i j hij
    rw [UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection_val, Weight.BlockProjection.Construction.weightBlockProjection_apply, ite_eq_right hij]
  · intro hg
    refine ⟨g, ?_⟩
    apply Subtype.ext
    apply Units.ext
    ext i j
    change Weight.BlockProjection.Construction.weightBlockProjection w g.val.val i j = g.val.val i j
    rw [Weight.BlockProjection.Construction.weightBlockProjection_apply]
    by_cases hij : w i = w j
    · rw [ite_eq_left hij]
    · rw [ite_eq_right hij, hg i j hij]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.UpperUnipotentBlockKernel.Construction
