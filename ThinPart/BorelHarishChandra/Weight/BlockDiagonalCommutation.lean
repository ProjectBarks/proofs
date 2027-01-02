/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Weight/BlockDiagonalCommutation.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Weight/BlockDiagonalCommutation.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Weight.BlockProjection
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Block Diagonal Commutation -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Weight.BlockDiagonalCommutation.Construction

noncomputable section

/-! Equal-weight blocks commute with every diagonal matrix whose
entries are constant on those weight blocks. -/

open scoped Classical

theorem weightBlockProjection_commutes_diagonal
    {n : ℕ} (w a : Fin n → ℝ) (ha : ∀ i j, w i = w j → a i = a j)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Commute (BlockProjection.Construction.weightBlockProjection w M) (Matrix.diagonal a) := by
  change BlockProjection.Construction.weightBlockProjection w M * Matrix.diagonal a = Matrix.diagonal a * BlockProjection.Construction.weightBlockProjection w M
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, BlockProjection.Construction.weightBlockProjection_apply]
  by_cases hij : w i = w j
  · rw [ite_eq_left hij, ha i j hij, mul_comm]
  · rw [ite_eq_right hij, zero_mul, mul_zero]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Weight.BlockDiagonalCommutation.Construction
