/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/ExponentialDiagonals.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/ExponentialDiagonals.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.SignedPermutationMatrices
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Exponential Diagonals -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Compact.ExponentialDiagonals.Construction

noncomputable section

/-! Bounded logarithmic diagonals exponentiate into a compact
subset of the positive diagonal matrix units. -/

open scoped _root_.Matrix.Norms.Operator

def exponentialDiagonalMatrixUnit {n : ℕ} (x : Fin n → ℝ) : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  SignedPermutationMatrices.Construction.nonzeroDiagonalMatrixUnit (fun i => Real.exp (x i)) (fun i => Real.exp_ne_zero (x i))

theorem exponentialDiagonalMatrixUnit_continuous (n : ℕ) :
    Continuous (exponentialDiagonalMatrixUnit (n := n)) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous (fun x : Fin n → ℝ => Matrix.diagonal (fun i => Real.exp (x i)))
  exact (continuous_pi (fun i => Real.continuous_exp.comp (continuous_apply i))).matrix_diagonal

theorem compact_exponential_diagonals (n : ℕ) (c : ℝ) :
    IsCompact (exponentialDiagonalMatrixUnit ''
      Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) c)) :=
  (isCompact_univ_pi (fun _ => isCompact_Icc)).image (exponentialDiagonalMatrixUnit_continuous n)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Compact.ExponentialDiagonals.Construction
