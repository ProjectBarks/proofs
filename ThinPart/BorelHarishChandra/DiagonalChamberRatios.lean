/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/DiagonalChamberRatios.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/DiagonalChamberRatios.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.StandardSiegelMatrix
public import Mathlib.Order.Fin.Basic

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Diagonal Chamber Ratios -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.DiagonalChamberRatios.Construction

noncomputable section

/-! Adjacent diagonal bounds in the lattice-reduction chamber give
uniform bounds for every upper-triangular conjugation ratio. -/

theorem positive_gap_chain_bound {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (hstep : ∀ i j, i.val + 1 = j.val → d i ≤ 2 * d j)
    (i j : Fin n) (hij : i ≤ j) : d i ≤ (2 : ℝ) ^ n * d j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hm : Monotone (fun r : Fin (n + 1) => (2 : ℝ) ^ r.val * d r) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro r
      have he := mul_le_mul_of_nonneg_left (hstep r.castSucc r.succ rfl)
        (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) r.val)
      simpa only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_assoc] using he
    calc
      d i ≤ (2 : ℝ) ^ i.val * d i := by
        exact le_mul_of_one_le_left (hd i).le (one_le_pow₀ (by norm_num))
      _ ≤ (2 : ℝ) ^ j.val * d j := hm hij
      _ ≤ (2 : ℝ) ^ (n + 1) * d j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j.isLt.le) (hd j).le

theorem positive_gap_chain_ratio {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (hstep : ∀ i j, i.val + 1 = j.val → d i ≤ 2 * d j)
    (i j : Fin n) (hij : i ≤ j) : d i / d j ≤ (2 : ℝ) ^ n :=
  (div_le_iff₀ (hd j)).mpr (positive_gap_chain_bound d hd hstep i j hij)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.DiagonalChamberRatios.Construction
