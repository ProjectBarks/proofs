/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NilpotentExponentialUnipotent.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NilpotentExponentialUnipotent.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.CommutingNilpotentPolynomials

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Nilpotent Exponential Unipotent -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.NilpotentExponentialUnipotent.Construction

noncomputable section

/-! The analytic exponential of a nilpotent element is unipotent. -/

open NormedSpace

theorem nilpotent_exponential_sub_one
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (X : A) (hX : IsNilpotent X) : IsNilpotent (exp X - 1) := by
  obtain ⟨m, hm⟩ := hX
  rw [NilpotentExponentialPolynomial.Construction.exp_eq_finite_sum_of_pow_eq_zero X (m + 1) (pow_eq_zero_of_le (by omega) hm),
    Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
  apply Commute.isNilpotent_sum
  · intro n _
    exact (IsNilpotent.pow_of_pos ⟨m, hm⟩ (Nat.succ_ne_zero n)).smul _
  · intro n k _ _
    exact ((Commute.pow_pow_self X (n + 1) (k + 1)).smul_left _).smul_right _

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.NilpotentExponentialUnipotent.Construction
