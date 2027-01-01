/-
Original code: Peter W. Murphy, The Boundaries of Class (2026),
https://github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache License 2.0.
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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
-- Adapted from github.com/DrMurphyIsIn/boundaries-of-class (commit d7d82c36, Apache-2.0), file ELEM/Size/Leibniz.lean.
-- Changes: module and namespace names, linter options.
-- This file was also given a `module` header and its declarations were made public.

/-!
# Size.Leibniz: the row-wise Leibniz bound for a complex determinant

We replace the companion's Hadamard step (companion (11);
twinheterodox/tenth-discriminant, companions/elementary, commit 64694aae) by the cruder Leibniz bound
`|det A| ≤ N! ∏_i b_i` when every entry of row `i` has modulus at most `b_i`. Mathlib's
`Matrix.det_le` (LinearAlgebra/Matrix/AbsoluteValue.lean) is the uniform version (one bound for all
entries); the proof below follows the same route through `Matrix.det_apply`, keeping one bound per
row, and uses that a permutation meets every row exactly once.
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Zeta.Det.Size

open Matrix Equiv Finset

/-- **Row-wise Leibniz bound.** If every entry of row `i` of a square complex matrix has norm at
most `b i`, then `‖det A‖ ≤ (card n)! * ∏ i, b i`. -/
theorem norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end CubicSupply.Zeta.Det.Size
end
