/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NormalizeOrthogonalBasis.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NormalizeOrthogonalBasis.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.FinSuccessorBasisLift
public import Mathlib.LinearAlgebra.Basis.SMul

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Normalize Orthogonal Basis -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.NormalizeOrthogonalBasis.Construction

noncomputable section

/-! Normalize an orthogonal basis while retaining its positive
diagonal scaling factors. -/

open _root_.Module

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

omit [Fintype ι] in
theorem orthogonal_basis_normalized_orthonormal (b : Basis ι ℝ E)
    (hb : Pairwise (fun i j => inner ℝ (b i) (b j) = 0)) :
    Orthonormal ℝ (fun i => ‖b i‖⁻¹ • b i) := by
  constructor
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (b.ne_zero i))]
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, hb hij, mul_zero, mul_zero]

def normalizedOrthogonalBasis (b : Basis ι ℝ E)
    (hb : Pairwise (fun i j => inner ℝ (b i) (b j) = 0)) : OrthonormalBasis ι ℝ E :=
  (b.isUnitSMul (fun i => isUnit_iff_ne_zero.mpr
    (inv_ne_zero (norm_ne_zero_iff.mpr (b.ne_zero i))))).toOrthonormalBasis (by
      convert orthogonal_basis_normalized_orthonormal b hb using 1
      funext i
      exact Basis.isUnitSMul_apply _ i)

theorem normalizedOrthogonalBasis_apply (b : Basis ι ℝ E)
    (hb : Pairwise (fun i j => inner ℝ (b i) (b j) = 0)) (i : ι) :
    normalizedOrthogonalBasis b hb i = ‖b i‖⁻¹ • b i := by
  simp [normalizedOrthogonalBasis, Basis.coe_toOrthonormalBasis, Basis.isUnitSMul_apply]

theorem orthogonalBasis_eq_norm_smul_normalized (b : Basis ι ℝ E)
    (hb : Pairwise (fun i j => inner ℝ (b i) (b j) = 0)) (i : ι) :
    b i = ‖b i‖ • normalizedOrthogonalBasis b hb i := by
  rw [normalizedOrthogonalBasis_apply, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (b.ne_zero i)), one_smul]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.NormalizeOrthogonalBasis.Construction
