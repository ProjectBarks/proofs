/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrthogonalSymmetricExponential.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrthogonalSymmetricExponential.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.SpectralOperatorExponential
public import ThinPart.BorelHarishChandra.OrthogonalBracketUnitCompactness

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Orthogonal Symmetric Exponential -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OrthogonalSymmetricExponential.Construction

noncomputable section

/-! The only orthogonal exponential of a real symmetric operator
is the identity, and its symmetric logarithm is zero. -/

open NormedSpace

theorem symmetric_exponential_orthogonal_eq_zero
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    (A : L →L[ℝ] L) (hA : A.toLinearMap.IsSymmetric)
    (horth : ∀ x y, inner ℝ (exp A x) (exp A y) = inner ℝ x y) : A = 0 := by
  let b := hA.eigenvectorBasis rfl
  let w := hA.eigenvalues rfl
  have heig (i : Fin (Module.finrank ℝ L)) : A (b i) = w i • b i := hA.apply_eigenvectorBasis rfl i
  have hw (i : Fin (Module.finrank ℝ L)) : w i = 0 := by
    have he : exp A (b i) = Real.exp (w i) • b i := SpectralOperatorExponential.Construction.exp_apply_eigenbasis b.toBasis w A heig i
    have h := horth (b i) (b i)
    rw [he] at h
    simp only [real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite, ite_true, mul_one] at h
    have he₁ : Real.exp (w i) = 1 := by nlinarith [Real.exp_pos (w i)]
    exact Real.exp_injective (he₁.trans Real.exp_zero.symm)
  have hz : A.toLinearMap = 0 := by
    apply b.toBasis.ext
    intro i
    change A (b i) = 0
    rw [heig, hw, zero_smul]
  apply ContinuousLinearMap.ext
  intro x
  exact DFunLike.congr_fun hz x

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OrthogonalSymmetricExponential.Construction
