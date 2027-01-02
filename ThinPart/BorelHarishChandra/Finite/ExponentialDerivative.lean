/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Finite/ExponentialDerivative.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Finite/ExponentialDerivative.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.NilpotentExponentialPolynomial
public import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Exponential Derivative -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Finite.ExponentialDerivative.Construction

noncomputable section

/-! The strict derivative of the finite exponential polynomial,
valid in a noncommutative real normed algebra. -/

open scoped RightActions

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def finiteExponentialPolynomial (m : ℕ) (X : A) : A :=
  ∑ n ∈ Finset.range m, (n.factorial⁻¹ : ℝ) • X ^ n

def finiteExponentialDerivative (m : ℕ) (X : A) : A →L[ℝ] A :=
  ∑ n ∈ Finset.range m, (n.factorial⁻¹ : ℝ) •
    ∑ i ∈ Finset.range n, X ^ (n.pred - i) •> ContinuousLinearMap.id ℝ A <• X ^ i

theorem hasStrictFDerivAt_finiteExponentialPolynomial (m : ℕ) (X : A) :
    HasStrictFDerivAt (finiteExponentialPolynomial m) (finiteExponentialDerivative m X) X := by
  apply HasStrictFDerivAt.fun_sum
  intro n _
  exact (hasStrictFDerivAt_pow' (𝕜 := ℝ) n).const_smul (n.factorial⁻¹ : ℝ)

theorem finiteExponentialDerivative_apply (m : ℕ) (X Y : A) :
    finiteExponentialDerivative m X Y =
      ∑ n ∈ Finset.range m, (n.factorial⁻¹ : ℝ) •
        ∑ i ∈ Finset.range n, X ^ (n.pred - i) * Y * X ^ i := by
  simp only [finiteExponentialDerivative, sum_apply, smul_apply]
  rfl

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Finite.ExponentialDerivative.Construction
