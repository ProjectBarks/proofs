/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Finite/ExponentialDerivativeUnipotent.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Finite/ExponentialDerivativeUnipotent.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.CommutingNilpotentPolynomials
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Exponential Derivative Unipotent -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Finite.ExponentialDerivativeUnipotent.Construction

noncomputable section

/-! At a nilpotent element, the derivative of every sufficiently long
truncated exponential is a unipotent endomorphism of the ambient algebra. -/

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem finiteExponentialDerivative_toLinearMap (m : ℕ) (X : A) :
    (ExponentialDerivative.Construction.finiteExponentialDerivative m X).toLinearMap =
      CommutingNilpotentPolynomials.Construction.exponentialDerivativePolynomial m (LinearMap.mulLeft ℝ X) (LinearMap.mulRight ℝ X) := by
  ext Y
  change ExponentialDerivative.Construction.finiteExponentialDerivative m X Y = _
  rw [ExponentialDerivative.Construction.finiteExponentialDerivative_apply]
  simp only [CommutingNilpotentPolynomials.Construction.exponentialDerivativePolynomial, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, Module.End.mul_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

theorem finiteExponentialDerivative_unipotent (m : ℕ) (X : A) (hX : IsNilpotent X) :
    IsNilpotent ((ExponentialDerivative.Construction.finiteExponentialDerivative (m + 2) X).toLinearMap - 1) := by
  rw [finiteExponentialDerivative_toLinearMap]
  apply CommutingNilpotentPolynomials.Construction.exponentialDerivativePolynomial_unipotent
  · ext Y
    exact (mul_assoc X Y X).symm
  · obtain ⟨k, hk⟩ := hX
    exact ⟨k, by rw [LinearMap.pow_mulLeft, hk, LinearMap.mulLeft_zero_eq_zero]⟩
  · obtain ⟨k, hk⟩ := hX
    exact ⟨k, by rw [LinearMap.pow_mulRight, hk, LinearMap.mulRight_zero_eq_zero]⟩

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Finite.ExponentialDerivativeUnipotent.Construction
