/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/AdjointExponentialConjugation.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/AdjointExponentialConjugation.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bilinear.DerivationExponential

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Adjoint Exponential Conjugation -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.AdjointExponentialConjugation.Construction

noncomputable section

/-! The exponential of a represented commutator operator is matrix
conjugation by the exponential in the ambient algebra. -/

open scoped Classical
open NormedSpace

theorem exp_represented_commutator
    {L A : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (i : L →L[ℝ] A) (D : L →L[ℝ] L) (a : A)
    (hD : ∀ x, i (D x) = a * i x - i x * a) (x : L) :
    i (exp D x) = exp a * i x * exp (-a) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let : NormedAlgebra ℚ (L →L[ℝ] L) := NormedAlgebra.restrictScalars ℚ ℝ (L →L[ℝ] L)
  let F : ℝ → A := fun t => exp (t • (-a)) * i (exp (t • D) x) * exp (t • a)
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    have hl := hasDerivAt_exp_smul_const (-a) t
    have hm := i.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const' D t).clm_apply (hasDerivAt_const t x))
    have hr := hasDerivAt_exp_smul_const' a t
    have hf := (hl.mul hm).mul hr
    convert! hf using 1
    simp only [mul_apply_eq_comp, map_zero, add_zero, Function.comp_apply, Pi.mul_apply]
    rw [hD]
    noncomm_ring
  have hc : F 1 = F 0 := is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  have hi : exp a * exp (-a) = (1 : A) := by
    rw [← exp_add_of_commute (Commute.refl a).neg_right, add_neg_cancel, exp_zero]
  have he := congrArg (fun z => exp a * z * exp (-a)) hc
  simp only [F, one_smul, zero_smul, exp_zero, one_apply_eq_self,
    one_mul, mul_one, ← mul_assoc, hi] at he
  simpa only [mul_assoc, hi, mul_one] using he

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.AdjointExponentialConjugation.Construction
