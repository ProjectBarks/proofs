/-
Copyright 2026 Brandon Barker.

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

public import SuperApproximation.Algebraic.Morph

/-!
# Descent of polynomials from `ℚ̄` to `ℚ`

Applying a `ℚ`-linear form to the coefficients of a polynomial over `ℚ̄` gives a rational
polynomial whose values at rational points are the images of the values.
-/

@[expose] public section

set_option linter.all false

namespace ModelSetup

open SuperApproximation Shared MvPolynomial

set_option linter.unusedSectionVars false

noncomputable section

/-- Apply a `ℚ`-linear form to the coefficients. -/
def projP {σ : Type*} (φ : Qbar →ₗ[ℚ] ℚ) (f : MvPolynomial σ Qbar) : MvPolynomial σ ℚ :=
  ∑ e ∈ f.support, monomial e (φ (f.coeff e))

theorem eval_projP {σ : Type*} (φ : Qbar →ₗ[ℚ] ℚ) (f : MvPolynomial σ Qbar) (x : σ → ℚ) :
    eval x (projP φ f) = φ (eval (fun i => algebraMap ℚ Qbar (x i)) f) := by
  rw [projP, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, mul_comm (f.coeff e), mul_comm (φ _)]
  have : (∏ i ∈ e.support, algebraMap ℚ Qbar (x i) ^ e i) =
      algebraMap ℚ Qbar (e.prod fun n e => x n ^ e) := by
    simp [Finsupp.prod]
  rw [this, eq_ratCast, ← Rat.smul_def, map_smul, smul_eq_mul]

theorem exists_dual_ne {a : Qbar} (ha : a ≠ 0) : ∃ φ : Qbar →ₗ[ℚ] ℚ, φ a ≠ 0 := by
  by_contra h
  push Not at h
  exact ha ((Module.forall_dual_apply_eq_zero_iff ℚ a).1 h)

/-- Rational polynomials in the matrix entries. -/
abbrev QPoly (d : ℕ) := MvPolynomial (Fin d × Fin d) ℚ

/-- Evaluation at a rational matrix. -/
def evQ {d : ℕ} (A : QMat d) : QPoly d →+* ℚ := eval fun ij => A ij.1 ij.2

theorem evQ_projP {d : ℕ} (φ : Qbar →ₗ[ℚ] ℚ) (f : Poly d) (A : QMat d) :
    evQ A (projP φ f) = φ (evM (toMB A) f) := eval_projP φ f fun ij => A ij.1 ij.2

/-- A rational point outside the closure of a set of rational points is separated from it by
a rational polynomial. -/
theorem exists_qsep {d : ℕ} {X : Set (GL (Fin d) ℚ)} {g : GL (Fin d) ℚ}
    (hg : toBar g ∉ zariskiClosure (toBar '' X)) :
    ∃ f : QPoly d, (∀ x ∈ X, evQ (x : QMat d) f = 0) ∧ evQ (g : QMat d) f ≠ 0 := by
  obtain ⟨f, hf, hgf⟩ := exists_sep (zclosed_zcl (toBar '' X)) hg
  obtain ⟨φ, hφ⟩ := exists_dual_ne hgf
  refine ⟨projP φ f, fun x hx => ?_, fun h => hφ ((evQ_projP φ f _).symm.trans h)⟩
  rw [evQ_projP]
  have : evM (toMB (x : QMat d)) f = 0 := hf (toBar x) (subset_zcl (toBar '' X) ⟨x, hx, rfl⟩)
  rw [this, map_zero]

/-- Clearing denominators of a rational polynomial. -/
theorem exists_int_poly {σ : Type*} (f : MvPolynomial σ ℚ) :
    ∃ (F : MvPolynomial σ ℤ) (c : ℚ), c ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) F = C c * f := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (f.support.image fun e => f.coeff e)
  choose! z hz using hb
  refine ⟨∑ e ∈ f.support, monomial e (z (f.coeff e)), ((b : ℤ) : ℚ), ?_, ?_⟩
  · exact_mod_cast nonZeroDivisors.coe_ne_zero b
  · conv_rhs => rw [f.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [map_monomial, C_mul_monomial]
    congr 1
    have := hz _ (Finset.mem_image_of_mem _ he)
    rw [← zsmul_eq_mul]
    exact this

end

end ModelSetup
