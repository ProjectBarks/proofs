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

public import Fried.Contracts

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option linter.all false

namespace Fried.Pankau

open Polynomial Finset
open scoped ComplexConjugate

/-- The conjugates of `lam` as a finite set. -/
noncomputable def conjs (lam : ℝ) : Finset ℂ := ((minpoly ℚ lam).aroots ℂ).toFinset

lemma mem_conjs {lam : ℝ} (h : IsIntegral ℚ lam) {z : ℂ} : z ∈ conjs lam ↔ IsConj lam z := by
  simp [conjs, IsConj, mem_aroots, minpoly.ne_zero h]

lemma card_conjs {lam : ℝ} (h : IsIntegral ℚ lam) : (conjs lam).card = degree lam := by
  rw [conjs, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_aroots_eq_natDegree, degree]
  exact nodup_roots ((minpoly.irreducible h).separable.map)

lemma conj_self (lam : ℝ) : IsConj lam (lam : ℂ) := by
  unfold IsConj
  have := aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) lam (minpoly ℚ lam)
  rw [minpoly.aeval, map_zero] at this
  exact this

lemma conj_conj {lam : ℝ} {z : ℂ} (hz : IsConj lam z) : IsConj lam (conj z) := by
  unfold IsConj at *
  have := aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom z (minpoly ℚ lam)
  rw [hz, map_zero] at this
  exact this

lemma minpoly_conj {lam : ℝ} (h : IsIntegral ℚ lam) {z : ℂ} (hz : IsConj lam z) :
    minpoly ℚ z = minpoly ℚ lam :=
  (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h) hz (minpoly.monic h)).symm

/-- A rational polynomial relation transfers between conjugates. -/
lemma transfer {lam : ℝ} (h : IsIntegral ℚ lam) {z w : ℂ} (hz : IsConj lam z) (hw : IsConj lam w)
    (p : ℚ[X]) (hp : aeval z p = 0) : aeval w p = 0 := by
  have hd := minpoly.dvd ℚ z hp
  rw [minpoly_conj h hz] at hd
  exact aeval_eq_zero_of_dvd_aeval_eq_zero hd hw

lemma conj_ne_zero {lam : ℝ} (h : IsIntegral ℚ lam) (h0 : lam ≠ 0) {z : ℂ} (hz : IsConj lam z) :
    z ≠ 0 := by
  rintro rfl
  have := transfer h hz (conj_self lam) X (by simp)
  simp at this
  exact h0 this

lemma conj_ne_pm_one {lam : ℝ} (h : IsIntegral ℚ lam) (hl : 1 < lam) {z : ℂ} (hz : IsConj lam z) :
    z ^ 2 ≠ 1 := by
  intro e
  have := transfer h hz (conj_self lam) (X ^ 2 - 1) (by simp [e])
  have : ((lam ^ 2 - 1 : ℝ) : ℂ) = 0 := by simpa using this
  have : lam ^ 2 - 1 = 0 := by exact_mod_cast this
  nlinarith

/-- If one conjugate has its inverse among the conjugates, all do. -/
lemma conj_inv {lam : ℝ} (h : IsIntegral ℚ lam) (h0 : lam ≠ 0) {z : ℂ} (hz : IsConj lam z)
    (hzi : IsConj lam z⁻¹) {w : ℂ} (hw : IsConj lam w) : IsConj lam w⁻¹ := by
  have hz0 := conj_ne_zero h h0 hz
  have hw0 := conj_ne_zero h h0 hw
  have key : ∀ x : ℂ, x ≠ 0 → (aeval x (minpoly ℚ lam).reverse = 0 ↔ IsConj lam x⁻¹) := by
    intro x hx
    letI := invertibleOfNonzero (inv_ne_zero hx)
    have := eval₂_reverse_mul_pow (algebraMap ℚ ℂ) x⁻¹ (minpoly ℚ lam)
    rw [invOf_eq_inv, inv_inv] at this
    unfold IsConj
    rw [aeval_def, aeval_def, ← this]
    simp [hx]
  exact (key w hw0).1 (transfer h hz hw _ ((key z hz0).2 hzi))

lemma inv_eq_conj {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = conj z := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp

lemma norm_ofReal_pos {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

end Fried.Pankau
