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

public import SuperApproximation.Definitions

/-!
# From a bound on the quadratic form to a spectral gap

Let `T` be a symmetric contraction of a complex Hilbert space fixing a unit vector `e`, with
`re ⟪T f, f⟫ ≤ (1 - c) ‖f‖²` for `f ⟂ e`. Then no `l ∈ (1 - c, 1)` lies in the spectrum of `T`,
and `(1 + T)/2` contracts `eᗮ`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A symmetric operator bounded below is invertible. -/
theorem isUnit_of_symm_of_bound (A : E →L[ℂ] E) (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ)
    {K : ℝ} (hK : ∀ x, ‖x‖ ≤ K * ‖A x‖) : IsUnit A := by
  have hanti := A.antilipschitz_of_bound (K := K.toNNReal) fun x =>
    (hK x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg _))
  have hinj : Function.Injective A := hanti.injective
  have hcl : IsClosed (LinearMap.range (A : E →ₗ[ℂ] E) : Set E) :=
    hanti.isClosed_range A.uniformContinuous
  have := hcl.completeSpace_coe
  have hsurj : Function.Surjective A := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff,
      Submodule.eq_bot_iff]
    intro v hv
    have h1 : ⟪A (A v), v⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hv _ ⟨A v, rfl⟩
    rw [hA, inner_self_eq_zero] at h1
    exact hinj (by rw [h1, map_zero])
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj, hsurj⟩

theorem re_inner_self (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- The component of `x` orthogonal to the unit vector `e`. -/
def perp (e x : E) : E := x - ⟪e, x⟫_ℂ • e

theorem inner_perp {e : E} (he : ‖e‖ = 1) (x : E) : ⟪e, perp e x⟫_ℂ = 0 := by
  rw [perp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]; simp

theorem decomp (e x : E) : x = ⟪e, x⟫_ℂ • e + perp e x := by simp [perp]

theorem norm_sq_add_orth {u v : E} (h : ⟪u, v⟫_ℂ = 0) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [@norm_add_sq ℂ, h]; simp

/-- Hypotheses of the abstract gap lemma. -/
structure GapData (T : E →L[ℂ] E) (e : E) (c : ℝ) : Prop where
  norm_e : ‖e‖ = 1
  symm : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
  contr : ∀ x, ‖T x‖ ≤ ‖x‖
  fix : T e = e
  pos : 0 < c
  le_one : c ≤ 1
  gap : ∀ x, ⟪e, x⟫_ℂ = 0 → (⟪T x, x⟫_ℂ).re ≤ (1 - c) * ‖x‖ ^ 2

variable {T : E →L[ℂ] E} {e : E} {c : ℝ}

theorem GapData.orth (H : GapData T e c) {x : E} (hx : ⟪e, x⟫_ℂ = 0) : ⟪e, T x⟫_ℂ = 0 := by
  rw [← H.symm, H.fix, hx]

/-- The lazy operator contracts the orthogonal complement of `e`. -/
theorem GapData.lazy (H : GapData T e c) {x : E} (hx : ⟪e, x⟫_ℂ = 0) :
    ‖(1 / 2 : ℂ) • (x + T x)‖ ≤ (1 - c / 4) * ‖x‖ := by
  have h1 := H.gap x hx
  have h2 := H.contr x
  have h3 : ‖x + T x‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, T x⟫_ℂ).re + ‖T x‖ ^ 2 := norm_add_sq (𝕜 := ℂ) _ _
  rw [← H.symm] at h3
  have h4 : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hc := H.pos
  have hc1 := H.le_one
  have h5 : ‖x + T x‖ ≤ 2 * ((1 - c / 4) * ‖x‖) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (mul_nonneg (by linarith) (norm_nonneg _)))
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg ‖x‖)]
  rw [norm_smul]
  norm_num
  linarith

/-- No point of `(1 - c, 1)` lies in the spectrum. -/
theorem GapData.spectrum_le (H : GapData T e c) {l : ℝ} (hl : l ∈ spectrum ℝ T) (hl1 : l < 1) :
    l ≤ 1 - c := by
  by_contra hlt
  push Not at hlt
  apply hl
  set A : E →L[ℂ] E := algebraMap ℝ (E →L[ℂ] E) l - T with hAdef
  have hA : ∀ x, A x = (l : ℂ) • x - T x := fun x => by
    simp [hAdef, Algebra.algebraMap_eq_smul_one]
  have hsymm : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y => by
    rw [hA, hA, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, H.symm]
  set δ := min (l - (1 - c)) (1 - l) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ l - (1 - c) := min_le_left _ _
  have hδ2 : δ ≤ 1 - l := min_le_right _ _
  refine isUnit_of_symm_of_bound A hsymm (K := δ⁻¹) fun x => ?_
  rw [inv_mul_eq_div, le_div_iff₀ hδ0, mul_comm]
  set a := ⟪e, x⟫_ℂ
  set y := perp e x with hy
  have hy0 : ⟪e, y⟫_ℂ = 0 := inner_perp H.norm_e x
  have hx : x = a • e + y := decomp e x
  have hAy0 : ⟪e, A y⟫_ℂ = 0 := by
    rw [hA, inner_sub_right, inner_smul_right, H.orth hy0, hy0]; simp
  have hAe : A e = ((l : ℂ) - 1) • e := by rw [hA, H.fix, sub_smul, one_smul]
  have h1 : δ * ‖y‖ ≤ ‖A y‖ := by
    have h2 : (⟪A y, y⟫_ℂ).re = l * ‖y‖ ^ 2 - (⟪T y, y⟫_ℂ).re := by
      rw [hA, inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
        Complex.re_ofReal_mul, re_inner_self]
    have h3 : (⟪A y, y⟫_ℂ).re ≤ ‖A y‖ * ‖y‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    have h4 := H.gap y hy0
    have h5 : δ * ‖y‖ * ‖y‖ ≤ ‖A y‖ * ‖y‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hδ1 (sq_nonneg ‖y‖)]
    rcases (norm_nonneg y).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h5 h0
  have h6 : δ * ‖a • e‖ ≤ ‖A (a • e)‖ := by
    rw [map_smul, hAe, norm_smul, norm_smul, norm_smul, H.norm_e,
      show (l : ℂ) - 1 = ((l - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonpos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hδ2 (norm_nonneg a)]
  have h7 : ‖x‖ ^ 2 = ‖a • e‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [hx]; exact norm_sq_add_orth (by rw [inner_smul_left, hy0, mul_zero])
  have h8 : ‖A x‖ ^ 2 = ‖A (a • e)‖ ^ 2 + ‖A y‖ ^ 2 := by
    rw [hx, map_add]
    exact norm_sq_add_orth (by rw [map_smul, hAe, inner_smul_left, inner_smul_left, hAy0]; simp)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h9 := pow_le_pow_left₀ (by positivity) h1 2
  have h10 := pow_le_pow_left₀ (by positivity) h6 2
  rw [mul_pow, h7, h8]
  linarith

/-- It suffices to check the gap on a dense set. -/
theorem gap_of_dense {D : Set E} (hD : Dense D) (he : ‖e‖ = 1)
    (h : ∀ x ∈ D, (⟪T (perp e x), perp e x⟫_ℂ).re ≤ (1 - c) * ‖perp e x‖ ^ 2)
    {x : E} (hx : ⟪e, x⟫_ℂ = 0) : (⟪T x, x⟫_ℂ).re ≤ (1 - c) * ‖x‖ ^ 2 := by
  have hp : Continuous (perp e) := by unfold perp; fun_prop
  have hcl : IsClosed {x | (⟪T (perp e x), perp e x⟫_ℂ).re ≤ (1 - c) * ‖perp e x‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have : x ∈ {x | (⟪T (perp e x), perp e x⟫_ℂ).re ≤ (1 - c) * ‖perp e x‖ ^ 2} :=
    (hcl.closure_subset_iff.2 h) (hD x)
  have e1 : perp e x = x := by rw [perp, hx, zero_smul, sub_zero]
  simpa only [Set.mem_ofPred_eq, e1] using this

end

end Expansion
