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

public import QuaternionKernel.Hyperbolic.Axis

/-!
# Diagonalization of split elements of `SL(2, 𝕜)`
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real

noncomputable section

/-- The trace of a `2 × 2` matrix. -/
def tr2 {𝕜 : Type} [CommRing 𝕜] (g : SL2 𝕜) : 𝕜 := g 0 0 + g 1 1

section Field

variable {𝕜 : Type} [Field 𝕜]

theorem tr2_dg {u : 𝕜} (hu : u ≠ 0) : tr2 (dg u) = u + u⁻¹ := by
  rw [tr2, dg_00 hu, dg_11 hu]

theorem tr2_mul_comm (g h : SL2 𝕜) : tr2 (g * h) = tr2 (h * g) := by
  simp only [tr2, mul_apply]; ring

theorem tr2_conj (g h : SL2 𝕜) : tr2 (h * g * h⁻¹) = tr2 g := by
  rw [tr2_mul_comm, inv_mul_cancel_left]

theorem ne_inv_of_sq_ne_one {u : 𝕜} (hu : u ≠ 0) (h2 : u ^ 2 ≠ 1) : u - u⁻¹ ≠ 0 := by
  intro h
  apply h2
  have : u = u⁻¹ := sub_eq_zero.1 h
  rw [sq]; nth_rewrite 2 [this]; exact mul_inv_cancel₀ hu

theorem conj_eq_of_mul_eq {g h D : SL2 𝕜} (H : g * h = h * D) : g = h * D * h⁻¹ := by
  rw [← H, mul_inv_cancel_right]

/-- An element with distinct eigenvalues `u`, `u⁻¹` is conjugate to `diag(u, u⁻¹)`. -/
theorem exists_conj_dg {g : SL2 𝕜} {u : 𝕜} (hu : u ≠ 0) (h2 : u ^ 2 ≠ 1)
    (htr : tr2 g = u + u⁻¹) : ∃ h : SL2 𝕜, g = h * dg u * h⁻¹ := by
  have hδ := ne_inv_of_sq_ne_one hu h2
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hdet := det2 g
  unfold tr2 at htr
  set v := u⁻¹ with hv
  by_cases hc : g 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hdet
    have hfac : (g 0 0 - u) * (g 0 0 - v) = 0 := by linear_combination g 0 0 * htr - hdet + hinv
    rcases mul_eq_zero.1 hfac with ha | ha
    · have ha : g 0 0 = u := sub_eq_zero.1 ha
      have hd : g 1 1 = v := by linear_combination htr - ha
      set x := g 0 1 / (v - u) with hx
      have hx' : x * (v - u) = g 0 1 := div_mul_cancel₀ _ (sub_ne_zero.2 (sub_ne_zero.1 hδ).symm)
      refine ⟨mk2 1 x 0 1 (by simp), conj_eq_of_mul_eq (ext2 ?_ ?_ ?_ ?_)⟩ <;>
        simp only [mul_apply, mk2_00, mk2_01, mk2_10, mk2_11, dg_00 hu, dg_11 hu, dg_01, dg_10,
          ha, hc, hd, ← hv]
      · ring
      · linear_combination -hx'
      · ring
      · ring
    · have ha : g 0 0 = v := sub_eq_zero.1 ha
      have hd : g 1 1 = u := by linear_combination htr - ha
      set x := g 0 1 / (u - v) with hx
      have hx' : x * (u - v) = g 0 1 := div_mul_cancel₀ _ hδ
      refine ⟨mk2 x (-1) 1 0 (by simp), conj_eq_of_mul_eq (ext2 ?_ ?_ ?_ ?_)⟩ <;>
        simp only [mul_apply, mk2_00, mk2_01, mk2_10, mk2_11, dg_00 hu, dg_11 hu, dg_01, dg_10,
          ha, hc, hd, ← hv]
      · linear_combination -hx'
      · ring
      · ring
      · ring
  · set w := (g 1 0 * (u - v))⁻¹ with hw
    have hw' : w * (g 1 0 * (u - v)) = 1 := inv_mul_cancel₀ (mul_ne_zero hc hδ)
    refine ⟨mk2 (u - g 1 1) ((v - g 1 1) * w) (g 1 0) (g 1 0 * w)
      (by linear_combination hw'), conj_eq_of_mul_eq (ext2 ?_ ?_ ?_ ?_)⟩ <;>
      simp only [mul_apply, mk2_00, mk2_01, mk2_10, mk2_11, dg_00 hu, dg_11 hu, dg_01, dg_10,
        ← hv]
    · linear_combination u * htr - hdet + hinv
    · linear_combination w * (v * htr - hdet + hinv)
    · ring
    · ring

/-- The centralizer of `diag(u, u⁻¹)` with `u² ≠ 1` is the diagonal torus. -/
theorem isDiag_of_commute_dg {u : 𝕜} (hu : u ≠ 0) (h2 : u ^ 2 ≠ 1) {m : SL2 𝕜}
    (hm : m * dg u = dg u * m) : IsDiag m := by
  have hδ := ne_inv_of_sq_ne_one hu h2
  have e1 := congrArg (fun x : SL2 𝕜 => x 0 1) hm
  have e2 := congrArg (fun x : SL2 𝕜 => x 1 0) hm
  simp only [mul_apply, dg_00 hu, dg_11 hu, dg_01, dg_10] at e1 e2
  constructor
  · have : m 0 1 * (u - u⁻¹) = 0 := by linear_combination -e1
    exact (mul_eq_zero.1 this).resolve_right hδ
  · have : m 1 0 * (u - u⁻¹) = 0 := by linear_combination e2
    exact (mul_eq_zero.1 this).resolve_right hδ

/-- Whatever commutes with `h diag(u, u⁻¹) h⁻¹` is diagonalized by the same `h`. -/
theorem exists_conj_dg_of_commute {g h m : SL2 𝕜} {u : 𝕜} (hu : u ≠ 0) (h2 : u ^ 2 ≠ 1)
    (hg : g = h * dg u * h⁻¹) (hm : m * g = g * m) :
    ∃ v : 𝕜, v ≠ 0 ∧ m = h * dg v * h⁻¹ := by
  have hc : h⁻¹ * m * h * dg u = dg u * (h⁻¹ * m * h) := by
    subst hg
    calc h⁻¹ * m * h * dg u = h⁻¹ * (m * (h * dg u * h⁻¹)) * h := by group
      _ = h⁻¹ * (h * dg u * h⁻¹ * m) * h := by rw [hm]
      _ = dg u * (h⁻¹ * m * h) := by group
  have hd := isDiag_of_commute_dg hu h2 hc
  refine ⟨_, hd.ne_zero, ?_⟩
  rw [← hd.eq_dg]; group

end Field

variable {𝕜 : Type} [RCLike 𝕜]

theorem sq_ne_one_of_norm_ne_one {u : 𝕜} (h : ‖u‖ ≠ 1) : u ^ 2 ≠ 1 := by
  rintro hh ; apply h
  have := congrArg norm hh
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- Comparison of the translation length with the trace. -/
theorem abs_tlen_bounds_of_tr {u : 𝕜} (hu : u ≠ 0) :
    exp (|tlen u| / 2) - exp (-(|tlen u| / 2)) ≤ ‖u + u⁻¹‖ ∧
      ‖u + u⁻¹‖ ≤ exp (|tlen u| / 2) + exp (-(|tlen u| / 2)) := by
  have e1 : exp (tlen u / 2) = ‖u‖ := by
    rw [tlen, mul_div_cancel_left₀ _ two_ne_zero, exp_log (norm_pos_iff.2 hu)]
  have e2 : exp (-(tlen u / 2)) = ‖u⁻¹‖ := by rw [exp_neg, e1, norm_inv]
  have key : ∀ a b : 𝕜, ‖a‖ - ‖b‖ ≤ ‖a + b‖ ∧ ‖a + b‖ ≤ ‖a‖ + ‖b‖ := fun a b =>
    ⟨by simpa using norm_sub_norm_le a (-b), norm_add_le a b⟩
  rcases le_total 0 (tlen u) with h | h
  · rw [abs_of_nonneg h, e1, e2]; exact key _ _
  · rw [abs_of_nonpos h, neg_div, neg_neg, e1, e2, add_comm]; exact key _ _

end

end QuaternionKernel.Hyperbolic
