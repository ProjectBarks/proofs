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

public import QuaternionKernel.Hyperbolic.Diag
public import QuaternionKernel.Hyperbolic.Space

/-!
# Split tori in `SL(2, 𝕜)` and their axes
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real

noncomputable section

section Field

variable {𝕜 : Type} [Field 𝕜]

/-- A root of `Z² - τ Z + 1` from a square root of the discriminant. -/
theorem exists_root_of_sq {τ d : 𝕜} (hd : d ≠ 0) (h2 : (2 : 𝕜) ≠ 0) (h : d ^ 2 = τ ^ 2 - 4) :
    ∃ u : 𝕜, u ≠ 0 ∧ u ^ 2 ≠ 1 ∧ τ = u + u⁻¹ := by
  obtain ⟨u, hu'⟩ : ∃ u : 𝕜, 2 * u = τ + d := ⟨(τ + d) / 2, by field_simp⟩
  have hq : u * (τ - u) = 1 := by
    have : 4 * (u * (τ - u) - 1) = 0 := by linear_combination (2 * τ - 2 * u - (τ + d)) * hu' - h
    have h4 : (4 : 𝕜) ≠ 0 := by
      rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h4)
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hq
  have hinv : u⁻¹ = τ - u := (eq_inv_of_mul_eq_one_right hq).symm
  refine ⟨u, hu0, fun e => hd ?_, by rw [hinv]; ring⟩
  have : u⁻¹ = u := (eq_inv_of_mul_eq_one_right (by rw [← sq, e])).symm
  linear_combination -hu' - this + hinv

/-- `weyl` reverses the orientation of the axis. -/
theorem conj_flip (h : SL2 𝕜) {u : 𝕜} (hu : u ≠ 0) :
    h * weyl * dg u⁻¹ * (h * weyl)⁻¹ = h * dg u * h⁻¹ := by
  have : weyl * dg u⁻¹ = dg u * weyl := by
    apply ext2 <;> simp [mul_apply, weyl, dg_00, dg_11, hu]
  rw [_root_.mul_inv_rev, mul_assoc h, this]; simp only [mul_assoc, mul_inv_cancel_left]

theorem dg_injective {u v : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) (h : dg u = dg v) : u = v := by
  have := congrArg (fun g : SL2 𝕜 => g 0 0) h
  simpa [dg_00 hu, dg_00 hv] using this

/-- The eigenvalue of `g` in the frame `h`. -/
def eig (h g : SL2 𝕜) : 𝕜 := (h⁻¹ * g * h) 0 0

theorem eig_conj (h : SL2 𝕜) {u : 𝕜} (hu : u ≠ 0) : eig h (h * dg u * h⁻¹) = u := by
  rw [eig, show h⁻¹ * (h * dg u * h⁻¹) * h = dg u by simp only [mul_assoc, inv_mul_cancel_left,
    inv_mul_cancel, mul_one], dg_00 hu]

/-- `g` lies in the torus diagonalized by `h`. -/
def InTorus (h g : SL2 𝕜) : Prop := IsDiag (h⁻¹ * g * h)

theorem inTorus_conj (h : SL2 𝕜) (u : 𝕜) : InTorus h (h * dg u * h⁻¹) := by
  rw [InTorus, show h⁻¹ * (h * dg u * h⁻¹) * h = dg u by simp only [mul_assoc,
    inv_mul_cancel_left, inv_mul_cancel, mul_one]]
  exact isDiag_dg u

theorem InTorus.ne_zero {h g : SL2 𝕜} (H : InTorus h g) : eig h g ≠ 0 := IsDiag.ne_zero H

theorem InTorus.eq {h g : SL2 𝕜} (H : InTorus h g) : g = h * dg (eig h g) * h⁻¹ := by
  rw [eig, ← IsDiag.eq_dg H]; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

theorem InTorus.tr2_eq {h g : SL2 𝕜} (H : InTorus h g) : tr2 g = eig h g + (eig h g)⁻¹ := by
  conv_lhs => rw [H.eq]
  rw [tr2_conj, tr2_dg H.ne_zero]

theorem InTorus.mul {h g g' : SL2 𝕜} (H : InTorus h g) (H' : InTorus h g') : InTorus h (g * g') := by
  rw [H.eq, H'.eq, show h * dg (eig h g) * h⁻¹ * (h * dg (eig h g') * h⁻¹) =
    h * dg (eig h g * eig h g') * h⁻¹ by
      rw [dg_mul H.ne_zero H'.ne_zero]; simp only [mul_assoc, inv_mul_cancel_left]]
  exact inTorus_conj _ _

theorem InTorus.eig_mul {h g g' : SL2 𝕜} (H : InTorus h g) (H' : InTorus h g') :
    eig h (g * g') = eig h g * eig h g' := by
  conv_lhs => rw [H.eq, H'.eq]
  rw [show h * dg (eig h g) * h⁻¹ * (h * dg (eig h g') * h⁻¹) =
    h * dg (eig h g * eig h g') * h⁻¹ by
      rw [dg_mul H.ne_zero H'.ne_zero]; simp only [mul_assoc, inv_mul_cancel_left]]
  exact eig_conj h (mul_ne_zero H.ne_zero H'.ne_zero)

theorem inTorus_one (h : SL2 𝕜) : InTorus h 1 := by simpa using inTorus_conj h 1

@[simp] theorem eig_one (h : SL2 𝕜) : eig h 1 = 1 := by simp [eig]

theorem inTorus_of_commute {g h m : SL2 𝕜} {u : 𝕜} (hu : u ≠ 0) (h2 : u ^ 2 ≠ 1)
    (hg : g = h * dg u * h⁻¹) (hm : m * g = g * m) : InTorus h m := by
  obtain ⟨v, -, rfl⟩ := exists_conj_dg_of_commute hu h2 hg hm
  exact inTorus_conj h v

/-- A frame diagonalizing the centralizer of `g`, with `u` as the eigenvalue of `g`. -/
theorem exists_frame {g : SL2 𝕜} {u : 𝕜} (hu : u ≠ 0) (h2 : u ^ 2 ≠ 1) (htr : tr2 g = u + u⁻¹) :
    ∃ h : SL2 𝕜, InTorus h g ∧ eig h g = u ∧ ∀ m, m * g = g * m → InTorus h m := by
  obtain ⟨h, hg⟩ := exists_conj_dg hu h2 htr
  exact ⟨h, hg ▸ inTorus_conj h u, by rw [hg, eig_conj h hu],
    fun m hm => inTorus_of_commute hu h2 hg hm⟩

/-- Reversing the orientation of a frame. -/
theorem InTorus.flip {h g : SL2 𝕜} (H : InTorus h g) :
    InTorus (h * weyl) g ∧ eig (h * weyl) g = (eig h g)⁻¹ := by
  have e : g = h * weyl * dg (eig h g)⁻¹ * (h * weyl)⁻¹ := by rw [conj_flip h H.ne_zero, ← H.eq]
  exact ⟨e ▸ inTorus_conj _ _, by conv_lhs => rw [e]
                                  exact eig_conj _ (inv_ne_zero H.ne_zero)⟩

end Field

variable {𝕜 : Type} [RCLike 𝕜]

theorem tlen_mul {u v : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) : tlen (u * v) = tlen u + tlen v := by
  rw [tlen, tlen, tlen, norm_mul, log_mul (norm_ne_zero_iff.2 hu) (norm_ne_zero_iff.2 hv), mul_add]

@[simp] theorem tlen_inv (u : 𝕜) : tlen u⁻¹ = -tlen u := by rw [tlen, tlen, norm_inv, log_inv]; ring
@[simp] theorem tlen_one : tlen (1 : 𝕜) = 0 := by simp [tlen]

/-- Any root `τ` of `Z² - tr Z + 1` has `|tlen τ| = |tlen u|`. -/
theorem abs_tlen_eq_of_root {u τ : 𝕜} (hu : u ≠ 0) (h : τ ^ 2 - (u + u⁻¹) * τ + 1 = 0) :
    |tlen τ| = |tlen u| := by
  have : (τ - u) * (τ - u⁻¹) = 0 := by linear_combination h + mul_inv_cancel₀ hu
  rcases mul_eq_zero.1 this with e | e
  · rw [sub_eq_zero.1 e]
  · rw [sub_eq_zero.1 e, tlen_inv, abs_neg]

/-- The same for a complex root, as read off an embedding. -/
theorem abs_tlen_eq_of_root_complex (f : 𝕜 →+* ℂ) (hf : ∀ x, ‖f x‖ = ‖x‖) {u : 𝕜} (hu : u ≠ 0)
    {τ : ℂ} (h : τ ^ 2 - f (u + u⁻¹) * τ + 1 = 0) : |2 * log ‖τ‖| = |tlen u| := by
  rw [map_add, map_inv₀] at h
  have := abs_tlen_eq_of_root ((map_ne_zero f).2 hu) h
  rwa [tlen, tlen, hf] at this

/-- `|tlen u|` is within `2 log 2` of `2 log ‖tr‖` once `‖tr‖ ≥ 2`. -/
theorem abs_tlen_sub_log_tr {u : 𝕜} (hu : u ≠ 0) (h : 2 ≤ ‖u + u⁻¹‖) :
    2 * log ‖u + u⁻¹‖ - 2 * log 2 ≤ |tlen u| ∧ |tlen u| ≤ 2 * log ‖u + u⁻¹‖ + 2 * log 2 := by
  obtain ⟨h1, h2⟩ := abs_tlen_bounds_of_tr hu
  set a := |tlen u|
  set n := ‖u + u⁻¹‖
  have ha : 0 ≤ a := abs_nonneg _
  have e1 : 1 ≤ exp (a / 2) := one_le_exp (by linarith)
  have e2 : exp (-(a / 2)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hn : 0 < n := by linarith
  have l1 : log n ≤ log 2 + a / 2 := by
    rw [← log_exp (a / 2), ← log_mul two_ne_zero (exp_pos _).ne']
    exact log_le_log hn (by linarith)
  have l2 : a / 2 ≤ log 2 + log n := by
    rw [← log_exp (a / 2), ← log_mul two_ne_zero hn.ne']
    exact log_le_log (exp_pos _) (by linarith)
  constructor <;> linarith

namespace Hyp

theorem smul_axis_of_inTorus {h g : SL2 𝕜} (H : InTorus h g) (s : ℝ) :
    g • axis h s = axis h (s + tlen (eig h g)) := smul_axis H.ne_zero H.eq s

theorem dist_smul_of_inTorus {h g : SL2 𝕜} (H : InTorus h g) {x : Hyp 𝕜} {s ρ : ℝ}
    (hx : dist x (axis h s) ≤ ρ) :
    |tlen (eig h g)| ≤ dist x (g • x) ∧ dist x (g • x) ≤ |tlen (eig h g)| + 2 * ρ :=
  ⟨abs_tlen_le_dist H.ne_zero H.eq x, dist_smul_le H.ne_zero H.eq hx⟩

end Hyp

end

end QuaternionKernel.Hyperbolic
