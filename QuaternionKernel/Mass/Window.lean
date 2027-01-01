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

public import Mathlib

/-!
# The box of Proposition 19 at one archimedean place

In the normalized coordinate `ω = c² z / A` the element `t` has trace `2 + 4ω` and
`F = (A²/c²) ω (1 + ω)`. At a place where `D` splits, `ω` lies in the disc of radius `ct/8`
about `ct = exp((R + 1/2)/2)/4`; at a real place where `D` ramifies, in `[-5/8, -3/8]`.
Everything is stated in `ℂ`, so real and complex places are treated alike.
-/

@[expose] public section

namespace QuaternionKernel.Mass

open Real

/-- Center of the disc at a split place with window `[R, R + 1]`. -/
noncomputable def ctr (R : ℝ) : ℝ := exp ((R + 1 / 2) / 2) / 4

/-- Radius of the disc at a split place. -/
noncomputable def rad (R : ℝ) : ℝ := ctr R / 8

theorem ctr_pos (R : ℝ) : 0 < ctr R := by unfold ctr; positivity

theorem rad_pos (R : ℝ) : 0 < rad R := by unfold rad; have := ctr_pos R; positivity

theorem four_mul_ctr (R : ℝ) : 4 * ctr R = exp (R / 2) * exp (1 / 4) := by
  rw [ctr, ← exp_add]; ring_nf

/-- `ω` lies in the disc of a split place. -/
def InSplit (R : ℝ) (ω : ℂ) : Prop := ‖ω - ctr R‖ ≤ rad R

/-- `ω` lies in the interval of a ramified real place. -/
def InRam (ω : ℝ) : Prop := |ω + 1 / 2| ≤ 1 / 8

theorem InSplit.norm_bounds {R : ℝ} {ω : ℂ} (h : InSplit R ω) :
    7 * rad R ≤ ‖ω‖ ∧ ‖ω‖ ≤ 9 * rad R := by
  have hc : ‖(ctr R : ℂ)‖ = 8 * rad R := by
    rw [Complex.norm_real, Real.norm_of_nonneg (ctr_pos R).le, rad]; ring
  have h1 := norm_sub_norm_le (ctr R : ℂ) ω
  have h2 := norm_sub_norm_le ω (ctr R : ℂ)
  rw [norm_sub_rev] at h1
  unfold InSplit at h
  constructor <;> linarith

theorem InSplit.norm_one_add_bounds {R : ℝ} {ω : ℂ} (h : InSplit R ω) (hR : 1 ≤ rad R) :
    6 * rad R ≤ ‖1 + ω‖ ∧ ‖1 + ω‖ ≤ 10 * rad R := by
  obtain ⟨h1, h2⟩ := h.norm_bounds
  have h3 := norm_add_le (1 : ℂ) ω
  have h4 := norm_sub_norm_le ω (-1 : ℂ)
  rw [sub_neg_eq_add, norm_neg, add_comm] at h4
  simp only [norm_one] at h3 h4
  constructor <;> linarith

theorem InRam.bounds {ω : ℝ} (h : InRam ω) : -5 / 8 ≤ ω ∧ ω ≤ -3 / 8 := by
  unfold InRam at h
  rw [abs_le] at h
  constructor <;> linarith

/-- At a ramified real place `F` is negative. -/
theorem InRam.neg {ω : ℝ} (h : InRam ω) : ω * (1 + ω) < 0 := by
  obtain ⟨h1, h2⟩ := h.bounds
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

theorem InRam.norm_bounds {ω : ℝ} (h : InRam ω) :
    3 * (1 / 8) ≤ |ω| ∧ |ω| ≤ 5 * (1 / 8) ∧ 3 * (1 / 8) ≤ |1 + ω| ∧ |1 + ω| ≤ 5 * (1 / 8) := by
  obtain ⟨h1, h2⟩ := h.bounds
  rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- At a split real place `F` is positive. -/
theorem InSplit.pos {R ω : ℝ} (h : InSplit R ω) : 0 < ω ∧ 0 < ω * (1 + ω) := by
  unfold InSplit at h
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at h
  have := rad_pos R
  have : ctr R = 8 * rad R := by rw [rad]; ring
  have hω : 0 < ω := by linarith
  exact ⟨hω, by positivity⟩

/-- A root `τ` of `Z² - (2 + 4ω) Z + 1` of modulus at least one has `‖τ‖` within `3` of
`4‖ω‖`. -/
theorem norm_root_near {ω τ : ℂ} (hτ : τ ^ 2 - (2 + 4 * ω) * τ + 1 = 0) (h1 : 1 ≤ ‖τ‖) :
    |‖τ‖ - 4 * ‖ω‖| ≤ 3 := by
  have hτ0 : τ ≠ 0 := by rintro rfl; norm_num at h1
  have e : τ - 4 * ω = 2 - τ⁻¹ := by
    field_simp
    linear_combination hτ
  have hinv : ‖τ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
  have h3 : ‖τ - 4 * ω‖ ≤ 3 := by
    rw [e]
    have := norm_sub_le (2 : ℂ) τ⁻¹
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have h4 : ‖(4 : ℂ) * ω‖ = 4 * ‖ω‖ := by rw [norm_mul]; simp
  rw [← h4]
  exact (abs_norm_sub_norm_le _ _).trans h3

theorem exp_quarter_bounds : 5 / 4 ≤ exp (1 / 4) ∧ exp (1 / 4) ≤ 4 / 3 := by
  constructor
  · linarith [add_one_le_exp (1 / 4)]
  · have h := add_one_le_exp (-(1 / 4))
    rw [exp_neg] at h
    have hp := exp_pos (1 / 4 : ℝ)
    rw [le_inv_comm₀ (by norm_num) hp] at h
    linarith

/-- For `R ≥ 20` the radius is at least `100`. -/
theorem hundred_le_rad {R : ℝ} (hR : 20 ≤ R) : 100 ≤ rad R := by
  have h : exp 10 ≤ exp ((R + 1 / 2) / 2) := exp_le_exp.2 (by linarith)
  have h10 : (3200 : ℝ) ≤ exp 10 := by
    have : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    calc (3200 : ℝ) ≤ 2.7 ^ 10 := by norm_num
      _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 10
  rw [rad, ctr]; linarith

/-- **The window.** In the disc of a split place, `2 log ‖τ‖` lies in `[R, R + 1]`. -/
theorem InSplit.window {R : ℝ} {ω τ : ℂ} (hR : 20 ≤ R) (h : InSplit R ω)
    (hτ : τ ^ 2 - (2 + 4 * ω) * τ + 1 = 0) (h1 : 1 ≤ ‖τ‖) :
    R ≤ 2 * log ‖τ‖ ∧ 2 * log ‖τ‖ ≤ R + 1 := by
  obtain ⟨a1, a2⟩ := h.norm_bounds
  obtain ⟨b1, b2⟩ := abs_le.1 (norm_root_near hτ h1)
  obtain ⟨c1, c2⟩ := exp_quarter_bounds
  have hr := hundred_le_rad hR
  set E := exp (R / 2) with hE
  have hE0 : 0 < E := exp_pos _
  have hrad : 32 * rad R = E * exp (1 / 4) := by rw [← four_mul_ctr, rad]; ring
  have hE1 : exp ((R + 1) / 2) = E * exp (1 / 4) * exp (1 / 4) := by
    rw [hE, ← exp_add, ← exp_add]; ring_nf
  have hlo : E ≤ ‖τ‖ := by nlinarith
  have hhi : ‖τ‖ ≤ exp ((R + 1) / 2) := by
    rw [hE1, ← hrad]; nlinarith
  have τ0 : 0 < ‖τ‖ := by linarith
  constructor
  · have := (le_log_iff_exp_le τ0).2 hlo; linarith
  · have := (log_le_iff_le_exp τ0).2 hhi; linarith

/-- The same for either root: `|2 log ‖τ‖| ∈ [R, R + 1]`. -/
theorem InSplit.abs_window {R : ℝ} {ω τ : ℂ} (hR : 20 ≤ R) (h : InSplit R ω)
    (hτ : τ ^ 2 - (2 + 4 * ω) * τ + 1 = 0) :
    R ≤ |2 * log ‖τ‖| ∧ |2 * log ‖τ‖| ≤ R + 1 := by
  rcases le_total 1 ‖τ‖ with h1 | h1
  · obtain ⟨a, b⟩ := h.window hR hτ h1
    rw [abs_of_nonneg (by linarith)]; exact ⟨a, b⟩
  · have hτ0 : τ ≠ 0 := by rintro rfl; norm_num at hτ
    have hn : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
    have hτ' : τ⁻¹ ^ 2 - (2 + 4 * ω) * τ⁻¹ + 1 = 0 := by
      field_simp
      linear_combination hτ
    obtain ⟨a, b⟩ := h.window hR hτ' (by rw [norm_inv]; exact (one_le_inv₀ hn).2 h1)
    rw [norm_inv, log_inv] at a b
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith

/-- In the disc of a split place `ω (1 + ω)` determines `ω`. -/
theorem InSplit.injOn {R : ℝ} (hR : 1 ≤ rad R) :
    Set.InjOn (fun ω : ℂ => ω * (1 + ω)) {ω | InSplit R ω} := by
  intro x hx y hy hxy
  have : (x - y) * (1 + x + y) = 0 := by simp only at hxy; linear_combination hxy
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have hx' : ‖x - ctr R‖ ≤ rad R := hx
    have hy' : ‖y - ctr R‖ ≤ rad R := hy
    have e : ((1 + 16 * rad R : ℝ) : ℂ) = -((x - ctr R) + (y - ctr R)) := by
      rw [rad]; push_cast; linear_combination h
    have := norm_add_le (x - ctr R) (y - ctr R)
    rw [← norm_neg, ← e, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith

end QuaternionKernel.Mass
