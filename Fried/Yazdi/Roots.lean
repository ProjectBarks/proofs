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

public import Fried.Yazdi.Degree

/-! Location of the roots of Yazdi's cubic and of the associated sextic. -/

@[expose] public section

namespace Fried.Yazdi

open Complex

/-- Hypotheses on the parameters of the cubic. -/
structure Params (a b c : ℤ) : Prop where
  ha : (10 : ℝ) ≤ a
  hb : (10 : ℝ) ≤ b
  hd : (a : ℝ) + 10 ≤ c
  hgap : (a : ℝ) ^ 2 + b ^ 2 + 1 < ((c : ℝ) - 2) ^ 2

/-- Data on the roots `w`, `u ± v i` of the cubic. -/
structure Roots (a b c : ℤ) where
  w : ℝ
  u : ℝ
  v : ℝ
  hw1 : (c : ℝ) < w
  hw2 : w < c + 1
  hu1 : (a : ℝ) - 1 ≤ u
  hu2 : u ≤ a
  hv : (b : ℝ) ≤ v
  hnorm : u ^ 2 + v ^ 2 < (w - 2) ^ 2
  fac : ∀ y : ℂ, cub a b c y = (y - w) * ((y - u) ^ 2 + (v : ℂ) ^ 2)

lemma exists_real_root {a b c : ℤ} (P : Params a b c) :
    ∃ w : ℝ, (c : ℝ) < w ∧ w < c + 1 ∧ cub a b c w = 0 := by
  have hb := P.hb
  have hcont : ContinuousOn (fun y : ℝ => cub a b c y) (Set.Icc (c : ℝ) (c + 1)) := by
    unfold cub; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (cub a b c (c : ℝ)) (cub a b c ((c : ℝ) + 1)) := by
    unfold cub; constructor <;> nlinarith [sq_nonneg ((c : ℝ) + 1 - a)]
  obtain ⟨w, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc (by linarith) hcont h0
  simp only at h3
  refine ⟨w, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, h3⟩
  · rintro rfl; simp [cub] at h3
  · rintro rfl; unfold cub at h3; nlinarith [sq_nonneg ((c : ℝ) + 1 - a)]

lemma nonempty_roots {a b c : ℤ} (P : Params a b c) : Nonempty (Roots a b c) := by
  obtain ⟨w, hw1, hw2, hw⟩ := exists_real_root P
  obtain ⟨ha, hb, hd, hgap⟩ := P
  unfold cub at hw
  set δ := w - c with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ < 1 := by rw [hδ]; linarith
  have hkey : δ * ((w - a) ^ 2 + (b : ℝ) ^ 2) = 1 := by rw [hδ]; linarith
  set u := (a : ℝ) - δ / 2 with hu
  set Q := (a : ℝ) ^ 2 + b ^ 2 + δ * (w - 2 * a) with hQ
  have hQ1 : Q ≤ (a : ℝ) ^ 2 + b ^ 2 + 1 := by
    have : w - 2 * a ≤ (w - a) ^ 2 + (b : ℝ) ^ 2 := by nlinarith
    rw [hQ]; nlinarith
  have hV : (b : ℝ) ^ 2 ≤ Q - u ^ 2 := by
    have : Q - u ^ 2 = b ^ 2 + δ * (c - a) + 3 / 4 * δ ^ 2 := by rw [hQ, hu, hδ]; ring
    rw [this]; nlinarith
  set v := Real.sqrt (Q - u ^ 2) with hvdef
  have hv2 : v ^ 2 = Q - u ^ 2 := Real.sq_sqrt (by nlinarith)
  have hv : (b : ℝ) ≤ v := Real.le_sqrt_of_sq_le hV
  have e1 : w + 2 * u = 2 * a + c := by rw [hu, hδ]; ring
  have e2 : Q + 2 * u * w = 2 * a * c + a ^ 2 + b ^ 2 := by rw [hQ, hu, hδ]; ring
  have e3 : w * Q = c * (a ^ 2 + b ^ 2) + 1 := by
    rw [← hkey, hQ, hδ]; ring
  refine ⟨⟨w, u, v, hw1, hw2, by rw [hu]; linarith, by rw [hu]; linarith, hv, ?_, fun y => ?_⟩⟩
  · rw [hv2]; nlinarith
  · have f1 : (w : ℂ) + 2 * u = 2 * a + c := by exact_mod_cast e1
    have f2 : (u : ℂ) ^ 2 + v ^ 2 + 2 * u * w = 2 * a * c + a ^ 2 + b ^ 2 := by
      rw [show Q = u ^ 2 + v ^ 2 by rw [hv2]; ring] at e2; exact_mod_cast e2
    have f3 : (w : ℂ) * (u ^ 2 + v ^ 2) = c * (a ^ 2 + b ^ 2) + 1 := by
      rw [show Q = u ^ 2 + v ^ 2 by rw [hv2]; ring] at e3; exact_mod_cast e3
    unfold cub
    linear_combination y ^ 2 * f1 - y * f2 + f3

namespace Roots
variable {a b c : ℤ} (R : Roots a b c)

lemma cases {y : ℂ} (h : cub a b c y = 0) :
    y = R.w ∨ (y.re = R.u ∧ (y.im = R.v ∨ y.im = -R.v)) := by
  rw [R.fac] at h
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · right
    have : (y - ⟨R.u, R.v⟩) * (y - ⟨R.u, -R.v⟩) = 0 := by
      have e1 : (⟨R.u, R.v⟩ : ℂ) = R.u + R.v * I := by apply Complex.ext <;> simp
      have e2 : (⟨R.u, -R.v⟩ : ℂ) = R.u - R.v * I := by apply Complex.ext <;> simp
      rw [e1, e2]; linear_combination h - (R.v : ℂ) ^ 2 * I_sq
    rcases mul_eq_zero.1 this with h | h <;> rw [sub_eq_zero.1 h] <;> simp

lemma no_int_root (P : Params a b c) (R : Roots a b c) (m : ℤ) : cub a b c m ≠ 0 := by
  intro h
  have h' : cub a b c ((m : ℝ) : ℂ) = 0 := by
    have : ((cub a b c m : ℤ) : ℂ) = cub a b c ((m : ℝ) : ℂ) := by simp [cub]
    rw [← this, h]; simp
  rcases R.cases h' with e | ⟨-, e | e⟩
  · have e := ofReal_injective e
    have h1 : c < m := by exact_mod_cast e ▸ R.hw1
    have h2 : m < c + 1 := by exact_mod_cast e ▸ R.hw2
    omega
  all_goals simp at e; linarith [R.hv, P.hb]

lemma cub_upper : cub a b c (⟨R.u, R.v⟩ : ℂ) = 0 := by
  rw [R.fac]
  have e1 : (⟨R.u, R.v⟩ : ℂ) = R.u + R.v * I := by apply Complex.ext <;> simp
  rw [e1]; linear_combination ((R.u + R.v * I : ℂ) - R.w) * (R.v : ℂ) ^ 2 * I_sq

end Roots

/-- The outer root `z` of `z + 1/z = y`. -/
lemma exists_outer (y : ℂ) : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ z + z⁻¹ = y := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y ^ 2 - 4) two_pos
  have hprod : (y + s) / 2 * ((y - s) / 2) = 1 := by linear_combination (-1 / 4 : ℂ) * hs
  have hinv : ((y + s) / 2)⁻¹ = (y - s) / 2 := inv_eq_of_mul_eq_one_right hprod
  rcases le_total 1 ‖(y + s) / 2‖ with h | h
  · exact ⟨_, h, by rw [hinv]; ring⟩
  · refine ⟨((y + s) / 2)⁻¹, ?_, ?_⟩
    · have := congrArg norm hprod
      rw [norm_mul, norm_one] at this
      rw [hinv]
      nlinarith [norm_nonneg ((y - s) / 2)]
    · rw [inv_inv, hinv]; ring

lemma exists_real_outer {w : ℝ} (hw : 2 < w) : ∃ α : ℝ, 1 < α ∧ α + α⁻¹ = w := by
  have hs : 0 < Real.sqrt (w ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
  have hsq := Real.sq_sqrt (show 0 ≤ w ^ 2 - 4 by nlinarith)
  refine ⟨(w + Real.sqrt (w ^ 2 - 4)) / 2, by linarith, ?_⟩
  have hne : (w + Real.sqrt (w ^ 2 - 4)) / 2 ≠ 0 := by positivity
  rw [← sub_eq_zero]
  field_simp
  linear_combination hsq

/-- Yazdi's Observation 3.3 for a root outside the unit disc. -/
lemma outer_bound {α : ℝ} {θ : ℂ} (hθ : 1 ≤ ‖θ‖) (h2 : 2 < ‖θ + θ⁻¹‖)
    (h3 : ‖θ + θ⁻¹‖ < α + α⁻¹ - 2) (hα : α⁻¹ < 1) : 1 < ‖θ‖ ∧ ‖θ‖ < α := by
  have hinv : ‖θ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hθ
  constructor
  · refine lt_of_le_of_ne hθ fun e => ?_
    have := norm_add_le θ θ⁻¹
    rw [norm_inv, ← e, inv_one] at this
    linarith
  · have := norm_sub_le (θ + θ⁻¹) θ⁻¹
    rw [add_sub_cancel_right] at this
    linarith

end Fried.Yazdi
