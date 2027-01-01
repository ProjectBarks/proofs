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

public import CubicKernel.Base
public import CubicKernel.KernelCount.Cut

@[expose] public section

/-! # Translated bumps for cells -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open MeasureTheory Filter Topology Finset CubicKernel.Core.Sh

/-- The bump `a` moved to the two sides of the cell `p₁ · p₂`. -/
def bmp (a : GR → ℝ) (p₁ p₂ x : GR) : ℝ := a (p₁⁻¹ * x) + a (p₂ * x)

variable {a : GR → ℝ} (p₁ p₂ : GR)

theorem cc_bmp (ha : Cc a) : Cc (bmp a p₁ p₂) := (ha.shiftL _).add (ha.shiftL _)

theorem bmp_nonneg (h0 : ∀ x, 0 ≤ a x) (x : GR) : 0 ≤ bmp a p₁ p₂ x := add_nonneg (h0 _) (h0 _)

theorem int_bmp (ha : Cc a) : ∫ x, bmp a p₁ p₂ x ∂haar = 2 * ∫ x, a x ∂haar := by
  unfold bmp
  rw [integral_add (ha.shiftL _).int (ha.shiftL _).int, integral_left, integral_left, two_mul]

theorem grp_aux {G : Type} [Group G] (p₁ p₂ z y m : G) :
    p₂ * ((p₁ * z * p₂)⁻¹ * (p₁ * y) * m) = z⁻¹ * y * m := by group

theorem ker_bmp (ha : Cc a) (h0 : ∀ x, 0 ≤ a x) (m z : GR) :
    Sh.ker a m z ≤ Sh.ker (bmp a p₁ p₂) m (p₁ * z * p₂) := by
  have hb := cc_bmp p₁ p₂ ha
  rw [Sh.ker, Sh.ker, ← integral_left p₁ fun x ↦ bmp a p₁ p₂ x * _]
  refine integral_mono (ha.mul_right ((ha.shiftR m).shiftL _).cont).int
    ((hb.mul_right ((hb.shiftR m).shiftL _).cont).shiftL p₁).int fun y ↦ ?_
  refine mul_le_mul ?_ ?_ (h0 _) (bmp_nonneg _ _ h0 _)
  · simp only [bmp, inv_mul_cancel_left]; exact le_add_of_nonneg_right (h0 _)
  · simp only [bmp, grp_aux]; exact le_add_of_nonneg_left (h0 _)

theorem kavg_bmp (ha : Cc a) (h0 : ∀ x, 0 ≤ a x) (X : ℝ) (z : GR) :
    kavg a X z ≤ kavg (bmp a p₁ p₂) X (p₁ * z * p₂) := by
  unfold kavg; gcongr; exact ker_bmp p₁ p₂ ha h0 _ _

theorem bnd_bmp {A B : ℝ} (hB : 1 ≤ B) (hs : ∀ x, a x ≠ 0 → Bnd A (mt x))
    (h1 : Bnd B (mt p₁)) (h2 : Bnd B (mt p₂)) {x : GR} (hx : bmp a p₁ p₂ x ≠ 0) :
    Bnd (6 * A * B ^ 2) (mt x) := by
  by_cases hx1 : a (p₁⁻¹ * x) = 0
  · have hx2 : a (p₂ * x) ≠ 0 := by simpa [bmp, hx1] using hx
    have hA := (hs _ hx2).nonneg
    have := h2.inv.mul (hs _ hx2)
    rw [← mt_mul, inv_mul_cancel_left] at this
    exact this.mono (le_of_eq (by ring))
  · have hA := (hs _ hx1).nonneg
    have := h1.mul (hs _ hx1)
    rw [← mt_mul, mul_inv_cancel_left] at this
    refine this.mono ?_
    have : B ≤ 2 * B ^ 2 := by nlinarith
    nlinarith

theorem grp_aux2 {G : Type} [Group G] (g x : G) : x * (g⁻¹ * x)⁻¹ = g := by group

/-- Overlap bound for a bump supported in a box. -/
theorem per_le_of_bnd {b : GR → ℝ} (hb : Cc b) (hb2 : ∀ x, b x ≤ 2) {N : ℕ}
    (hs : ∀ x, b x ≠ 0 → Bnd N (mt x)) {y : GR} (hy : b y ≠ 0) :
    lat.per b y ≤ 2 * (2 * (6 * (N : ℝ) ^ 3) + 1) ^ 9 := by
  classical
  obtain ⟨T, hT⟩ := lat.fin_at hb y
  set T' := T.filter fun γ ↦ b ((lat.ι γ)⁻¹ * y) ≠ 0
  have hT' : ∀ γ, b ((lat.ι γ)⁻¹ * y) ≠ 0 → γ ∈ T' := fun γ h ↦ mem_filter.2 ⟨hT γ h, h⟩
  have hc : T'.card ≤ (2 * (6 * N ^ 3) + 1) ^ 9 := card_le_of_bnd _ _ fun γ hγ ↦ by
    have := (hs y hy).mul (hs _ (mem_filter.1 hγ).2).inv
    rw [← mt_mul, grp_aux2] at this
    exact this.mono (le_of_eq (by push_cast; ring))
  rw [lat.per_eq hT', mul_comm]
  refine (sum_le_card_nsmul _ _ 2 fun γ _ ↦ hb2 _).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast hc

end

end CubicKernel.Core.BB
