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

public import QuaternionKernel.Hyperbolic.Cover

/-!
# Iwasawa decomposition
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real
open scoped ComplexConjugate

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜]

/-- `b` is upper triangular. -/
def IsUpper (b : SL2 𝕜) : Prop := b 1 0 = 0

theorem rowC_of_isUpper {b : SL2 𝕜} (hb : IsUpper b) : rowC b = normSq (b 1 1) := by
  unfold IsUpper at hb; simp [rowC, hb]

theorem rowC_mul_of_isUpper {b : SL2 𝕜} (hb : IsUpper b) (g : SL2 𝕜) :
    rowC (b * g) = rowC b * rowC g := by
  rw [rowC_of_isUpper hb, rowC_mul]
  unfold IsUpper at hb; simp [hb]

theorem ht_mul_of_isUpper {b : SL2 𝕜} (hb : IsUpper b) (g : SL2 𝕜) :
    ht (b * g) = ht b * ht g := by
  rw [ht, rowC_mul_of_isUpper hb, mul_inv]; rfl

theorem isUpper_aff (z : 𝕜) (s : ℝ) : IsUpper (aff z s) := by
  simp [IsUpper, aff, unip, transl, mul_apply]

/-- The upper triangular representative of `g • o`. -/
def sect (g : SL2 𝕜) : SL2 𝕜 := aff (hor g) (log (ht g))

theorem isUpper_sect (g : SL2 𝕜) : IsUpper (sect g) := isUpper_aff _ _

@[simp] theorem ht_sect (g : SL2 𝕜) : ht (sect g) = ht g := by rw [sect, ht_aff, exp_log (ht_pos g)]
@[simp] theorem hor_sect (g : SL2 𝕜) : hor (sect g) = hor g := hor_aff _ _
@[simp] theorem rowC_sect (g : SL2 𝕜) : rowC (sect g) = rowC g := by rw [rowC_eq_ht, ht_sect, ← rowC_eq_ht]

@[simp] theorem hdist_sect_left (g h : SL2 𝕜) : hdist (sect g) h = hdist g h :=
  (hdist_congr_left (hdist_aff_self g) h).symm

@[simp] theorem hdist_sect_right (g h : SL2 𝕜) : hdist g (sect h) = hdist g h :=
  (hdist_congr_right (hdist_aff_self h) g).symm

theorem isK_sect_inv_mul (g : SL2 𝕜) : IsK ((sect g)⁻¹ * g) :=
  hdist_eq_zero_iff.1 (by simp)

/-- Iwasawa decomposition. -/
theorem iwasawa (g : SL2 𝕜) : ∃ b k : SL2 𝕜, IsUpper b ∧ IsK k ∧ g = b * k :=
  ⟨sect g, _, isUpper_sect g, isK_sect_inv_mul g, (mul_inv_cancel_left _ _).symm⟩

theorem IsK.rowC_mul {k : SL2 𝕜} (hk : IsK k) (g : SL2 𝕜) : rowC (g * k) = rowC g :=
  (hk.rows_mul g).2.1

theorem IsK.ht_mul {k : SL2 𝕜} (hk : IsK k) (g : SL2 𝕜) : ht (g * k) = ht g := by
  rw [ht, hk.rowC_mul, ht]

theorem rowC_le_exp_disp (g : SL2 𝕜) : rowC g ≤ exp (disp g) := by
  rw [rowC_eq_ht, ← inv_inv (exp _), ← exp_neg]
  exact inv_anti₀ (exp_pos _) (exp_neg_disp_le_ht g)

theorem exp_neg_disp_le_rowC (g : SL2 𝕜) : exp (-disp g) ≤ rowC g := by
  rw [rowC_eq_ht, exp_neg]
  exact inv_anti₀ (ht_pos g) (ht_le_exp_disp g)

end

end QuaternionKernel.Hyperbolic
