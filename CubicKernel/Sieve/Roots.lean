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
public import CubicKernel.Sieve.Alg

@[expose] public section

/-! # Location of the real roots -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

/-- `f(x) = x³ + b x² + c x - 1`. -/
def ff (b c x : ℝ) : ℝ := cub b c (-1) x

theorem root_between {b c u v : ℝ} (huv : u ≤ v) (h : ff b c u * ff b c v < 0) :
    ∃ r, u < r ∧ r < v ∧ ff b c r = 0 := by
  have e : ∀ x, evalF b c x = ff b c x := fun x => by unfold evalF ff cub; ring
  simp only [← e] at h ⊢
  exact exists_root_between huv h

theorem region_bounds {X b c : ℝ} (h : InRegion X b c) :
    3.975 * X ≤ b ∧ b ≤ 4.025 * X ∧ 2.975 * X ^ 2 ≤ c ∧ c ≤ 3.025 * X ^ 2 := by
  obtain ⟨hb, hc⟩ := h
  rw [abs_le] at hb hc
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The sign of `f` at `y X` for `y < 0`. -/
theorem ff_bounds {X b c : ℝ} (hX : 0 < X) (h : InRegion X b c) {y : ℝ} (hy : y ≤ 0) :
    (y ^ 3 + 3.975 * y ^ 2 + 3.025 * y) * X ^ 3 - 1 ≤ ff b c (y * X) ∧
      ff b c (y * X) ≤ (y ^ 3 + 4.025 * y ^ 2 + 2.975 * y) * X ^ 3 - 1 := by
  obtain ⟨b1, b2, c1, c2⟩ := region_bounds h
  have h1 := mul_le_mul_of_nonneg_right b1 (sq_nonneg (y * X))
  have h2 := mul_le_mul_of_nonneg_right b2 (sq_nonneg (y * X))
  have hyX : y * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy hX.le
  have h3 := mul_le_mul_of_nonpos_right c1 hyX
  have h4 := mul_le_mul_of_nonpos_right c2 hyX
  unfold ff cub
  constructor <;> linarith

/-- The location of the roots of `f`. -/
structure Loc (X r₁ r₂ r₃ : ℝ) : Prop where
  a1 : -3.5 * X < r₁
  a2 : r₁ < -2.5 * X
  b1 : -1.5 * X < r₂
  b2 : r₂ < -0.5 * X
  c1 : 0 < r₃
  c2 : r₃ * X ^ 2 < 1

theorem exists_loc {X b c : ℝ} (hX : 100 ≤ X) (h : InRegion X b c) :
    ∃ r₁ r₂ r₃, Loc X r₁ r₂ r₃ ∧ b = -(r₁ + r₂ + r₃) ∧ c = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ ∧
      -1 = -(r₁ * r₂ * r₃) := by
  have hX0 : 0 < X := by linarith
  have hX3 : (1000000 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX 3; norm_num at this; exact this
  have s1 : ff b c (-3.5 * X) < 0 := by
    have := (ff_bounds hX0 h (y := -3.5) (by norm_num)).2; norm_num at this ⊢; linarith
  have s2 : 0 < ff b c (-2.5 * X) := by
    have := (ff_bounds hX0 h (y := -2.5) (by norm_num)).1; norm_num at this ⊢; linarith
  have s3 : 0 < ff b c (-1.5 * X) := by
    have := (ff_bounds hX0 h (y := -1.5) (by norm_num)).1; norm_num at this ⊢; linarith
  have s4 : ff b c (-0.5 * X) < 0 := by
    have := (ff_bounds hX0 h (y := -0.5) (by norm_num)).2; norm_num at this ⊢; linarith
  have s5 : ff b c 0 < 0 := by simp [ff, cub]
  obtain ⟨b1, -, c1, -⟩ := region_bounds h
  have s6 : 0 < ff b c 1 := by
    have : 0 ≤ X ^ 2 := sq_nonneg X
    unfold ff cub; linarith
  obtain ⟨r₁, a1, a2, e1⟩ := root_between (show -3.5 * X ≤ -2.5 * X by linarith)
    (mul_neg_of_neg_of_pos s1 s2)
  obtain ⟨r₂, d1, d2, e2⟩ := root_between (show -1.5 * X ≤ -0.5 * X by linarith)
    (mul_neg_of_pos_of_neg s3 s4)
  obtain ⟨r₃, f1, -, e3⟩ := root_between zero_le_one (mul_neg_of_neg_of_pos s5 s6)
  obtain ⟨hb, hc, hd⟩ := vieta3 (a := b) (b := c) (c := -1) (x := r₁) (y := r₂) (z := r₃)
    (by intro e; linarith) (by intro e; linarith) (by intro e; linarith) e1 e2 e3
  refine ⟨r₁, r₂, r₃, ⟨a1, a2, d1, d2, f1, ?_⟩, hb, hc, hd⟩
  have : (2.5 * X) * (0.5 * X) < (-r₁) * (-r₂) :=
    mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
  have := mul_lt_mul_of_pos_left this f1
  nlinarith

/-- In the region the discriminant of `f` lies in `(0, 400 X⁶]`. -/
theorem disc_le {X b c r₁ r₂ r₃ : ℝ} (hX : 100 ≤ X) (L : Loc X r₁ r₂ r₃)
    (hb : b = -(r₁ + r₂ + r₃)) (hc : c = r₁ * r₂ + r₁ * r₃ + r₂ * r₃)
    (hd : (-1 : ℝ) = -(r₁ * r₂ * r₃)) : 0 < dsc b c (-1) ∧ dsc b c (-1) ≤ 400 * X ^ 6 := by
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := L
  have hX0 : 0 < X := by linarith
  have c3 : r₃ < 1 := by nlinarith
  rw [hb, hc, hd, dsc_roots]
  have e : ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 = ((r₂ - r₁) * (r₃ - r₁) * (r₃ - r₂)) ^ 2 := by
    ring
  rw [e]
  have p1 : 0 < r₂ - r₁ := by linarith
  have p2 : 0 < r₃ - r₁ := by linarith
  have p3 : 0 < r₃ - r₂ := by linarith
  refine ⟨by positivity, ?_⟩
  have : (r₂ - r₁) * (r₃ - r₁) * (r₃ - r₂) ≤ (3 * X) * (3.6 * X) * (1.6 * X) := by
    gcongr <;> linarith
  calc _ ≤ ((3 * X) * (3.6 * X) * (1.6 * X)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    _ ≤ 400 * X ^ 6 := by nlinarith [pow_pos hX0 6]

end

end CubicKernel.Arith.Sv
