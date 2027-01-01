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
public import CubicKernel.Orbital.Frame

@[expose] public section

/-! # The roots in the order of the reference diagonal -/

set_option linter.all false

namespace CubicKernel.Arith.Ob

open NumberField Module Finset Filter CubicKernel.Core CubicKernel.Core.MPf CubicKernel.Core.Sh Sv

noncomputable section

open CubicKernel.Layers (mat sl_ext mat_mul)

/-- In the region the cubic has no rational root. -/
theorem noRoot_of_loc {X r₁ r₂ r₃ : ℝ} {b c : ℤ} (hX : 100 ≤ X) (L : Loc X r₁ r₂ r₃)
    (hb : (b : ℝ) = -(r₁ + r₂ + r₃)) (hc : (c : ℝ) = r₁ * r₂ + r₁ * r₃ + r₂ * r₃)
    (hd : (-1 : ℝ) = -(r₁ * r₂ * r₃)) : NoRoot b c (-1) := fun x hx => by
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_of_cub hx)
  have hn : cub b c (-1) n = 0 := by
    have : ((cub b c (-1) n : ℤ) : ℚ) = 0 := by rw [cast_cub]; exact hx
    exact_mod_cast this
  have hu : IsUnit n := isUnit_of_dvd_one ⟨n ^ 2 + b * n + c, by unfold cub at hn; linear_combination -hn⟩
  have hr : cub (b : ℝ) c (-1) n = 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) hn
    rw [cast_cub] at this; simpa using this
  rw [hb, hc, hd, cub_roots] at hr
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := L
  have c3 : r₃ < 1 := by nlinarith
  rcases Int.isUnit_iff.1 hu with rfl | rfl <;> simp only [Int.cast_one, Int.cast_neg,
    mul_eq_zero, sub_eq_zero] at hr <;> rcases hr with (h | h) | h <;> linarith

/-- The roots in the order of the reference diagonal, and their ratios to it. -/
theorem exists_slots {X : ℝ} {b c : ℤ} (hX : 100 ≤ X) (h : InRegion X b c) :
    ∃ r s : Fin 3 → ℝ, NoRoot b c (-1) ∧ Function.Injective r ∧
      (∀ i, cub (b : ℝ) c ((-1 : ℤ) : ℝ) (r i) = 0) ∧ r 0 * r 1 * r 2 = 1 ∧
      s 0 * s 1 * s 2 = 1 ∧ (∀ i, |s i| ≤ 3) ∧ dgm r = dX X * dgm s := by
  obtain ⟨r₁, r₂, r₃, L, hb, hc, hd⟩ := exists_loc hX h
  have hX0 : 0 < X := by linarith
  have hno := noRoot_of_loc hX L hb hc hd
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := L
  have hp : r₂ * r₁ * r₃ = 1 := by linear_combination hd
  have hs : (r₂ / -X) * (r₁ / (-3 * X)) * (r₃ * (3 * X ^ 2)) = 1 := by
    rw [← hp]; field_simp
  refine ⟨![r₂, r₁, r₃], ![r₂ / -X, r₁ / (-3 * X), r₃ * (3 * X ^ 2)], hno, ?_, ?_, hp, hs, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · intro i
    rw [Int.cast_neg, Int.cast_one, hb, hc, hd, cub_roots]
    fin_cases i <;> simp
  · have h3 : r₃ * (3 * X ^ 2) ≤ 3 := by linarith
    intro i
    fin_cases i
    · change |r₂ / -X| ≤ 3
      rw [abs_le, le_div_iff_of_neg (by linarith), div_le_iff_of_neg (by linarith)]
      constructor <;> linarith
    · change |r₁ / (-3 * X)| ≤ 3
      rw [abs_le, le_div_iff_of_neg (by linarith), div_le_iff_of_neg (by linarith)]
      constructor <;> linarith
    · change |r₃ * (3 * X ^ 2)| ≤ 3
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg X]
  · apply sl_ext
    rw [mat_mul, mat_dgm hp, mat_dgm hs, show mat (dX X) = _ from mat_dX hX0,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    fin_cases i <;> simp [dv] <;> field_simp

end

end CubicKernel.Arith.Ob
