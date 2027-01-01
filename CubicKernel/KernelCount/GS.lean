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
public import CubicKernel.KernelCount.Base

@[expose] public section

/-! # Gram-Schmidt coordinates of the rows of a matrix -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open Matrix Finset CubicKernel.Core.Sh

/-- Inner product of rows. -/
def dot (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared area of the parallelogram spanned by two rows. -/
def ar (u v : Fin 3 → ℝ) : ℝ :=
  (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2

theorem dot_comm (u v : Fin 3 → ℝ) : dot u v = dot v u := by unfold dot; ring

theorem ar_eq (u v : Fin 3 → ℝ) : ar u v = dot u u * dot v v - dot u v ^ 2 := by
  unfold ar dot; ring

theorem dot_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ dot u u := by
  unfold dot; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]

theorem ar_nonneg (u v : Fin 3 → ℝ) : 0 ≤ ar u v := by unfold ar; positivity

theorem sq_le_dot (u : Fin 3 → ℝ) (j : Fin 3) : u j * u j ≤ dot u u := by
  unfold dot
  have := mul_self_nonneg (u 0); have := mul_self_nonneg (u 1); have := mul_self_nonneg (u 2)
  fin_cases j <;> simp <;> linarith

theorem abs_le_of_dot {u : Fin 3 → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : dot u u ≤ r * r) (j : Fin 3) :
    |u j| ≤ r := by
  have := (sq_le_dot u j).trans h
  rw [abs_le]; constructor <;> nlinarith

theorem dot_self_le {u : Fin 3 → ℝ} {r : ℝ} (h : ∀ j, |u j| ≤ r) : dot u u ≤ 3 * (r * r) :=
  (le_abs_self _).trans
    (abs3_le (abs_mul_le' (h 0) (h 0)) (abs_mul_le' (h 1) (h 1)) (abs_mul_le' (h 2) (h 2)))

theorem det_gram (y : M3 ℝ) :
    ar (y 0) (y 1) * dot (y 2) (y 2) - dot (y 1) (y 1) * dot (y 0) (y 2) ^ 2 -
      dot (y 0) (y 0) * dot (y 1) (y 2) ^ 2 +
      2 * dot (y 0) (y 1) * dot (y 0) (y 2) * dot (y 1) (y 2) = y.det ^ 2 := by
  rw [det_fin_three]; unfold ar dot; ring

variable (y : M3 ℝ)

/-- Squared length of the first row. -/
def n0 : ℝ := dot (y 0) (y 0)
/-- Squared area of the first two rows. -/
def n01 : ℝ := ar (y 0) (y 1)
def n1 : ℝ := n01 y / n0 y
def n2 : ℝ := 1 / n01 y
def m10 : ℝ := dot (y 0) (y 1) / n0 y
def m20 : ℝ := dot (y 0) (y 2) / n0 y
def m21 : ℝ := (n0 y * dot (y 1) (y 2) - dot (y 0) (y 1) * dot (y 0) (y 2)) / n01 y

variable {y}

theorem n01_pos (hy : y.det = 1) : 0 < n01 y := by
  unfold n01
  refine lt_of_le_of_ne (ar_nonneg _ _) fun h ↦ ?_
  have g := det_gram y
  rw [hy, ← h] at g
  have e := ar_eq (y 0) (y 1)
  rw [← h] at e
  have k : (dot (y 0) (y 0) * dot (y 1) (y 2) - dot (y 0) (y 1) * dot (y 0) (y 2)) ^ 2 =
      -dot (y 0) (y 0) := by
    linear_combination (-dot (y 0) (y 0)) * g + dot (y 0) (y 2) ^ 2 * e
  have z : dot (y 0) (y 0) = 0 := by
    nlinarith [sq_nonneg (dot (y 0) (y 0) * dot (y 1) (y 2) - dot (y 0) (y 1) * dot (y 0) (y 2)),
      dot_self_nonneg (y 0)]
  have : ∀ j, y 0 j = 0 := fun j ↦
    mul_self_eq_zero.1 (le_antisymm ((sq_le_dot (y 0) j).trans z.le) (mul_self_nonneg _))
  rw [det_fin_three, this, this, this] at hy; simp at hy

theorem n0_pos (hy : y.det = 1) : 0 < n0 y := by
  have := n01_pos hy
  unfold n01 at this; rw [ar_eq] at this
  unfold n0
  refine lt_of_le_of_ne (dot_self_nonneg _) fun h ↦ ?_
  rw [← h] at this; nlinarith [sq_nonneg (dot (y 0) (y 1))]

theorem n1_pos (hy : y.det = 1) : 0 < n1 y := div_pos (n01_pos hy) (n0_pos hy)
theorem n2_pos (hy : y.det = 1) : 0 < n2 y := div_pos one_pos (n01_pos hy)

/-- The Gram matrix in Gram-Schmidt coordinates. -/
theorem gram (hy : y.det = 1) :
    dot (y 0) (y 1) = m10 y * n0 y ∧ dot (y 0) (y 2) = m20 y * n0 y ∧
    dot (y 1) (y 1) = n1 y + m10 y ^ 2 * n0 y ∧
    dot (y 1) (y 2) = m21 y * n1 y + m10 y * m20 y * n0 y ∧
    dot (y 2) (y 2) = n2 y + m21 y ^ 2 * n1 y + m20 y ^ 2 * n0 y := by
  have h0 := (n0_pos hy).ne'
  have h1 := (n01_pos hy).ne'
  have g := det_gram y
  rw [hy] at g
  have e : n01 y = n0 y * dot (y 1) (y 1) - dot (y 0) (y 1) ^ 2 := ar_eq _ _
  change n01 y * _ - _ - n0 y * _ + _ = _ at g
  unfold n1 n2 m10 m20 m21
  generalize n0 y = A at *
  generalize n01 y = P at *
  refine ⟨by field_simp, by field_simp, by field_simp; linarith, by field_simp; ring, ?_⟩
  field_simp
  linear_combination A * g - dot (y 0) (y 2) ^ 2 * e

end

end CubicKernel.Core.BB
