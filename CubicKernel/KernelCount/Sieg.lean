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
public import CubicKernel.KernelCount.Red

@[expose] public section

/-! # A Siegel set for SL3(Z) -/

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

/-- `u + c • v`. -/
def ax (u : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun j ↦ u j + c * v j

theorem dot_ax_l (u v w : Fin 3 → ℝ) (c : ℝ) : dot (ax u c v) w = dot u w + c * dot v w := by
  unfold dot ax; ring

theorem dot_ax_r (u v w : Fin 3 → ℝ) (c : ℝ) : dot w (ax u c v) = dot w u + c * dot w v := by
  unfold dot ax; ring

theorem dot_neg_r (u v : Fin 3 → ℝ) : dot u (-v) = -dot u v := by simp [dot]; ring
theorem dot_neg_l (u v : Fin 3 → ℝ) : dot (-u) v = -dot u v := by simp [dot]; ring

theorem ar_ax (u v : Fin 3 → ℝ) (c : ℝ) : ar u (ax v c u) = ar u v := by unfold ar ax; ring

/-- The integral matrix with the given rows. -/
def rows (a b c : Fin 3 → ℤ) (h : (Matrix.of ![a, b, c]).det = 1) : GZ := ⟨Matrix.of ![a, b, c], h⟩

theorem rows_mul (a b c : Fin 3 → ℤ) (h) (y : M3 ℝ) :
    (mt (inc (rows a b c h)) * y) 0 = cmb a y ∧ (mt (inc (rows a b c h)) * y) 1 = cmb b y ∧
      (mt (inc (rows a b c h)) * y) 2 = cmb c y := ⟨row_mul _ _ _, row_mul _ _ _, row_mul _ _ _⟩

theorem abs_round (t : ℝ) : |t + ((-round t : ℤ) : ℝ)| ≤ 1 / 2 := by
  push_cast; rw [← sub_eq_add_neg]; exact abs_sub_round t

theorem sq_le_quarter {t : ℝ} (h : |t| ≤ 1 / 2) : t ^ 2 ≤ 1 / 4 := by
  have := abs_le.1 h; nlinarith

/-- The Siegel set. -/
def Sieg (y : M3 ℝ) : Prop :=
  n0 y ≤ 4 * n1 y ∧ n1 y ≤ 4 * n2 y ∧ |m10 y| ≤ 1 ∧ |m20 y| ≤ 1 ∧ |m21 y| ≤ 1

/-- A minimizer of the height satisfies the Siegel inequalities. -/
theorem sieg_ineq {y : M3 ℝ} (hy : y.det = 1) (hmin : ∀ δ : GZ, ht y ≤ ht (mt (inc δ) * y)) :
    n0 y ≤ 4 * n1 y ∧ n1 y ≤ 4 * n2 y := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gram hy
  have h0 := n0_pos hy; have h1 := n1_pos hy; have h01 := n01_pos hy
  have e0 : dot (y 0) (y 0) = n0 y := rfl
  constructor
  · set k := -round (m10 y)
    have hk := sq_le_quarter (abs_round (m10 y))
    have := hmin (rows ![k, 1, 0] ![-1, 0, 0] ![0, 0, 1] (by simp [det_fin_three]))
    obtain ⟨r0, r1, -⟩ := rows_mul ![k, 1, 0] ![-1, 0, 0] ![0, 0, 1] (by simp [det_fin_three]) y
    have c0 : cmb ![k, 1, 0] y = ax (y 1) k (y 0) := by ext; simp [cmb, ax]; ring
    have c1 : cmb ![-1, 0, 0] y = -y 0 := by ext; simp [cmb]
    have : n0 y * n01 y ≤ dot (ax (y 1) k (y 0)) (ax (y 1) k (y 0)) * n01 y := by
      unfold ht n0 n01 at this; rw [r0, r1, c0, c1] at this
      have q : ar (ax (y 1) k (y 0)) (-y 0) = ar (y 0) (y 1) := by
        simp only [ar, ax, Pi.neg_apply]; ring
      rw [q] at this; exact this
    have := le_of_mul_le_mul_right this h01
    simp only [dot_ax_l, dot_ax_r, dot_comm (y 1) (y 0), g1, g3, e0] at this
    nlinarith [mul_le_mul_of_nonneg_right hk h0.le]
  · set k := -round (m21 y)
    have hk := sq_le_quarter (abs_round (m21 y))
    have := hmin (rows ![1, 0, 0] ![0, k, 1] ![0, -1, 0] (by simp [det_fin_three]))
    obtain ⟨r0, r1, -⟩ := rows_mul ![1, 0, 0] ![0, k, 1] ![0, -1, 0] (by simp [det_fin_three]) y
    have c0 : cmb ![1, 0, 0] y = y 0 := by ext; simp [cmb]
    have c1 : cmb ![0, k, 1] y = ax (y 2) k (y 1) := by ext; simp [cmb, ax]; ring
    have : n0 y * n01 y ≤ n0 y * ar (y 0) (ax (y 2) k (y 1)) := by
      unfold ht n0 n01 at this; rw [r0, r1, c0, c1] at this
      exact this
    have := le_of_mul_le_mul_left this h0
    have e1 : n01 y = n0 y * n1 y := by unfold n1; field_simp
    rw [ar_eq] at this
    simp only [dot_ax_l, dot_ax_r, dot_comm (y 2) (y 1), g1, g2, g3, g4, g5, e0] at this
    rw [e1] at this
    have := le_of_mul_le_mul_left (show n0 y * n1 y ≤ n0 y * (n2 y + (m21 y + k) ^ 2 * n1 y) by
      linarith) h0
    nlinarith [mul_le_mul_of_nonneg_right hk h1.le]

/-- The lower unipotent integral matrix. -/
def lowZ (a b c : ℤ) : GZ := rows ![1, 0, 0] ![a, 1, 0] ![b, c, 1] (by simp [det_fin_three])

theorem lowZ_rows (a b c : ℤ) (y : M3 ℝ) :
    (mt (inc (lowZ a b c)) * y) 0 = y 0 ∧ (mt (inc (lowZ a b c)) * y) 1 = ax (y 1) a (y 0) ∧
      (mt (inc (lowZ a b c)) * y) 2 = ax (ax (y 2) c (y 1)) b (y 0) := by
  obtain ⟨r0, r1, r2⟩ := rows_mul ![1, 0, 0] ![a, 1, 0] ![b, c, 1] (by simp [det_fin_three]) y
  unfold lowZ; rw [r0, r1, r2]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [cmb, ax] <;> ring

theorem lowZ_coords (a b c : ℤ) {y : M3 ℝ} (hy : y.det = 1) :
    n0 (mt (inc (lowZ a b c)) * y) = n0 y ∧ n01 (mt (inc (lowZ a b c)) * y) = n01 y ∧
    m10 (mt (inc (lowZ a b c)) * y) = m10 y + a ∧
    m20 (mt (inc (lowZ a b c)) * y) = m20 y + c * m10 y + b ∧
    m21 (mt (inc (lowZ a b c)) * y) = m21 y + c := by
  obtain ⟨r0, r1, r2⟩ := lowZ_rows a b c y
  have h0 := (n0_pos hy).ne'
  have h1 := (n01_pos hy).ne'
  have e : n01 y = n0 y * dot (y 1) (y 1) - dot (y 0) (y 1) ^ 2 := ar_eq _ _
  have e' : dot (y 0) (y 0) = n0 y := rfl
  unfold m10 m20 m21
  rw [show n01 (mt (inc (lowZ a b c)) * y) = n01 y by unfold n01; rw [r0, r1, ar_ax],
    show n0 (mt (inc (lowZ a b c)) * y) = n0 y by unfold n0; rw [r0], r0, r1, r2]
  simp only [dot_ax_l, dot_ax_r, dot_comm (y 1) (y 0), e', true_and]
  generalize n0 y = A at *
  generalize n01 y = P at *
  refine ⟨by field_simp, by field_simp, ?_⟩
  field_simp
  linear_combination (-(c : ℝ)) * e

theorem exists_sieg (x : GR) : ∃ γ : GZ, Sieg (mt (inc γ * x)) := by
  obtain ⟨γ, hγ⟩ := exists_min_ht x
  have hy := det_inc_mul γ x
  obtain ⟨s1, s2⟩ := sieg_ineq hy fun δ ↦ by
    have := hγ (δ * γ); rwa [map_mul, mt_mul, mul_assoc] at this
  set y := mt (inc γ) * mt x
  obtain ⟨e0, e1, e2, e3, e4⟩ := lowZ_coords (-round (m10 y))
    (-round (m20 y + ((-round (m21 y) : ℤ) : ℝ) * m10 y)) (-round (m21 y)) hy
  refine ⟨lowZ (-round (m10 y)) (-round (m20 y + ((-round (m21 y) : ℤ) : ℝ) * m10 y))
    (-round (m21 y)) * γ, ?_⟩
  rw [map_mul, mul_assoc, mt_mul]
  change Sieg (_ * y)
  unfold Sieg n1 n2
  rw [e0, e1, e2, e3, e4]
  exact ⟨s1, s2, (abs_round _).trans (by norm_num), (abs_round _).trans (by norm_num),
    (abs_round _).trans (by norm_num)⟩

end

end CubicKernel.Core.BB
