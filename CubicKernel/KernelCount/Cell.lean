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
public import CubicKernel.KernelCount.Sieg

@[expose] public section

/-! # Cells of the Siegel set -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open Matrix Finset CubicKernel.Core.Sh MeasureTheory

theorem cont_dot (i j : Fin 3) : Continuous fun g : GR ↦ dot (mt g i) (mt g j) := by
  unfold dot; fun_prop (disch := exact cont_ent _ _)

theorem cont_n0 : Continuous fun g : GR ↦ n0 (mt g) := cont_dot 0 0

theorem cont_n01 : Continuous fun g : GR ↦ n01 (mt g) := by
  unfold n01 ar
  have := cont_ent 0 0; have := cont_ent 0 1; have := cont_ent 0 2
  have := cont_ent 1 0; have := cont_ent 1 1; have := cont_ent 1 2
  fun_prop

theorem cont_n1 : Continuous fun g : GR ↦ n1 (mt g) := cont_n01.div cont_n0 fun g ↦ (n0_pos g.2).ne'
theorem cont_n2 : Continuous fun g : GR ↦ n2 (mt g) :=
  continuous_const.div cont_n01 fun g ↦ (n01_pos g.2).ne'
theorem cont_m10 : Continuous fun g : GR ↦ m10 (mt g) :=
  (cont_dot 0 1).div cont_n0 fun g ↦ (n0_pos g.2).ne'
theorem cont_m20 : Continuous fun g : GR ↦ m20 (mt g) :=
  (cont_dot 0 2).div cont_n0 fun g ↦ (n0_pos g.2).ne'
theorem cont_m21 : Continuous fun g : GR ↦ m21 (mt g) :=
  ((cont_n0.mul (cont_dot 1 2)).sub ((cont_dot 0 1).mul (cont_dot 0 2))).div cont_n01
    fun g ↦ (n01_pos g.2).ne'

/-- The cell `(i, j)` of the Siegel set. -/
def cell (i j : ℕ) : Set GR := {g | Sieg (mt g) ∧
  (8 ^ i) ^ 2 * n0 (mt g) ≤ 4 * n1 (mt g) ∧ 4 * n1 (mt g) ≤ 64 * (8 ^ i) ^ 2 * n0 (mt g) ∧
  (8 ^ j) ^ 2 * n1 (mt g) ≤ 4 * n2 (mt g) ∧ 4 * n2 (mt g) ≤ 64 * (8 ^ j) ^ 2 * n1 (mt g)}

theorem isClosed_cell (i j : ℕ) : IsClosed (cell i j) := by
  have := cont_n0; have := cont_n1; have := cont_n2
  have := cont_m10; have := cont_m20; have := cont_m21
  simp only [cell, Sieg, Set.setOf_and]
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

theorem exists_scale {a b : ℝ} (ha : 0 < a) (h : a ≤ 4 * b) :
    ∃ i : ℕ, (8 ^ i) ^ 2 * a ≤ 4 * b ∧ 4 * b ≤ 64 * (8 ^ i) ^ 2 * a := by
  obtain ⟨i, h1, h2⟩ := exists_nat_pow_near (x := 4 * b / a) (y := 64)
    ((one_le_div ha).2 h) (by norm_num)
  have e : ((8 : ℝ) ^ i) ^ 2 = 64 ^ i := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [le_div_iff₀ ha] at h1; rw [div_lt_iff₀ ha, pow_succ'] at h2
  exact ⟨i, by rwa [e], by rw [e]; exact h2.le⟩

theorem exists_cell {g : GR} (h : Sieg (mt g)) : ∃ i j, g ∈ cell i j := by
  obtain ⟨i, h1, h2⟩ := exists_scale (n0_pos g.2) h.1
  obtain ⟨j, h3, h4⟩ := exists_scale (n1_pos g.2) h.2.1
  exact ⟨i, j, h, h1, h2, h3, h4⟩

/-- The diagonal matrix moving cell `(i, j)` to the origin. -/
def sc (i j : ℕ) : Fin 3 → ℝ := ![4 ^ i * 2 ^ j, 2 ^ j / 2 ^ i, 1 / (2 ^ i * 4 ^ j)]

theorem sc_prod (i j : ℕ) : sc i j 0 * sc i j 1 * sc i j 2 = 1 := by
  simp only [sc, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  have e : ∀ k : ℕ, (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := fun k ↦ by rw [← mul_pow]; norm_num
  rw [e, e]; field_simp

def scG (i j : ℕ) : GR := CubicKernel.Layers.dg (sc i j) (sc_prod i j)

theorem sc_sq (i j : ℕ) : sc i j 0 ^ 2 = (8 ^ i) ^ 2 * sc i j 1 ^ 2 ∧
    sc i j 1 ^ 2 = (8 ^ j) ^ 2 * sc i j 2 ^ 2 := by
  simp only [sc, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  have e : ∀ k : ℕ, (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := fun k ↦ by rw [← mul_pow]; norm_num
  have e' : ∀ k : ℕ, (8 : ℝ) ^ k = 2 ^ k * 2 ^ k * 2 ^ k := fun k ↦ by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [e, e, e', e']; constructor <;> field_simp

theorem le_of_cube {a : ℝ} (h : a * a * a ≤ 16 * 16 * 16) : a ≤ 16 := by
  by_contra h'; rw [not_le] at h'
  have : 16 * 16 < a * a := by nlinarith
  nlinarith

theorem cube_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a * b * c = 1)
    (h1 : a ≤ 4 * b) (h2 : 4 * b ≤ 64 * a) (h3 : b ≤ 4 * c) (h4 : 4 * c ≤ 64 * b) :
    a ≤ 16 ∧ b ≤ 16 ∧ c ≤ 16 := by
  have k : ∀ x y z u v w : ℝ, 0 < x → 0 < y → 0 < z → x * y * z = 1 → u * (v * w) ≤ 4096 →
      0 ≤ u → 0 ≤ v → x ≤ u * x → x ≤ v * y → x ≤ w * z → x ≤ 16 := by
    intro x y z u v w hx hy hz h huvw hu hv h1 h2 h3
    apply le_of_cube
    calc x * x * x ≤ (u * x) * (v * y) * (w * z) := by gcongr
      _ = u * (v * w) := by linear_combination (u * (v * w)) * h
      _ ≤ _ := by linarith
  exact ⟨k a b c 1 4 16 ha hb hc h (by norm_num) (by norm_num) (by norm_num) (by linarith) h1
      (by linarith),
    k b a c 1 16 4 hb ha hc (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by linarith) h3,
    k c a b 1 256 16 hc ha hb (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by linarith)⟩

end

end CubicKernel.Core.BB
