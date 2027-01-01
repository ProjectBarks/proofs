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
public import CubicKernel.Shell.Haar
public import CubicKernel.Shell.Orb

@[expose] public section

/-! # Elements that stay small under conjugation -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open CubicKernel.Layers

/-- Lower unipotent element in the last row. -/
def lo (p q : ℝ) : GR := ⟨!![1, 0, 0; 0, 1, 0; p, q, 1], by simp [Matrix.det_fin_three]⟩

theorem mt_lo (p q : ℝ) : mt (lo p q) = !![1, 0, 0; 0, 1, 0; p, q, 1] := rfl

theorem mt_mul (g h : GR) : mt (g * h) = mt g * mt h := rfl

/-- Entrywise closeness to `1`. -/
def Near (r : ℝ) (g : GR) : Prop := ∀ i j, |mt g i j - (1 : M3 ℝ) i j| ≤ r

theorem near_of_nrm {r : ℝ} {g : GR} (h : nrm g ≤ r) : Near r g := fun i j ↦ (ent_le_nrm g i j).trans h

theorem Near.nrm_le {r : ℝ} {g : GR} (h : Near r g) : nrm g ≤ 9 * r := Sh.nrm_le h

theorem near_lo {r p q : ℝ} (hp : |p| ≤ r) (hq : |q| ≤ r) : Near r (lo p q) := by
  have hr := (abs_nonneg p).trans hp
  intro i j; rw [mt_lo]; fin_cases i <;> fin_cases j <;> simp [hp, hq, hr]

theorem lo_mul_top (p q : ℝ) (g : GR) {i : Fin 3} (hi : i ≠ 2) (j : Fin 3) :
    mt (lo p q * g) i j = mt g i j := by
  rw [mt_mul, mt_lo, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> simp_all

theorem lo_mul_bot (p q : ℝ) (g : GR) (j : Fin 3) :
    mt (lo p q * g) 2 j = p * mt g 0 j + q * mt g 1 j + mt g 2 j := by
  rw [mt_mul, mt_lo, Matrix.mul_apply, Fin.sum_univ_three]; simp

theorem near_lo_mul {r s p q : ℝ} {g : GR} (hg : Near r g) (hp : |p| ≤ s) (hq : |q| ≤ s) :
    Near (r + 2 * s * (1 + r)) (lo p q * g) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (hg 0 0)
  have hs : 0 ≤ s := (abs_nonneg _).trans hp
  have hb : ∀ i j, |mt g i j| ≤ 1 + r := fun i j ↦ by
    have h2 : |(1 : M3 ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
    linarith [abs_sub_abs_le_abs_sub (mt g i j) ((1 : M3 ℝ) i j), hg i j]
  intro i j
  by_cases hi : i = 2
  · subst hi
    rw [lo_mul_bot]
    have h1 : |p * mt g 0 j| ≤ s * (1 + r) := by rw [abs_mul]; gcongr; exact hb _ _
    have h2 : |q * mt g 1 j| ≤ s * (1 + r) := by rw [abs_mul]; gcongr; exact hb _ _
    have := abs_le.1 h1; have := abs_le.1 h2; have := abs_le.1 (hg 2 j)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [lo_mul_top p q g hi]
    have : 0 ≤ 2 * s * (1 + r) := by positivity
    linarith [hg i j]

theorem mt_conj {X : ℝ} (hX : 0 < X) (e : GR) (i j : Fin 3) :
    mt ((dX X)⁻¹ * e * dX X) i j = mt e i j * (dv X j / dv X i) := by
  have hne : ∀ i, dv X i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [dv] <;> positivity
  have hinv : mt (dX X)⁻¹ = Matrix.diagonal fun i ↦ (dv X i)⁻¹ := mat_inv_eq (by
    change (dX X : M3 ℝ) * _ = _
    rw [mat_dX hX, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hne i))
  rw [mt_mul, mt_mul, hinv, show mt (dX X) = _ from mat_dX hX, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  ring

/-- `e` and `d⁻¹ e d` are both small. -/
def Small (X : ℝ) (e : GR) : Prop := Near 1 e ∧ |mt e 2 0| ≤ (X ^ 3)⁻¹ ∧ |mt e 2 1| ≤ (X ^ 3)⁻¹

theorem abs_dv {X : ℝ} (hX : 0 < X) :
    |dv X 0| = X ∧ |dv X 1| = 3 * X ∧ |dv X 2| = (3 * X ^ 2)⁻¹ := by
  simp [dv, abs_of_pos hX]

theorem ratio_le {X : ℝ} (hX : 1 ≤ X) (i j : Fin 3) (h : ¬ (i = 2 ∧ j ≠ 2)) :
    |dv X j / dv X i| ≤ 9 := by
  have hX0 : 0 < X := by linarith
  obtain ⟨d0, d1, d2⟩ := abs_dv hX0
  have d2' : (3 * X ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have d2p : 0 < (3 * X ^ 2)⁻¹ := by positivity
  rw [abs_div]
  fin_cases i <;> fin_cases j <;> simp at h <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, d0, d1, d2] <;>
    rw [div_le_iff₀ (by positivity)] <;> linarith

theorem ratio_le' {X : ℝ} (hX : 1 ≤ X) (j : Fin 3) (h : j ≠ 2) :
    |dv X j / dv X 2| ≤ 9 * X ^ 3 := by
  have hX0 : 0 < X := by linarith
  obtain ⟨d0, d1, d2⟩ := abs_dv hX0
  have : 0 < X ^ 3 := by positivity
  rw [abs_div, d2, div_inv_eq_mul]
  fin_cases j <;> simp at h <;> simp only [Fin.zero_eta, Fin.mk_one, d0, d1] <;> nlinarith

theorem Small.conj {X : ℝ} (hX : 1 ≤ X) {e : GR} (h : Small X e) :
    Near 9 ((dX X)⁻¹ * e * dX X) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨h1, h2, h3⟩ := h
  intro i j
  have hne : dv X i ≠ 0 := by fin_cases i <;> simp [dv] <;> positivity
  have : (1 : M3 ℝ) i j = (1 : M3 ℝ) i j * (dv X j / dv X i) := by
    by_cases hij : i = j
    · subst hij; rw [div_self hne, mul_one]
    · rw [Matrix.one_apply_ne hij, zero_mul]
  rw [mt_conj hX0, this, ← sub_mul, abs_mul]
  by_cases hc : i = 2 ∧ j ≠ 2
  · obtain ⟨rfl, hj⟩ := hc
    have : |mt e 2 j| ≤ (X ^ 3)⁻¹ := by fin_cases j <;> simp_all
    rw [Matrix.one_apply_ne (Ne.symm hj), sub_zero]
    calc _ ≤ (X ^ 3)⁻¹ * (9 * X ^ 3) := by gcongr; exact ratio_le' hX j hj
      _ = 9 := by field_simp
  · exact (mul_le_of_le_one_left (abs_nonneg _) (h1 i j)).trans (ratio_le hX i j hc)

end

end CubicKernel.Core.Sh
