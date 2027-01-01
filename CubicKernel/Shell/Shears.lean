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
public import CubicKernel.Shell.NoAtom
public import CubicKernel.Shell.Orb

@[expose] public section

/-! # Shears in SL3(R) -/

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

/-- The shear `1 + s E₁₂`. -/
def sh₀ (s : ℝ) : GR := tv (i := 1) (j := 2) (by decide) s
/-- The shear `1 + s E₂₁`. -/
def sh₁ (s : ℝ) : GR := tv (i := 2) (j := 1) (by decide) s

theorem mat_sh₀ (s : ℝ) : mat (sh₀ s) = !![1, 0, 0; 0, 1, s; 0, 0, 1] := by
  ext i j; rw [sh₀, tv_apply]; fin_cases i <;> fin_cases j <;> simp

theorem mat_sh₁ (s : ℝ) : mat (sh₁ s) = !![1, 0, 0; 0, 1, 0; 0, s, 1] := by
  ext i j; rw [sh₁, tv_apply]; fin_cases i <;> fin_cases j <;> simp

theorem mat_v (a b : ℝ) : mat (vHom (.ofAdd (pt a b))) = !![1, a, b; 0, 1, 0; 0, 0, 1] := rfl

/-- The shear data in `SL₃(ℝ)`. -/
def shears : Shears GR where
  v := vHom
  s₀ := sh₀
  s₁ := sh₁
  h₀ s a b := by
    apply sl_ext
    simp only [mat_mul, mat_sh₀, mat_v, Matrix.mul_fin_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  h₁ s a b := by
    apply sl_ext
    simp only [mat_mul, mat_sh₁, mat_v, Matrix.mul_fin_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring

theorem v_mul_dX {X : ℝ} (hX : 0 < X) (a b : ℝ) :
    vHom (.ofAdd (pt a b)) * dX X = dX X * vHom (.ofAdd (pt (3 * a) (-(3 * X ^ 3)⁻¹ * b))) := by
  rw [vHom_pt, vHom_pt, dX, dif_pos hX]
  refine (dg_mul_un _ _ ?_ ?_).symm
  · simp [dv]; ring
  · simp [dv]; field_simp

theorem nrm_sh₀ {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : nrm (sh₀ s) ≤ 1 := by
  simp [nrm, mt, mat_sh₀, Fin.sum_univ_three, abs_of_nonneg h0, h1]

theorem nrm_sh₁_inv {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : nrm (sh₁ s)⁻¹ ≤ 1 := by
  rw [show (sh₁ s)⁻¹ = sh₁ (-s) from tv_inv (i := 2) (j := 1) (by decide) _]
  simp [nrm, mt, mat_sh₁, Fin.sum_univ_three, abs_of_nonneg h0, h1]

/-- The number of shears used at scale `X`. -/
def mX (X : ℝ) : ℕ := ⌊X ^ (1 / 2 : ℝ)⌋₊

theorem mX_spec {X : ℝ} (hX : 16 ≤ X) :
    0 < mX X ∧ X ^ (1 / 2 : ℝ) / 2 ≤ mX X ∧
      (3 * (mX X : ℝ) ^ 2) ^ 2 * |-(3 * X ^ 3)⁻¹| ≤ |(3 : ℝ)| := by
  have hX0 : 0 < X := by linarith
  rw [mX, ← Real.sqrt_eq_rpow]
  have h4 : 4 ≤ √X := Real.le_sqrt_of_sq_le (by linarith)
  have hle : (⌊√X⌋₊ : ℝ) ≤ √X := Nat.floor_le (by linarith)
  have hlt : √X < ⌊√X⌋₊ + 1 := Nat.lt_floor_add_one _
  have hsq : (⌊√X⌋₊ : ℝ) ^ 2 ≤ X := (pow_le_pow_left₀ (by positivity) hle 2).trans
    (Real.sq_sqrt hX0.le).le
  refine ⟨Nat.floor_pos.2 (by linarith), by linarith, ?_⟩
  rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by norm_num), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  have : ((⌊√X⌋₊ : ℝ) ^ 2) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
  nlinarith [sq_nonneg X]

end

end CubicKernel.Core.Sh
