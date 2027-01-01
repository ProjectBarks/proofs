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
public import CubicKernel.KernelCount.GS

@[expose] public section

/-! # Reduction theory for SL3(Z) -/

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

/-- The combination of the rows of `y` with integral coefficients `v`. -/
def cmb (v : Fin 3 → ℤ) (y : M3 ℝ) : Fin 3 → ℝ := fun j ↦ v 0 * y 0 j + v 1 * y 1 j + v 2 * y 2 j

theorem cmb_mul (v : Fin 3 → ℤ) (γ : GZ) (x : M3 ℝ) :
    cmb v (mt (inc γ) * x) = cmb (v ᵥ* (γ : M3 ℤ)) x := by
  ext j; simp [cmb, mul_app, inc_apply, vecMul, dotProduct, Fin.sum_univ_three]; ring

theorem row_mul (γ : GZ) (x : M3 ℝ) (i : Fin 3) : (mt (inc γ) * x) i = cmb ((γ : M3 ℤ) i) x := by
  ext j; exact mul_app _ _ _ _

theorem cmb_single (x : M3 ℝ) (i : Fin 3) : cmb (Pi.single i 1) x = x i := by
  ext j; fin_cases i <;> simp [cmb]

theorem cmb_add (v w : Fin 3 → ℤ) (c : ℤ) (x : M3 ℝ) (j : Fin 3) :
    cmb (v + c • w) x j = cmb v x j + c * cmb w x j := by
  simp [cmb]; ring

theorem det_inc_mul (γ : GZ) (x : GR) : (mt (inc γ) * mt x).det = 1 := (inc γ * x).2

theorem mt_mul_inv (x : GR) : mt x * mt x⁻¹ = 1 := CubicKernel.Layers.mat_mul_inv x

theorem cmb_inv (v : Fin 3 → ℤ) (x : GR) (j : Fin 3) :
    (v j : ℝ) = cmb v (mt x) 0 * mt x⁻¹ 0 j + cmb v (mt x) 1 * mt x⁻¹ 1 j +
      cmb v (mt x) 2 * mt x⁻¹ 2 j := by
  have : ∀ i, (mt x * mt x⁻¹) i j = (1 : M3 ℝ) i j := fun i ↦ by rw [mt_mul_inv]
  simp only [mul_app] at this
  have e2 : (v j : ℝ) = v 0 * (1 : M3 ℝ) 0 j + v 1 * (1 : M3 ℝ) 1 j + v 2 * (1 : M3 ℝ) 2 j := by
    fin_cases j <;> simp [Matrix.one_apply]
  rw [e2, ← this, ← this, ← this]; unfold cmb; ring

/-- Only finitely many integral combinations of the rows have bounded length. -/
theorem finite_cmb (x : GR) (B : ℝ) :
    {v : Fin 3 → ℤ | dot (cmb v (mt x)) (cmb v (mt x)) ≤ B}.Finite := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, Bnd r (mt x⁻¹) := ⟨_, bnd_of_nrm le_rfl⟩
  have hr0 := hr.nonneg
  let N : ℤ := ⌈3 * ((|B| + 1) * r)⌉
  refine (Set.Finite.pi (t := fun _ : Fin 3 ↦ Set.Icc (-N) N) fun _ ↦ Set.finite_Icc _ _).subset
    fun v hv j _ ↦ ?_
  have hv' : dot (cmb v (mt x)) (cmb v (mt x)) ≤ (|B| + 1) * (|B| + 1) := by
    have : dot (cmb v (mt x)) (cmb v (mt x)) ≤ B := hv
    nlinarith [abs_nonneg B, le_abs_self B]
  have hb := abs_le_of_dot (by positivity) hv'
  have h3 := abs_le.1 (abs3_le (abs_mul_le' (hb 0) (hr 0 j)) (abs_mul_le' (hb 1) (hr 1 j))
    (abs_mul_le' (hb 2) (hr 2 j)))
  rw [← cmb_inv] at h3
  have hN : 3 * ((|B| + 1) * r) ≤ N := Int.le_ceil _
  constructor
  · exact_mod_cast (show -(N : ℝ) ≤ v j by linarith)
  · exact_mod_cast (show (v j : ℝ) ≤ N by linarith)

theorem exists_min_cmb (x : GR) : ∃ c > 0, ∀ v : Fin 3 → ℤ, v ≠ 0 →
    c ≤ dot (cmb v (mt x)) (cmb v (mt x)) := by
  let f := fun v : Fin 3 → ℤ ↦ dot (cmb v (mt x)) (cmb v (mt x))
  have hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < f v := fun v hv ↦ by
    refine lt_of_le_of_ne (dot_self_nonneg _) fun h ↦ hv ?_
    have z : ∀ j, cmb v (mt x) j = 0 := fun j ↦
      mul_self_eq_zero.1 (le_antisymm ((sq_le_dot _ j).trans h.ge) (mul_self_nonneg _))
    ext j
    have := cmb_inv v x j
    simp only [z, zero_mul, add_zero] at this
    exact_mod_cast this
  have h0 : (Pi.single 0 1 : Fin 3 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  let S : Set (Fin 3 → ℤ) := {v | v ≠ 0 ∧ f v ≤ f (Pi.single 0 1)}
  have hS : S.Finite := (finite_cmb x (f (Pi.single 0 1))).subset fun v hv ↦ hv.2
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image S f hS ⟨_, h0, le_rfl⟩
  refine ⟨f v, hpos v hv.1, fun w hw ↦ ?_⟩
  by_cases h : f w ≤ f (Pi.single 0 1)
  · exact hmin w ⟨hw, h⟩
  · exact hv.2.trans (not_le.1 h).le

/-- The matrix whose rows are the cross products of pairs of rows of `x`. -/
def dual (x : GR) : GR := ⟨(mt x⁻¹)ᵀ, by rw [det_transpose]; exact (x⁻¹).2⟩

theorem ar_cmb (v w : Fin 3 → ℤ) (x : GR) :
    ar (cmb v (mt x)) (cmb w (mt x)) = dot (cmb (crossProduct v w) (mt (dual x)))
      (cmb (crossProduct v w) (mt (dual x))) := by
  change _ = dot (cmb _ (mt x).adjugateᵀ) (cmb _ (mt x).adjugateᵀ)
  rw [adjugate_fin_three]
  simp [ar, dot, cmb, cross_apply]; ring

/-- The height minimized in reduction. -/
def ht (y : M3 ℝ) : ℝ := n0 y * n01 y

theorem ne_zero_of_dot {v : Fin 3 → ℤ} {y : M3 ℝ} (h : 0 < dot (cmb v y) (cmb v y)) : v ≠ 0 := by
  rintro rfl; simp [cmb, dot] at h

theorem exists_min_ht (x : GR) :
    ∃ γ : GZ, ∀ δ : GZ, ht (mt (inc γ) * mt x) ≤ ht (mt (inc δ) * mt x) := by
  obtain ⟨c, hc, hc'⟩ := exists_min_cmb x
  obtain ⟨d, hd, hd'⟩ := exists_min_cmb (dual x)
  let a := fun γ : GZ ↦ n0 (mt (inc γ) * mt x)
  let b := fun γ : GZ ↦ n01 (mt (inc γ) * mt x)
  have ea : ∀ γ, a γ = dot (cmb (CubicKernel.Layers.mat γ 0) (mt x)) (cmb (CubicKernel.Layers.mat γ 0) (mt x)) := fun γ ↦ by
    simp only [a, n0, row_mul]
  have eb : ∀ γ, b γ = dot (cmb (crossProduct (CubicKernel.Layers.mat γ 0) (CubicKernel.Layers.mat γ 1)) (mt (dual x)))
      (cmb (crossProduct (CubicKernel.Layers.mat γ 0) (CubicKernel.Layers.mat γ 1)) (mt (dual x))) := fun γ ↦ by
    simp only [b, n01, row_mul, ar_cmb]
  have ha : ∀ γ, c ≤ a γ := fun γ ↦ by
    have : 0 < a γ := n0_pos (det_inc_mul γ x)
    rw [ea] at this ⊢; exact hc' _ (ne_zero_of_dot this)
  have hb : ∀ γ, d ≤ b γ := fun γ ↦ by
    have : 0 < b γ := n01_pos (det_inc_mul γ x)
    rw [eb] at this ⊢; exact hd' _ (ne_zero_of_dot this)
  let H := a 1 * b 1
  let T : Set GZ := {γ | a γ * b γ ≤ H}
  have hT : ((fun γ ↦ a γ * b γ) '' T).Finite := by
    refine (((finite_cmb x (H / d)).prod (finite_cmb (dual x) (H / c))).image fun p ↦
      dot (cmb p.1 (mt x)) (cmb p.1 (mt x)) *
        dot (cmb p.2 (mt (dual x))) (cmb p.2 (mt (dual x)))).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hγ : a γ * b γ ≤ H := hγ
    refine ⟨((γ : M3 ℤ) 0, crossProduct (CubicKernel.Layers.mat γ 0) (CubicKernel.Layers.mat γ 1)), ⟨?_, ?_⟩,
      by simp only [ea, eb]⟩
    · change dot (cmb (CubicKernel.Layers.mat γ 0) (mt x)) (cmb (CubicKernel.Layers.mat γ 0) (mt x)) ≤ H / d; rw [← ea, le_div_iff₀ hd]
      exact (mul_le_mul_of_nonneg_left (hb γ) (hc.le.trans (ha γ))).trans hγ
    · change dot (cmb (crossProduct (CubicKernel.Layers.mat γ 0) (CubicKernel.Layers.mat γ 1)) (mt (dual x))) (cmb (crossProduct (CubicKernel.Layers.mat γ 0) (CubicKernel.Layers.mat γ 1)) (mt (dual x))) ≤ H / c; rw [← eb, le_div_iff₀ hc, mul_comm]
      exact (mul_le_mul_of_nonneg_right (ha γ) (hd.le.trans (hb γ))).trans hγ
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hmin⟩ := Set.exists_min_image _ id hT ⟨_, 1, show a 1 * b 1 ≤ H from le_rfl, rfl⟩
  refine ⟨γ, fun δ ↦ ?_⟩
  by_cases h : a δ * b δ ≤ H
  · exact hmin _ ⟨δ, h, rfl⟩
  · exact le_trans hγ (not_le.1 h).le

end

end CubicKernel.Core.BB
