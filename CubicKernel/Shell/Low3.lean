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
public import CubicKernel.Shell.Low2
public import CubicKernel.Shell.Meas

@[expose] public section

/-! # Lower bound for the kernel -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open MeasureTheory Finset

theorem ker_ge {r X c : ℝ} (hc : c ≤ haar.real (smallS X)) {c₁ c₂ s t : GR}
    (h1 : ∀ e ∈ smallS X, c₁ * e * s⁻¹ ∈ ball r)
    (h2 : ∀ e ∈ smallS X, c₂⁻¹ * ((dX X)⁻¹ * e * dX X) * t ∈ ball r) :
    c ≤ ker (plat r) (s * dX X * t) (c₁ * dX X * c₂) := by
  refine hc.trans ?_
  have ha := cc_plat r
  have hcc : Cc fun x ↦ plat r x * plat r ((c₁ * dX X * c₂)⁻¹ * x * (s * dX X * t)) :=
    ha.mul_right ((ha.shiftR _).shiftL _).cont
  rw [ker, ← integral_right s⁻¹, ← integral_left c₁]
  set F := fun e ↦ plat r (c₁ * e * s⁻¹) *
    plat r ((c₁ * dX X * c₂)⁻¹ * (c₁ * e * s⁻¹) * (s * dX X * t))
  have hF : Integrable F haar := ((hcc.shiftR s⁻¹).shiftL c₁).int
  refine le_trans ?_ (setIntegral_le_integral (s := smallS X) hF
    (ae_of_all _ fun _ ↦ mul_nonneg (plat_nonneg _ _) (plat_nonneg _ _)))
  rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) (isClosed_smallS X).measurableSet fun e he ↦ ?_]
  · simp
  · simp only [F]
    rw [plat_eq (h1 e he), show (c₁ * dX X * c₂)⁻¹ * (c₁ * e * s⁻¹) * (s * dX X * t) =
      c₂⁻¹ * ((dX X)⁻¹ * e * dX X) * t by group, plat_eq (h2 e he), mul_one]

/-- For every radius there is a bump whose averaged kernel is `≫ X⁻⁶` on `B dX B`. -/
theorem exists_bump_ge (R : ℝ) : ∃ r c : ℝ, 0 ≤ r ∧ 0 < c ∧ ∀ X : ℝ, 16 ≤ X →
    ∀ c₁ ∈ ball R, ∀ c₂ ∈ ball R, c / X ^ 6 ≤ kavg (plat r) X (c₁ * dX X * c₂) := by
  obtain ⟨c, hc, hvol⟩ := exists_vol_smallS
  obtain ⟨r1, h1⟩ := exists_ball_inv R
  obtain ⟨r1', h1'⟩ := exists_ball_inv 1
  obtain ⟨r2, h2⟩ := exists_ball_mul (max R r1) 81
  obtain ⟨r3, h3⟩ := exists_ball_mul r2 (max 1 r1')
  have m1 : ∀ {x : GR} {u v : ℝ}, x ∈ ball u → u ≤ v → x ∈ ball v := fun h h' ↦
    le_trans (α := ℝ) h h'
  refine ⟨max r3 0, c, le_max_right _ _, hc, fun X hX c₁ hc₁ c₂ hc₂ ↦ ?_⟩
  have hn : 0 < mX X ^ 2 := pow_pos (mX_spec hX).1 2
  have hn' : ((mX X ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have key : ∀ i ∈ range (mX X ^ 2), ∀ j ∈ range (mX X ^ 2),
      c / X ^ 6 ≤ ker (plat (max r3 0)) (mm X i j) (c₁ * dX X * c₂) := fun i hi j hj ↦ by
    obtain ⟨a0, a1⟩ := sh_mem (mem_range.1 hi)
    obtain ⟨b0, b1⟩ := sh_mem (mem_range.1 hj)
    refine ker_ge (hvol X (by linarith)) (fun e he ↦ ?_) fun e he ↦ ?_
    · exact m1 (h3 _ (h2 _ (m1 hc₁ (le_max_left _ _)) _ (m1 (u := 1) he.1 (by norm_num))) _
        (m1 (h1' _ (nrm_sh₁_inv b0 b1)) (le_max_right _ _))) (le_max_left _ _)
    · have := ((small_of he).conj (by linarith)).nrm_le
      exact m1 (h3 _ (h2 _ (m1 (h1 _ hc₂) (le_max_right _ _)) _ (m1 this (by norm_num))) _
        (m1 (nrm_sh₀ a0 a1) (le_max_left _ _))) (le_max_left _ _)
  calc c / X ^ 6 = ((mX X ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * ∑ _i ∈ range (mX X ^ 2),
        ∑ _j ∈ range (mX X ^ 2), c / X ^ 6 := by
        simp only [sum_const, card_range, nsmul_eq_mul]; field_simp
    _ ≤ _ := by
        unfold kavg; gcongr with i hi j hj; exact key i hi j hj

end

end CubicKernel.Core.Sh
