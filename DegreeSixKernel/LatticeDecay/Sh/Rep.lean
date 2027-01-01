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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Orthogonal representations on pre-Hilbert spaces -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Sh

noncomputable section

open Finset

/-- An orthogonal representation of `G` on a real space with a positive semidefinite form. -/
structure Rep (G E : Type) [Group G] [AddCommGroup E] [Module ℝ E] where
  ip : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  symm : ∀ x y, ip x y = ip y x
  nonneg : ∀ x, 0 ≤ ip x x
  act : G →* (E →ₗ[ℝ] E)
  inv : ∀ g x y, ip (act g x) (act g y) = ip x y

namespace Rep

variable {G E : Type} [Group G] [AddCommGroup E] [Module ℝ E] (R : Rep G E)

theorem act_mul (g h : G) (x : E) : R.act (g * h) x = R.act g (R.act h x) := by
  rw [map_mul]; rfl

theorem act_one (x : E) : R.act 1 x = x := by rw [map_one]; rfl

theorem ip_act_left (g : G) (x y : E) : R.ip (R.act g x) y = R.ip x (R.act g⁻¹ y) := by
  rw [← R.inv g x, ← act_mul, mul_inv_cancel, act_one]

theorem ip_act_right (g : G) (x y : E) : R.ip x (R.act g y) = R.ip (R.act g⁻¹ x) y := by
  rw [ip_act_left, inv_inv]

theorem ip_act_act (g h : G) (x y : E) :
    R.ip (R.act g x) (R.act h y) = R.ip (R.act (h⁻¹ * g) x) y := by
  rw [act_mul, ← ip_act_right]

/-- Squared norm. -/
def n2 (x : E) : ℝ := R.ip x x

theorem n2_nonneg (x : E) : 0 ≤ R.n2 x := R.nonneg x

theorem n2_act (g : G) (x : E) : R.n2 (R.act g x) = R.n2 x := R.inv g x x

theorem n2_add (x y : E) : R.n2 (x + y) = R.n2 x + R.n2 y + 2 * R.ip x y := by
  simp only [n2, map_add, LinearMap.add_apply, R.symm y x]; ring

theorem n2_sub (x y : E) : R.n2 (x - y) = R.n2 x + R.n2 y - 2 * R.ip x y := by
  simp only [n2, map_sub, LinearMap.sub_apply, R.symm y x]; ring

theorem n2_smul (c : ℝ) (x : E) : R.n2 (c • x) = c ^ 2 * R.n2 x := by
  simp only [n2, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

theorem n2_neg (x : E) : R.n2 (-x) = R.n2 x := by simp [n2]

theorem n2_sub_comm (x y : E) : R.n2 (x - y) = R.n2 (y - x) := by
  rw [← neg_sub, n2_neg]

/-- Weighted AM-GM form of Cauchy–Schwarz. -/
theorem ip_le_amgm (x y : E) {l : ℝ} (hl : 0 < l) :
    R.ip x y ≤ (l * R.n2 x + R.n2 y / l) / 2 := by
  have h := R.n2_nonneg (l • x - y)
  rw [n2_sub, n2_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rw [show (l * R.n2 x + R.n2 y / l) / 2 = (l ^ 2 * R.n2 x + R.n2 y) / (2 * l) by
    field_simp, le_div_iff₀ (by positivity)]
  linarith

theorem ip_le (x y : E) : R.ip x y ≤ (R.n2 x + R.n2 y) / 2 := by
  simpa using R.ip_le_amgm x y one_pos

theorem n2_add_le (x y : E) : R.n2 (x + y) ≤ 2 * R.n2 x + 2 * R.n2 y := by
  rw [n2_add]; linarith [R.ip_le x y]

theorem n2_sub_le (x y z : E) : R.n2 (x - z) ≤ 2 * R.n2 (x - y) + 2 * R.n2 (y - z) := by
  simpa using R.n2_add_le (x - y) (y - z)

theorem ip_sum_left {ι : Type*} (s : Finset ι) (f : ι → E) (y : E) :
    R.ip (∑ i ∈ s, f i) y = ∑ i ∈ s, R.ip (f i) y := by simp

theorem ip_sum_right {ι : Type*} (s : Finset ι) (f : ι → E) (y : E) :
    R.ip y (∑ i ∈ s, f i) = ∑ i ∈ s, R.ip y (f i) := by simp

theorem n2_sum_le {ι : Type*} (s : Finset ι) (f : ι → E) :
    R.n2 (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, R.n2 (f i) := by
  calc R.n2 (∑ i ∈ s, f i) = ∑ i ∈ s, ∑ j ∈ s, R.ip (f i) (f j) := by
        simp only [n2, ip_sum_left, ip_sum_right]
        exact sum_comm
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (R.n2 (f i) + R.n2 (f j)) / 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ R.ip_le _ _
    _ = _ := by
        simp only [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        ring

/-- Displacement of `x` by `g`. -/
def dsp (g : G) (x : E) : ℝ := R.n2 (R.act g x - x)

theorem dsp_nonneg (g : G) (x : E) : 0 ≤ R.dsp g x := R.nonneg _

theorem dsp_one (x : E) : R.dsp 1 x = 0 := by simp [dsp, n2]

theorem dsp_eq (g : G) (x : E) : R.dsp g x = 2 * R.n2 x - 2 * R.ip (R.act g x) x := by
  rw [dsp, n2_sub, n2_act]; ring

theorem dsp_inv (g : G) (x : E) : R.dsp g⁻¹ x = R.dsp g x := by
  rw [dsp_eq, dsp_eq, ← ip_act_right, R.symm]

theorem dsp_mul_le (g h : G) (x : E) : R.dsp (g * h) x ≤ 2 * R.dsp g x + 2 * R.dsp h x := by
  have := R.n2_sub_le (R.act (g * h) x) (R.act g x) x
  rw [act_mul, ← map_sub, n2_act] at this
  rw [dsp, act_mul]
  unfold dsp; linarith

theorem dsp_le_dsp (g : G) (x y : E) : R.dsp g x ≤ 2 * R.dsp g y + 8 * R.n2 (x - y) := by
  have e : R.act g x - x = (R.act g y - y) + (R.act g (x - y) - (x - y)) := by
    rw [map_sub]; abel
  have h1 := R.n2_add_le (R.act g y - y) (R.act g (x - y) - (x - y))
  have h2 := R.n2_add_le (R.act g (x - y)) (-(x - y))
  rw [n2_act, n2_neg, ← sub_eq_add_neg] at h2
  rw [← e] at h1
  unfold dsp; linarith

end Rep

end

end LatticeDecay.Sh
end
