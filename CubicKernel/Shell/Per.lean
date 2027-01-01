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
public import CubicKernel.Shell.Sec

@[expose] public section

/-! # Periodized sections and the kernel -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open MeasureTheory Filter Topology Finset

/-- The kernel `K_m(z) = ∫ a(x) a(z⁻¹ x m) dx`. -/
def ker (a : GR → ℝ) (m z : GR) : ℝ := ∫ x, a x * a (z⁻¹ * x * m) ∂haar

namespace Lat

variable {Γ : Type} [Group Γ] (Λ : Lat Γ)

theorem exists_supp {a : GR → ℝ} (ha : Cc a) (m : GR) :
    ∃ T : Finset Γ, ∀ γ, γ ∉ T → ∀ x, a x * a ((Λ.ι γ)⁻¹ * x * m) = 0 := by
  obtain ⟨r, hr⟩ := ha.supp
  obtain ⟨t, ht⟩ := exists_ball_mul r (nrm m)
  obtain ⟨T, hT⟩ := Λ.exists_fin ha t
  refine ⟨T, fun γ hγ x ↦ ?_⟩
  by_cases hx : a x = 0
  · simp [hx]
  · rw [mul_assoc]
    by_contra h
    exact hγ (hT _ (ht x (hr x hx) m (le_refl (nrm m))) γ (right_ne_zero_of_mul h))

theorem ker_supp {a : GR → ℝ} (ha : Cc a) (m : GR) :
    ∃ T : Finset Γ, ∀ γ, γ ∉ T → ker a m (Λ.ι γ) = 0 :=
  (Λ.exists_supp ha m).imp fun T hT γ hγ ↦ by simp [ker, hT γ hγ]

variable {Q : Type} [Group Q] (pr : Γ →* Q)

/-- The periodization of `a` with weights `c`. -/
def pfun (c : Q → ℝ) (a : GR → ℝ) (x : GR) (q : Q) : ℝ :=
  ∑ᶠ γ, c (q * pr γ) * a ((Λ.ι γ)⁻¹ * x)

variable {Λ pr}

theorem pfun_eq {c : Q → ℝ} {a : GR → ℝ} {x : GR} {T : Finset Γ}
    (h : ∀ γ, a ((Λ.ι γ)⁻¹ * x) ≠ 0 → γ ∈ T) (q : Q) :
    Λ.pfun pr c a x q = ∑ γ ∈ T, c (q * pr γ) * a ((Λ.ι γ)⁻¹ * x) :=
  finsum_eq_sum_of_support_subset _ fun γ hγ ↦ h γ (right_ne_zero_of_mul hγ)

variable (Λ pr) in
/-- The periodized section. -/
def psec (c : Q → ℝ) {a : GR → ℝ} (ha : Cc a) : Λ.sec pr :=
  ⟨Λ.pfun pr c a, fun q ↦ continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨T, hT⟩ := Λ.exists_fin ha (nrm x + 1)
    have : Continuous fun y ↦ ∑ γ ∈ T, c (q * pr γ) * a ((Λ.ι γ)⁻¹ * y) :=
      continuous_finsetSum _ fun γ _ ↦ continuous_const.mul (ha.shiftL _).cont
    refine this.continuousAt.congr ?_
    filter_upwards [(isOpen_lt cont_nrm continuous_const).mem_nhds
      (show nrm x < nrm x + 1 by linarith)] with y hy
    exact (pfun_eq (hT y (le_of_lt (α := ℝ) hy)) q).symm,
  fun δ x q ↦ by
    unfold pfun
    rw [← finsum_comp_equiv (Equiv.mulLeft δ)]
    simp [mul_assoc]⟩

variable [Fintype Q]

/-- Pairing a periodized section with any section. -/
theorem sip_psec (c : Q → ℝ) {a : GR → ℝ} (ha : Cc a) (f : Λ.sec pr) :
    sip (Λ.psec pr c ha) f = ∫ y, a y * ∑ q, c q * f.1 y q ∂haar := by
  have hψ : Cc fun y ↦ a y * ∑ q, c q * f.1 y q := ha.mul_right (continuous_finsetSum _ fun q _ ↦
    continuous_const.mul (sec_cont f q))
  rw [← Λ.I_per hψ, sip]
  congr 1; funext x
  obtain ⟨T, hT⟩ := Λ.exists_fin ha (nrm x)
  have hT := hT x (le_refl (nrm x))
  rw [Λ.per_eq fun γ h ↦ hT γ (left_ne_zero_of_mul h)]
  simp only [fsum, psec, pfun_eq hT, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.mulRight (pr γ)) fun q ↦ a _ * (c q * f.1 _ q)]
  refine sum_congr rfl fun q _ ↦ ?_
  have : f.1 ((Λ.ι γ)⁻¹ * x) (q * pr γ) = f.1 x q := by
    rw [← sec_equiv, mul_inv_cancel_left]
  simp only [Equiv.coe_mulRight, this]; ring

theorem mean_psec (c : Q → ℝ) {a : GR → ℝ} (ha : Cc a) :
    mean (Λ.psec pr c ha) = (∑ q, c q) * ∫ y, a y ∂haar := by
  have := sip_psec (Λ := Λ) (pr := pr) c ha ⟨fun _ _ ↦ 1, fun _ ↦ continuous_const, fun _ _ _ ↦ rfl⟩
  simp only [sip, mul_one] at this
  rw [mean, this, integral_mul_const, mul_comm]

/-- The matrix coefficient of two periodized sections. -/
theorem sip_psec_shift (c c' : Q → ℝ) {a : GR → ℝ} (ha : Cc a) (m : GR) {T : Finset Γ}
    (hT : ∀ γ, γ ∉ T → ∀ x, a x * a ((Λ.ι γ)⁻¹ * x * m) = 0) :
    sip (Λ.psec pr c ha) (shift m (Λ.psec pr c' ha)) =
      ∑ γ ∈ T, (∑ q, c q * c' (q * pr γ)) * ker a m (Λ.ι γ) := by
  rw [sip_psec]
  have e : ∀ y, a y * ∑ q, c q * (shift m (Λ.psec pr c' ha)).1 y q =
      ∑ γ ∈ T, (∑ q, c q * c' (q * pr γ)) * (a y * a ((Λ.ι γ)⁻¹ * y * m)) := fun y ↦ by
    by_cases hy : a y = 0
    · simp [hy]
    have hT' : ∀ γ, a ((Λ.ι γ)⁻¹ * (y * m)) ≠ 0 → γ ∈ T := fun γ h ↦ by
      by_contra h'
      exact mul_ne_zero hy h (by rw [← mul_assoc]; exact hT γ h' y)
    simp only [shift, psec, LinearMap.coe_mk, AddHom.coe_mk, pfun_eq hT', mul_sum, sum_mul,
      mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun γ _ ↦ sum_congr rfl fun q _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun γ _ ↦
    ((ha.mul_right ((ha.shiftR m).shiftL _).cont).int.const_mul _)]
  exact sum_congr rfl fun γ _ ↦ integral_const_mul _ _

end Lat

end

end CubicKernel.Core.Sh
