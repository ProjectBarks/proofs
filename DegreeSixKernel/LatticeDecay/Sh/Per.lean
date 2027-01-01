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
public import DegreeSixKernel.LatticeDecay.Sh.Sec
public import DegreeSixKernel.LatticeDecay.Sh.Flow
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Periodized sections and their matrix coefficients -/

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

open MeasureTheory Filter Topology Finset

variable {G : Type} [Amb G]

namespace Lat

variable {Γ : Type} [Group Γ] (Λ : Lat G Γ)

theorem exists_supp {a : G → ℝ} (ha : Cc a) (m : G) :
    ∃ T : Finset Γ, ∀ γ, γ ∉ T → ∀ x, a x * a ((Λ.ι γ)⁻¹ * x * m) = 0 := by
  obtain ⟨r, hr⟩ := ha.supp
  obtain ⟨t, ht⟩ := exists_ball_mul (G := G) r (nrm m)
  obtain ⟨T, hT⟩ := Λ.exists_fin ha t
  refine ⟨T, fun γ hγ x ↦ ?_⟩
  by_cases hx : a x = 0
  · simp [hx]
  · rw [mul_assoc]
    by_contra h
    exact hγ (hT _ (ht x (hr x hx) m (le_refl (nrm m))) γ (right_ne_zero_of_mul h))

theorem exists_of_ker_ne {a : G → ℝ} {m : G} {γ : Γ} (h : ker a m (Λ.ι γ) ≠ 0) :
    ∃ x y, a x ≠ 0 ∧ a y ≠ 0 ∧ Λ.ι γ = x * m * y⁻¹ := by
  by_contra H
  refine h (integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_))
  change a x * a _ = 0
  by_contra h'
  exact H ⟨x, _, left_ne_zero_of_mul h', right_ne_zero_of_mul h', by group⟩

variable {Q : Type} [Fintype Q] (F : Fib Γ Q)

/-- The periodization of `a` with weight `c`. -/
def pfun (c : Q → ℝ) (a : G → ℝ) (x : G) : Q → ℝ :=
  ∑ᶠ γ, a ((Λ.ι γ)⁻¹ * x) • F.act γ c

variable {Λ F}

theorem pfun_eq {c : Q → ℝ} {a : G → ℝ} {x : G} {T : Finset Γ}
    (h : ∀ γ, a ((Λ.ι γ)⁻¹ * x) ≠ 0 → γ ∈ T) :
    Λ.pfun F c a x = ∑ γ ∈ T, a ((Λ.ι γ)⁻¹ * x) • F.act γ c :=
  finsum_eq_sum_of_support_subset _ fun γ hγ ↦ h γ fun h0 ↦ hγ (by simp [h0])

theorem exists_fin_at {a : G → ℝ} (ha : Cc a) (x : G) :
    ∃ T : Finset Γ, ∀ γ, a ((Λ.ι γ)⁻¹ * x) ≠ 0 → γ ∈ T :=
  (Λ.exists_fin ha (nrm x)).imp fun _ h ↦ h x (le_refl (nrm x))

variable (Λ F) in
/-- The periodized section. -/
def psec (c : Q → ℝ) {a : G → ℝ} (ha : Cc a) : Λ.sec F :=
  ⟨Λ.pfun F c a, continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨T, hT⟩ := Λ.exists_fin ha (nrm x + 1)
    have : Continuous fun y ↦ ∑ γ ∈ T, a ((Λ.ι γ)⁻¹ * y) • F.act γ c :=
      continuous_finsetSum _ fun γ _ ↦ (ha.shiftL _).cont.smul continuous_const
    refine this.continuousAt.congr ?_
    filter_upwards [(isOpen_lt cont_nrm continuous_const).mem_nhds
      (show nrm x < nrm x + 1 by linarith)] with y hy
    exact (pfun_eq (hT y (le_of_lt (α := ℝ) hy))).symm,
  fun δ x ↦ by
    classical
    obtain ⟨T, hT⟩ := exists_fin_at (Λ := Λ) ha x
    rw [pfun_eq hT, pfun_eq (T := T.image (δ * ·)) fun γ h ↦ mem_image.2 ⟨δ⁻¹ * γ, hT _ (by
      simpa [mul_assoc] using h), by simp⟩, sum_image fun _ _ _ _ h ↦ mul_left_cancel h, map_sum]
    simp [mul_assoc]⟩

/-- Pairing a periodized section with any section. -/
theorem sip_psec (c : Q → ℝ) {a : G → ℝ} (ha : Cc a) (f : Λ.sec F) :
    sip (Λ.psec F c ha) f = ∫ y, a y * dot c (f.1 y) ∂haar := by
  have hψ : Cc fun y ↦ a y * dot c (f.1 y) := ha.mul_right (cont_dot continuous_const (sec_cont f))
  rw [← Λ.I_per hψ, sip]
  congr 1; funext x
  obtain ⟨T, hT⟩ := exists_fin_at (Λ := Λ) ha x
  rw [Λ.per_eq fun γ h ↦ hT γ (left_ne_zero_of_mul h)]
  simp only [psec, pfun_eq hT, dot_sum_left, dot_smul_left, sec_equiv', F.dot_act_left]

/-- The matrix coefficient of two periodized sections. -/
theorem sip_psec_shift (c c' : Q → ℝ) {a : G → ℝ} (ha : Cc a) (m : G) {T : Finset Γ}
    (hT : ∀ γ, γ ∉ T → ∀ x, a x * a ((Λ.ι γ)⁻¹ * x * m) = 0) :
    sip (Λ.psec F c ha) (shift m (Λ.psec F c' ha)) =
      ∑ γ ∈ T, dot c (F.act γ c') * ker a m (Λ.ι γ) := by
  rw [sip_psec]
  have e : ∀ y, a y * dot c ((shift m (Λ.psec F c' ha)).1 y) =
      ∑ γ ∈ T, dot c (F.act γ c') * (a y * a ((Λ.ι γ)⁻¹ * y * m)) := fun y ↦ by
    by_cases hy : a y = 0
    · simp [hy]
    have hT' : ∀ γ, a ((Λ.ι γ)⁻¹ * (y * m)) ≠ 0 → γ ∈ T := fun γ h ↦ by
      by_contra h'
      exact mul_ne_zero hy h (by rw [← mul_assoc]; exact hT γ h' y)
    change a y * dot c (Λ.pfun F c' a (y * m)) = _
    simp only [pfun_eq hT', dot_sum_right, dot_smul_right, mul_sum, mul_assoc]
    exact sum_congr rfl fun γ _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun γ _ ↦
    ((ha.mul_right ((ha.shiftR m).shiftL _).cont).int.const_mul _)]
  exact sum_congr rfl fun γ _ ↦ integral_const_mul _ _

/-- Bound for the norm of a periodized section. -/
theorem sip_psec_le (c : Q → ℝ) {a : G → ℝ} (ha : Cc a) (ha0 : ∀ x, 0 ≤ a x) :
    sip (Λ.psec F c ha) (Λ.psec F c ha) ≤ dot c c * ∫ y, a y * Λ.per a y ∂haar := by
  rw [sip_psec, ← integral_const_mul]
  refine integral_mono (ha.mul_right (cont_dot continuous_const (sec_cont _))).int
    ((ha.mul_right (Λ.cont_per ha)).int.const_mul _) fun y ↦ ?_
  change a y * dot c (Λ.pfun F c a y) ≤ _
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (ha0 y)
  obtain ⟨T, hT⟩ := exists_fin_at (Λ := Λ) ha y
  rw [pfun_eq hT, Λ.per_eq hT, dot_sum_right, mul_sum]
  refine sum_le_sum fun γ _ ↦ ?_
  rw [dot_smul_right, mul_comm]
  refine mul_le_mul_of_nonneg_right ((dot_le _ _).trans_eq ?_) (ha0 _)
  rw [F.inv]; ring

end Lat

end

end LatticeDecay.Sh
end
