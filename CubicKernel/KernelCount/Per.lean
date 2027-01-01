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
public import CubicKernel.KernelCount.Sec

@[expose] public section

/-! # Periodized sections -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open MeasureTheory Filter Topology Finset CubicKernel.Core.Sh

/-- The number of lattice points that can move one point of `ball r` to another. -/
theorem exists_mult (r : ℝ) : ∃ N : ℕ, ∀ (x : GR) (T : Finset GZ),
    (∀ γ ∈ T, (inc γ)⁻¹ * x ∈ ball r) → T.card ≤ N := by
  classical
  obtain ⟨r', hr'⟩ := exists_ball_inv r
  obtain ⟨t, ht⟩ := exists_ball_mul r r'
  refine ⟨(lat.pts t).card, fun x T hT ↦ ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨γ₀, h₀⟩
  · simp
  refine card_le_card_of_injOn (fun γ ↦ γ₀⁻¹ * γ) (fun γ hγ ↦ ?_) fun _ _ _ _ h ↦
    mul_left_cancel h
  rw [mem_coe, Lat.mem_pts]
  have := ht _ (hT γ₀ h₀) _ (hr' _ (hT γ hγ))
  simpa [Lat.ι, mul_assoc] using this

namespace Lat

variable (Λ : Lat)

theorem exists_supp {a : GR → ℝ} (ha : Cc a) (m : GR) :
    ∃ T : Finset GZ, ∀ γ, γ ∉ T → ∀ x, a x * a ((Λ.ι γ)⁻¹ * x * m) = 0 := by
  obtain ⟨r, hr⟩ := ha.supp
  obtain ⟨t, ht⟩ := exists_ball_mul r (nrm m)
  obtain ⟨T, hT⟩ := Λ.exists_fin ha t
  refine ⟨T, fun γ hγ x ↦ ?_⟩
  by_cases hx : a x = 0
  · simp [hx]
  · rw [mul_assoc]
    by_contra h
    exact hγ (hT _ (ht x (hr x hx) m (le_refl (nrm m))) γ (right_ne_zero_of_mul h))

theorem fin_at {a : GR → ℝ} (ha : Cc a) (x : GR) :
    ∃ T : Finset GZ, ∀ γ, a ((Λ.ι γ)⁻¹ * x) ≠ 0 → γ ∈ T :=
  (Λ.exists_fin ha (nrm x)).imp fun _ h ↦ h x (le_refl (nrm x))

variable {Q : Type} [Group Q] (pr : GZ →* Q)

/-- The periodization of `a` with weights `c`. -/
def pfun (c : Q → ℝ) (a : GR → ℝ) (x : GR) (q : Q) : ℝ :=
  ∑ᶠ γ, c (q * pr γ) * a ((Λ.ι γ)⁻¹ * x)

variable {Λ pr}

theorem pfun_eq {c : Q → ℝ} {a : GR → ℝ} {x : GR} {T : Finset GZ}
    (h : ∀ γ, a ((Λ.ι γ)⁻¹ * x) ≠ 0 → γ ∈ T) (q : Q) :
    Λ.pfun pr c a x q = ∑ γ ∈ T, c (q * pr γ) * a ((Λ.ι γ)⁻¹ * x) :=
  finsum_eq_sum_of_support_subset _ fun γ hγ ↦ h γ (right_ne_zero_of_mul hγ)

theorem pfun_bdd {c : Q → ℝ} (hc : ∃ C, ∀ q, |c q| ≤ C) {a : GR → ℝ} (ha : Cc a) :
    ∃ M, ∀ x q, |Λ.pfun pr c a x q| ≤ M := by
  classical
  obtain ⟨C, hC⟩ := hc
  obtain ⟨A, hA⟩ := ha.cont.bounded_above_of_compact_support ha.hasSupp
  obtain ⟨r, hr⟩ := ha.supp
  obtain ⟨N, hN⟩ := exists_mult r
  refine ⟨N * (|C| * |A|), fun x q ↦ ?_⟩
  obtain ⟨T, hT⟩ := Λ.fin_at ha x
  rw [pfun_eq (T := T.filter fun γ ↦ a ((Λ.ι γ)⁻¹ * x) ≠ 0) fun γ h ↦ mem_filter.2 ⟨hT γ h, h⟩]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (|C| * |A|) fun γ _ ↦
    abs_mul_le' ((hC _).trans (le_abs_self _)) ((hA _).trans (le_abs_self _))).trans ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast hN x _ fun γ hγ ↦ hr _ (mem_filter.1 hγ).2

variable [Fintype Q]

variable (Λ pr) in
/-- The periodized section. -/
def psec (c : Q → ℝ) {a : GR → ℝ} (ha : Cc a) : Λ.sec pr :=
  ⟨Λ.pfun pr c a, ⟨fun q ↦ continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨T, hT⟩ := Λ.exists_fin ha (nrm x + 1)
    have : Continuous fun y ↦ ∑ γ ∈ T, c (q * pr γ) * a ((Λ.ι γ)⁻¹ * y) :=
      continuous_finsetSum _ fun γ _ ↦ continuous_const.mul (ha.shiftL _).cont
    refine this.continuousAt.congr ?_
    filter_upwards [(isOpen_lt cont_nrm continuous_const).mem_nhds
      (show nrm x < nrm x + 1 by linarith)] with y hy
    exact (pfun_eq (hT y (le_of_lt (α := ℝ) hy)) q).symm,
  pfun_bdd (Finite.exists_le _) ha⟩,
  fun δ x q ↦ by
    unfold pfun
    rw [← finsum_comp_equiv (Equiv.mulLeft δ)]
    simp [mul_assoc]⟩

/-- Pairing a periodized section with any section. -/
theorem sip_psec (c : Q → ℝ) {a : GR → ℝ} (ha : Cc a) (f : Λ.sec pr) :
    sip (Λ.psec pr c ha) f = ∫ y, a y * ∑ q, c q * f.1 y q ∂haar := by
  have hψ : Cc fun y ↦ a y * ∑ q, c q * f.1 y q := ha.mul_right (continuous_finsetSum _ fun q _ ↦
    continuous_const.mul (sec_cont f q))
  rw [← Λ.I_per hψ, sip, mean]
  congr 1; funext x
  obtain ⟨T, hT⟩ := Λ.fin_at ha x
  rw [Λ.per_eq fun γ h ↦ hT γ (left_ne_zero_of_mul h)]
  simp only [fsum, prod, psec, pfun_eq hT, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.mulRight (pr γ)) fun q ↦ a _ * (c q * f.1 _ q)]
  refine sum_congr rfl fun q _ ↦ ?_
  have : f.1 ((Λ.ι γ)⁻¹ * x) (q * pr γ) = f.1 x q := by
    rw [← sec_equiv, mul_inv_cancel_left]
  simp only [Equiv.coe_mulRight, this]; ring

theorem mean_psec (c : Q → ℝ) {a : GR → ℝ} (ha : Cc a) :
    mean (Λ.psec pr c ha) = (∑ q, c q) * ∫ y, a y ∂haar := by
  have := sip_psec (Λ := Λ) (pr := pr) c ha (cst 1)
  simp only [sip, mean, fsum, prod, cst, mul_one] at this
  rw [mean]
  erw [this]
  rw [integral_mul_const, mul_comm]

/-- The matrix coefficient of two periodized sections. -/
theorem sip_psec_shift (c c' : Q → ℝ) {a : GR → ℝ} (ha : Cc a) (m : GR) {T : Finset GZ}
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

end CubicKernel.Core.BB
