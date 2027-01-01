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

/-! # Averaging operators on sections -/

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

/-- Averaging against `b`. -/
def cv (b f : GR → ℝ) (x : GR) : ℝ := ∫ g, b g * f (x * g) ∂haar

theorem int_cv {b f : GR → ℝ} (hb : Cc b) (hf : Continuous f) (x : GR) :
    Integrable (fun g ↦ b g * f (x * g)) haar :=
  (hb.mul_right (hf.comp (continuous_const_mul x))).int

theorem cont_param {b : GR → ℝ} (hb : Cc b) {F : GR → GR → ℝ}
    (hF : Continuous (Function.uncurry F)) : Continuous fun x ↦ ∫ g, b g * F x g ∂haar := by
  obtain ⟨r, hr⟩ := hb.supp
  have := continuous_parametric_integral_of_continuous (μ := haar)
    (f := fun x g ↦ b g * F x g) ((hb.cont.comp continuous_snd).mul hF) (isCompact_ball r)
  refine this.congr fun x ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ ?_
  have : b g = 0 := by by_contra h; exact hg (hr g h)
  simp [this]

theorem cont_cv {b f : GR → ℝ} (hb : Cc b) (hf : Continuous f) : Continuous (cv b f) :=
  cont_param hb (F := fun x g ↦ f (x * g)) (hf.comp (continuous_fst.mul continuous_snd))

theorem swap_cc {u b : GR → ℝ} (hu : Cc u) (hb : Cc b) {F : GR → GR → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    ∫ x, ∫ g, u x * (b g * F x g) ∂haar ∂haar = ∫ g, ∫ x, u x * (b g * F x g) ∂haar ∂haar := by
  obtain ⟨r, hr⟩ := hu.supp
  obtain ⟨s, hs⟩ := hb.supp
  refine integral_integral_swap (Continuous.integrable_of_hasCompactSupport
    ((hu.cont.comp continuous_fst).mul ((hb.cont.comp continuous_snd).mul hF))
    (HasCompactSupport.intro ((isCompact_ball r).prod (isCompact_ball s)) fun p hp ↦ ?_))
  by_cases h : u p.1 = 0
  · simp [Function.uncurry, h]
  · have : b p.2 = 0 := by by_contra h'; exact hp ⟨hr _ h, hs _ h'⟩
    simp [Function.uncurry, this]

namespace Lat

variable {Γ : Type} [Group Γ] {Λ : Lat Γ}

theorem I_param {b : GR → ℝ} (hb : Cc b) {F : GR → GR → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Λ.I (fun x ↦ ∫ g, b g * F x g ∂haar) = ∫ g, b g * Λ.I (fun x ↦ F x g) ∂haar := by
  simp only [I, ← integral_const_mul]
  rw [swap_cc Λ.cc_chi hb hF]
  simp only [mul_left_comm]

theorem I_cv {b f : GR → ℝ} (hb : Cc b) (hb1 : ∫ g, b g ∂haar = 1) (hf : Continuous f)
    (hi : Λ.Inv f) : Λ.I (cv b f) = Λ.I f := by
  unfold cv
  rw [I_param hb (F := fun x g ↦ f (x * g)) (hf.comp (continuous_fst.mul continuous_snd))]
  simp only [Λ.I_right hf hi, integral_mul_const, hb1, one_mul]

variable {Q : Type} [Group Q] {pr : Γ →* Q} [Fintype Q]

/-- The averaging operator on sections. -/
def cvs {b : GR → ℝ} (hb : Cc b) (f : Λ.sec pr) : Λ.sec pr :=
  ⟨fun x q ↦ cv b (fun y ↦ f.1 y q) x, fun q ↦ cont_cv hb (sec_cont f q),
    fun γ x q ↦ by simp only [cv, mul_assoc, sec_equiv]⟩

/-- Pointwise square. -/
def sq (f : Λ.sec pr) : Λ.sec pr :=
  ⟨fun x q ↦ f.1 x q * f.1 x q, fun q ↦ (sec_cont f q).mul (sec_cont f q),
    fun γ x q ↦ by simp only [sec_equiv]⟩

theorem mean_cvs {b : GR → ℝ} (hb : Cc b) (hb1 : ∫ g, b g ∂haar = 1) (f : Λ.sec pr) :
    mean (cvs hb f) = mean f := by
  rw [mean, mean, ← I_cv hb hb1 (cont_fsum (sec_cont f)) (inv_fsum (sec_equiv f))]
  congr 1; funext x
  simp only [fsum, cvs, cv, mul_sum]
  exact (integral_finsetSum _ fun q _ ↦ int_cv hb (sec_cont f q) x).symm

theorem sip_cvs {b : GR → ℝ} (hb : Cc b) (f : Λ.sec pr) :
    sip f (cvs hb f) = ∫ g, b g * sip f (shift g f) ∂haar := by
  have hF : Continuous (Function.uncurry fun x g ↦ ∑ q, f.1 x q * f.1 (x * g) q) :=
    continuous_finsetSum _ fun q _ ↦ ((sec_cont f q).comp continuous_fst).mul
      ((sec_cont f q).comp (continuous_fst.mul continuous_snd))
  have h := I_param (Λ := Λ) hb (F := fun x g ↦ ∑ q, f.1 x q * f.1 (x * g) q) hF
  refine Eq.trans (congrArg Λ.I (funext fun x ↦ ?_)) h
  change ∑ q, f.1 x q * cv b (fun y ↦ f.1 y q) x = _
  simp only [cv, ← integral_const_mul, mul_sum, mul_left_comm (f.1 x _)]
  exact (integral_finsetSum _ fun q _ ↦
    (hb.mul_right (g := fun g ↦ f.1 x q * f.1 (x * g) q)
      (continuous_const.mul ((sec_cont f q).comp (continuous_const_mul x)))).int).symm

theorem cv_eq_I {b f : GR → ℝ} (hb : Cc b) (hf : Continuous f) (x : GR) :
    cv b f x = Λ.I (Λ.per fun y ↦ b (x⁻¹ * y) * f y) := by
  rw [Λ.I_per ((hb.shiftL _).mul_right hf), ← integral_left x fun y ↦ b (x⁻¹ * y) * f y]
  simp [cv]

theorem sum_le_per {f : GR → ℝ} (hf : Cc f) (h0 : ∀ y, 0 ≤ f y) (S : Finset Γ) (y : GR) :
    ∑ γ ∈ S, f ((Λ.ι γ)⁻¹ * y) ≤ Λ.per f y := by
  classical
  obtain ⟨T, hT⟩ := Λ.exists_fin hf (nrm y)
  rw [Λ.per_eq (T := T ∪ S) fun γ h ↦ mem_union_left _ (hT y (le_refl (nrm y)) γ h)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right fun _ _ _ ↦ h0 _

/-- Lower bound for the averaging operator. -/
theorem cv_ge {b : GR → ℝ} (hb : Cc b) (hb0 : ∀ g, 0 ≤ b g) {c : ℝ} (ρ : Q → Γ)
    (hρ : ∀ q, pr (ρ q) = q)
    (hc : ∀ x y q, Λ.chi x ≠ 0 → Λ.chi y ≠ 0 → c ≤ b (x⁻¹ * ((Λ.ι (ρ q))⁻¹ * y)))
    (f : Λ.sec pr) (hf : ∀ x q, 0 ≤ f.1 x q) {x : GR} (hx : Λ.chi x ≠ 0) (q : Q) :
    c * mean f ≤ cv b (fun y ↦ f.1 y q) x := by
  classical
  have hcc : Cc fun y ↦ b (x⁻¹ * y) * f.1 y q := (hb.shiftL _).mul_right (sec_cont f q)
  rw [cv_eq_I (Λ := Λ) hb (sec_cont f q), mean, ← I_cmul]
  refine Λ.I_mono (continuous_const.mul (cont_fsum (sec_cont f))) (Λ.cont_per hcc) fun y hy ↦ ?_
  have hinj : Set.InjOn ρ (univ : Finset Q) := fun q _ q' _ h ↦ by rw [← hρ q, h, hρ]
  refine le_trans ?_ (sum_le_per hcc (fun _ ↦ mul_nonneg (hb0 _) (hf _ _)) (univ.image ρ) y)
  rw [sum_image hinj, fsum, mul_sum,
    ← Equiv.sum_comp ((Equiv.inv Q).trans (Equiv.mulLeft q)) fun q' ↦ c * f.1 y q']
  refine sum_le_sum fun q' _ ↦ ?_
  rw [← map_inv, sec_equiv, map_inv pr, hρ]; simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, map_inv]
  exact mul_le_mul_of_nonneg_right (hc x y q' hx hy) (hf _ _)

end Lat

end

end CubicKernel.Core.Sh
