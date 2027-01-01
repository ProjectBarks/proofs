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
public import CubicKernel.Shell.Lat
public import CubicKernel.Shell.Rep

@[expose] public section

/-! # Sections of the induced bundle -/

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

namespace Lat

variable {Γ : Type} [Group Γ] (Λ : Lat Γ)

theorem I_add {f g : GR → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Λ.I (fun x ↦ f x + g x) = Λ.I f + Λ.I g := by
  simp only [I, mul_add]; exact integral_add (Λ.int_I hf) (Λ.int_I hg)

theorem I_sub {f g : GR → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Λ.I (fun x ↦ f x - g x) = Λ.I f - Λ.I g := by
  simp only [I, mul_sub]; exact integral_sub (Λ.int_I hf) (Λ.int_I hg)

theorem I_cmul (c : ℝ) (f : GR → ℝ) : Λ.I (fun x ↦ c * f x) = c * Λ.I f := by
  simp only [I, mul_left_comm _ c]; exact integral_const_mul _ _

theorem I_const (c : ℝ) : Λ.I (fun _ ↦ c) = c * Λ.I fun _ ↦ 1 := by
  rw [← I_cmul]; simp

theorem I_sum {ι : Type*} (s : Finset ι) {f : ι → GR → ℝ} (hf : ∀ i, Continuous (f i)) :
    Λ.I (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, Λ.I (f i) := by
  simp only [I, mul_sum]; exact integral_finsetSum _ fun i _ ↦ Λ.int_I (hf i)

theorem I_mono {f g : GR → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Λ.chi x ≠ 0 → f x ≤ g x) : Λ.I f ≤ Λ.I g :=
  integral_mono (Λ.int_I hf) (Λ.int_I hg) fun x ↦ by
    by_cases hx : Λ.chi x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (h x hx) (Λ.chi_nonneg x)

theorem I_congr {f g : GR → ℝ} (h : ∀ x, Λ.chi x ≠ 0 → f x = g x) : Λ.I f = Λ.I g :=
  integral_congr_ae (ae_of_all _ fun x ↦ by
    by_cases hx : Λ.chi x = 0
    · simp [hx]
    · simp [h x hx])

theorem I_nonneg {f : GR → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ Λ.I f :=
  integral_nonneg fun x ↦ mul_nonneg (Λ.chi_nonneg x) (h x)

theorem vol_pos : 0 < Λ.I fun _ ↦ 1 := by
  obtain ⟨γ, hγ⟩ := Λ.cov 1
  have : 0 < Λ.chi (Λ.ι γ * 1) := div_pos (tent_pos (lt_of_le_of_lt hγ (by linarith))) (Λ.per_pos _)
  simp only [I, mul_one]
  exact Λ.cc_chi.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero Λ.cc_chi.hasSupp
    Λ.chi_nonneg this.ne'

variable {Q : Type} [Group Q] (pr : Γ →* Q)

/-- Continuous sections of the bundle induced by `pr`. -/
def sec : Submodule ℝ (GR → Q → ℝ) where
  carrier := {f | (∀ q, Continuous fun x ↦ f x q) ∧ ∀ γ x q, f (Λ.ι γ * x) q = f x (q * pr γ)}
  add_mem' {f g} hf hg := ⟨fun q ↦ (hf.1 q).add (hg.1 q), fun γ x q ↦ by simp [hf.2, hg.2]⟩
  zero_mem' := ⟨fun _ ↦ continuous_const, fun _ _ _ ↦ rfl⟩
  smul_mem' c f hf := ⟨fun q ↦ continuous_const.mul (hf.1 q), fun γ x q ↦ by simp [hf.2]⟩

variable {Λ pr}

theorem sec_cont (f : Λ.sec pr) (q : Q) : Continuous fun x ↦ f.1 x q := f.2.1 q

theorem sec_equiv (f : Λ.sec pr) (γ : Γ) (x : GR) (q : Q) :
    f.1 (Λ.ι γ * x) q = f.1 x (q * pr γ) := f.2.2 γ x q

/-- Right translation. -/
def shift (g : GR) : Λ.sec pr →ₗ[ℝ] Λ.sec pr where
  toFun f := ⟨fun x ↦ f.1 (x * g), fun q ↦ (sec_cont f q).comp (continuous_mul_const g),
    fun γ x q ↦ by simp only [mul_assoc, sec_equiv]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype Q]

/-- Fibrewise sum. -/
def fsum (f : GR → Q → ℝ) (x : GR) : ℝ := ∑ q, f x q

theorem cont_fsum {f : GR → Q → ℝ} (hf : ∀ q, Continuous fun x ↦ f x q) : Continuous (fsum f) :=
  continuous_finsetSum _ fun q _ ↦ hf q

theorem inv_fsum {f : GR → Q → ℝ} (hf : ∀ γ x q, f (Λ.ι γ * x) q = f x (q * pr γ)) :
    Λ.Inv (fsum f) := fun γ x ↦ by
  simp only [fsum, hf]
  exact Fintype.sum_equiv (Equiv.mulRight (pr γ)) _ _ fun _ ↦ rfl

/-- The mean (total integral) of a section. -/
def mean (f : Λ.sec pr) : ℝ := Λ.I (fsum f.1)

theorem mean_add (f g : Λ.sec pr) : mean (f + g) = mean f + mean g := by
  rw [mean, mean, mean, ← Λ.I_add (cont_fsum (sec_cont f)) (cont_fsum (sec_cont g))]
  congr 1; funext x; simp [fsum, sum_add_distrib]

theorem mean_smul (c : ℝ) (f : Λ.sec pr) : mean (c • f) = c * mean f := by
  rw [mean, mean, ← I_cmul]
  congr 1; funext x; simp [fsum, mul_sum]

theorem mean_shift (g : GR) (f : Λ.sec pr) : mean (shift g f) = mean f :=
  Λ.I_right (cont_fsum (sec_cont f)) (inv_fsum (sec_equiv f)) g

/-- The inner product of sections. -/
def sip (f g : Λ.sec pr) : ℝ := Λ.I (fsum fun x q ↦ f.1 x q * g.1 x q)

theorem cont_prod (f g : Λ.sec pr) : Continuous (fsum fun x q ↦ f.1 x q * g.1 x q) :=
  cont_fsum fun q ↦ (sec_cont f q).mul (sec_cont g q)

/-- The inner product as a bilinear map. -/
def sipL : Λ.sec pr →ₗ[ℝ] Λ.sec pr →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sip
    (fun f f' g ↦ by
      rw [sip, sip, sip, ← Λ.I_add (cont_prod f g) (cont_prod f' g)]
      congr 1; funext x; simp [fsum, add_mul, sum_add_distrib])
    (fun c f g ↦ by
      rw [sip, sip, smul_eq_mul, ← I_cmul]
      congr 1; funext x; simp [fsum, mul_sum, mul_assoc])
    (fun f g g' ↦ by
      rw [sip, sip, sip, ← Λ.I_add (cont_prod f g) (cont_prod f g')]
      congr 1; funext x; simp [fsum, mul_add, sum_add_distrib])
    (fun c f g ↦ by
      rw [sip, sip, smul_eq_mul, ← I_cmul]
      congr 1; funext x; simp [fsum, mul_sum, mul_left_comm])

variable (Λ pr) in
/-- The induced representation. -/
def rep : Rep GR (Λ.sec pr) where
  ip := sipL
  symm f g := by
    change sip f g = sip g f
    simp only [sip, mul_comm]
  nonneg f := Λ.I_nonneg fun x ↦ sum_nonneg fun q _ ↦ mul_self_nonneg _
  act := ⟨⟨shift, LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ congrArg f.1 (mul_one x))⟩, fun g h ↦ LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by
    change f.1 (x * (g * h)) = f.1 (x * g * h); rw [mul_assoc])⟩
  inv g f h := Λ.I_right (cont_prod f h)
    (inv_fsum (Λ := Λ) (pr := pr) fun γ x q ↦ by simp only [sec_equiv]) g

theorem rep_ip (f g : Λ.sec pr) : (rep Λ pr).ip f g = sip f g := rfl

/-- Continuity of parameter integrals against the cutoff. -/
theorem cont_I_param {F : GR → GR → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun g ↦ Λ.I (F g) := by
  have := continuous_parametric_integral_of_continuous (μ := haar)
    (f := fun g x ↦ Λ.chi x * F g x) ((Λ.cc_chi.cont.comp continuous_snd).mul hF)
    (isCompact_ball (Λ.R + 1))
  refine this.congr fun g ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have : Λ.chi x = 0 := by by_contra h; exact hx (Λ.chi_supp h)
  simp [this]

theorem cont_rep (f h : Λ.sec pr) : Continuous fun g ↦ (rep Λ pr).ip ((rep Λ pr).act g f) h :=
  cont_I_param (Λ := Λ) (F := fun g ↦ fsum fun x q ↦ f.1 (x * g) q * h.1 x q)
    (continuous_finsetSum _ fun q _ ↦ ((sec_cont f q).comp (continuous_snd.mul continuous_fst)).mul
      ((sec_cont h q).comp continuous_snd))

end Lat

end

end CubicKernel.Core.Sh
