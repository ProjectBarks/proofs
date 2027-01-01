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
public import DegreeSixKernel.LatticeDecay.Sh.Lat
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Sections of the induced bundle -/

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

/-! ## Fibres -/

section Dot
variable {Q : Type} [Fintype Q]

/-- The standard inner product on `Q → ℝ`. -/
def dot (u v : Q → ℝ) : ℝ := ∑ q, u q * v q

theorem dot_comm (u v : Q → ℝ) : dot u v = dot v u := by simp only [dot, mul_comm]
theorem dot_self_nonneg (u : Q → ℝ) : 0 ≤ dot u u := sum_nonneg fun _ _ ↦ mul_self_nonneg _
theorem dot_add_left (u v w : Q → ℝ) : dot (u + v) w = dot u w + dot v w := by
  simp [dot, add_mul, sum_add_distrib]
theorem dot_add_right (u v w : Q → ℝ) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, mul_add, sum_add_distrib]
theorem dot_sub_left (u v w : Q → ℝ) : dot (u - v) w = dot u w - dot v w := by
  simp [dot, sub_mul, sum_sub_distrib]
theorem dot_sub_right (u v w : Q → ℝ) : dot u (v - w) = dot u v - dot u w := by
  simp [dot, mul_sub, sum_sub_distrib]
theorem dot_smul_left (c : ℝ) (u v : Q → ℝ) : dot (c • u) v = c * dot u v := by
  simp [dot, mul_sum, mul_assoc]
theorem dot_smul_right (c : ℝ) (u v : Q → ℝ) : dot u (c • v) = c * dot u v := by
  simp [dot, mul_sum, mul_left_comm]
theorem dot_sum_left {ι : Type*} (s : Finset ι) (u : ι → Q → ℝ) (v : Q → ℝ) :
    dot (∑ i ∈ s, u i) v = ∑ i ∈ s, dot (u i) v := by
  simp only [dot, Finset.sum_apply, sum_mul]; exact sum_comm
theorem dot_sum_right {ι : Type*} (s : Finset ι) (u : ι → Q → ℝ) (v : Q → ℝ) :
    dot v (∑ i ∈ s, u i) = ∑ i ∈ s, dot v (u i) := by
  simp only [dot, Finset.sum_apply, mul_sum]; exact sum_comm
theorem dot_self_sub (u v : Q → ℝ) : dot (u - v) (u - v) = dot u u + dot v v - 2 * dot u v := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm v u]; ring
theorem dot_le (u v : Q → ℝ) : dot u v ≤ (dot u u + dot v v) / 2 := by
  linarith [dot_self_nonneg (u - v), dot_self_sub u v]

theorem cont_dot {X : Type*} [TopologicalSpace X] {f g : X → Q → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ dot (f x) (g x) :=
  continuous_finsetSum _ fun q _ ↦ ((continuous_apply q).comp hf).mul ((continuous_apply q).comp hg)

end Dot

/-- An orthogonal representation of `Γ` on `Q → ℝ`. -/
structure Fib (Γ Q : Type) [Group Γ] [Fintype Q] where
  act : Γ →* ((Q → ℝ) →ₗ[ℝ] (Q → ℝ))
  inv : ∀ γ u v, dot (act γ u) (act γ v) = dot u v

namespace Fib
variable {Γ Q : Type} [Group Γ] [Fintype Q] (F : Fib Γ Q)

theorem act_mul (γ δ : Γ) (u : Q → ℝ) : F.act (γ * δ) u = F.act γ (F.act δ u) := by
  rw [map_mul]; rfl
theorem act_one (u : Q → ℝ) : F.act 1 u = u := by rw [map_one]; rfl
theorem act_act_inv (γ : Γ) (u : Q → ℝ) : F.act γ (F.act γ⁻¹ u) = u := by
  rw [← act_mul, mul_inv_cancel, act_one]
theorem dot_act_left (γ : Γ) (u v : Q → ℝ) : dot (F.act γ u) v = dot u (F.act γ⁻¹ v) := by
  rw [← F.inv γ u, act_act_inv]
theorem cont_act (γ : Γ) : Continuous (F.act γ) := (F.act γ).continuous_of_finiteDimensional

end Fib

/-! ## Parametric integrals -/

theorem cont_param {b : G → ℝ} (hb : Cc b) {F : G → G → ℝ}
    (hF : Continuous (Function.uncurry F)) : Continuous fun x ↦ ∫ g, b g * F x g ∂haar := by
  obtain ⟨r, hr⟩ := hb.supp
  have := continuous_parametric_integral_of_continuous (μ := haar)
    (f := fun x g ↦ b g * F x g) ((hb.cont.comp continuous_snd).mul hF) (isCompact_ball r)
  refine this.congr fun x ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ ?_
  have : b g = 0 := by by_contra h; exact hg (hr g h)
  simp [this]

theorem swap_cc {u b : G → ℝ} (hu : Cc u) (hb : Cc b) {F : G → G → ℝ}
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

variable {Γ : Type} [Group Γ] (Λ : Lat G Γ)

theorem I_add {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Λ.I (fun x ↦ f x + g x) = Λ.I f + Λ.I g := by
  simp only [I, mul_add]; exact integral_add (Λ.int_I hf) (Λ.int_I hg)

theorem I_sub {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Λ.I (fun x ↦ f x - g x) = Λ.I f - Λ.I g := by
  simp only [I, mul_sub]; exact integral_sub (Λ.int_I hf) (Λ.int_I hg)

theorem I_cmul (c : ℝ) (f : G → ℝ) : Λ.I (fun x ↦ c * f x) = c * Λ.I f := by
  simp only [I, mul_left_comm _ c]; exact integral_const_mul _ _

theorem I_const (c : ℝ) : Λ.I (fun _ ↦ c) = c * Λ.I fun _ ↦ 1 := by
  rw [← I_cmul]; simp

theorem I_sum {ι : Type*} (s : Finset ι) {f : ι → G → ℝ} (hf : ∀ i, Continuous (f i)) :
    Λ.I (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, Λ.I (f i) := by
  simp only [I, mul_sum]; exact integral_finsetSum _ fun i _ ↦ Λ.int_I (hf i)

theorem I_mono {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Λ.chi x ≠ 0 → f x ≤ g x) : Λ.I f ≤ Λ.I g :=
  integral_mono (Λ.int_I hf) (Λ.int_I hg) fun x ↦ by
    by_cases hx : Λ.chi x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (h x hx) (Λ.chi_nonneg x)

theorem I_congr {f g : G → ℝ} (h : ∀ x, Λ.chi x ≠ 0 → f x = g x) : Λ.I f = Λ.I g :=
  integral_congr_ae (ae_of_all _ fun x ↦ by
    by_cases hx : Λ.chi x = 0
    · simp [hx]
    · simp [h x hx])

theorem I_nonneg {f : G → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ Λ.I f :=
  integral_nonneg fun x ↦ mul_nonneg (Λ.chi_nonneg x) (h x)

theorem vol_pos : 0 < Λ.I fun _ ↦ 1 := by
  obtain ⟨γ, hγ⟩ := Λ.cov 1
  have : 0 < Λ.chi (Λ.ι γ * 1) := div_pos (tent_pos (lt_of_le_of_lt hγ (by linarith))) (Λ.per_pos _)
  simp only [I, mul_one]
  exact Λ.cc_chi.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero Λ.cc_chi.hasSupp
    Λ.chi_nonneg this.ne'

theorem I_param {b : G → ℝ} (hb : Cc b) {F : G → G → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Λ.I (fun x ↦ ∫ g, b g * F x g ∂haar) = ∫ g, b g * Λ.I (fun x ↦ F x g) ∂haar := by
  simp only [I, ← integral_const_mul]
  rw [swap_cc Λ.cc_chi hb hF]
  simp only [mul_left_comm]

theorem cont_I {F : G → G → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun g ↦ Λ.I (F g) := cont_param Λ.cc_chi hF

/-! ## Sections -/

variable {Q : Type} [Fintype Q] (F : Fib Γ Q)

/-- Continuous sections of the bundle induced by `F`. -/
def sec : Submodule ℝ (G → Q → ℝ) where
  carrier := {f | Continuous f ∧ ∀ γ x, f (Λ.ι γ * x) = F.act γ (f x)}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun γ x ↦ by simp [hf.2, hg.2]⟩
  zero_mem' := ⟨continuous_const, fun _ _ ↦ by simp⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun γ x ↦ by simp [hf.2]⟩

variable {Λ F}

theorem sec_cont (f : Λ.sec F) : Continuous f.1 := f.2.1

theorem sec_equiv (f : Λ.sec F) (γ : Γ) (x : G) : f.1 (Λ.ι γ * x) = F.act γ (f.1 x) := f.2.2 γ x

theorem sec_equiv' (f : Λ.sec F) (γ : Γ) (x : G) : f.1 ((Λ.ι γ)⁻¹ * x) = F.act γ⁻¹ (f.1 x) := by
  rw [← map_inv, sec_equiv]

/-- Right translation. -/
def shift (g : G) : Λ.sec F →ₗ[ℝ] Λ.sec F where
  toFun f := ⟨fun x ↦ f.1 (x * g), (sec_cont f).comp (continuous_mul_const g),
    fun γ x ↦ by simp only [mul_assoc, sec_equiv]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_apply (g : G) (f : Λ.sec F) (x : G) : (shift g f).1 x = f.1 (x * g) := rfl

/-- The inner product of sections. -/
def sip (f g : Λ.sec F) : ℝ := Λ.I fun x ↦ dot (f.1 x) (g.1 x)

theorem cont_prod (f g : Λ.sec F) : Continuous fun x ↦ dot (f.1 x) (g.1 x) :=
  cont_dot (sec_cont f) (sec_cont g)

/-- The inner product as a bilinear map. -/
def sipL : Λ.sec F →ₗ[ℝ] Λ.sec F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sip
    (fun f f' g ↦ by
      rw [sip, sip, sip, ← Λ.I_add (cont_prod f g) (cont_prod f' g)]
      congr 1; funext x; exact dot_add_left _ _ _)
    (fun c f g ↦ by
      rw [sip, sip, smul_eq_mul, ← I_cmul]
      congr 1; funext x; exact dot_smul_left _ _ _)
    (fun f g g' ↦ by
      rw [sip, sip, sip, ← Λ.I_add (cont_prod f g) (cont_prod f g')]
      congr 1; funext x; exact dot_add_right _ _ _)
    (fun c f g ↦ by
      rw [sip, sip, smul_eq_mul, ← I_cmul]
      congr 1; funext x; exact dot_smul_right _ _ _)

variable (Λ F) in
/-- The induced representation. -/
def rep : Rep G (Λ.sec F) where
  ip := sipL
  symm f g := by
    change sip f g = sip g f
    simp only [sip, dot_comm]
  nonneg f := Λ.I_nonneg fun x ↦ dot_self_nonneg _
  act := ⟨⟨shift, LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ congrArg f.1 (mul_one x))⟩,
    fun g h ↦ LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by
    change f.1 (x * (g * h)) = f.1 (x * g * h); rw [mul_assoc])⟩
  inv g f h := Λ.I_right (cont_prod f h) (fun γ x ↦ by simp only [sec_equiv, F.inv]) g

theorem rep_ip (f g : Λ.sec F) : (rep Λ F).ip f g = sip f g := rfl

theorem sip_comm (f h : Λ.sec F) : sip f h = sip h f := (rep Λ F).symm f h

theorem cont_rep (f h : Λ.sec F) : Continuous fun g ↦ (rep Λ F).ip ((rep Λ F).act g f) h :=
  Λ.cont_I (F := fun g x ↦ dot (f.1 (x * g)) (h.1 x))
    (cont_dot ((sec_cont f).comp (continuous_snd.mul continuous_fst))
      ((sec_cont h).comp continuous_snd))

end Lat

end

end LatticeDecay.Sh
end
