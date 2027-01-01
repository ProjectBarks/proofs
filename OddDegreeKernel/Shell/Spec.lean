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

public import OddDegreeKernel.Shell.Rep
public import TauCeti.Analysis.Bochner.CharFun.Bochner
import all TauCeti.Analysis.Bochner.BochnerTheorem
import all TauCeti.Analysis.Bochner.CharFun.Basic
import all TauCeti.Analysis.Bochner.CharFun.Bochner
import all TauCeti.Analysis.Bochner.CharFun.PosDef
import all TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import all TauCeti.Analysis.Bochner.Fourier.Convention
import all TauCeti.Analysis.Bochner.Fourier.Nonneg
import all TauCeti.Analysis.Bochner.Gaussian.Basic
import all TauCeti.Analysis.Bochner.Gaussian.Regularization
import all TauCeti.Analysis.Calculus.ContDiff.Bounds
import all TauCeti.Analysis.Fourier.Continuous
import all TauCeti.Analysis.Matrix.PosSemidef.Basic
import all TauCeti.Analysis.PositiveDefinite.AddGroup
import all TauCeti.Analysis.PositiveDefinite.Basic
import all TauCeti.Analysis.PositiveDefinite.Continuity
import all TauCeti.Analysis.PositiveDefinite.FourierAtom
import all TauCeti.Analysis.PositiveDefinite.Function.Closure
import all TauCeti.Analysis.PositiveDefinite.Function.Kernel
import all TauCeti.Analysis.PositiveDefinite.Kernel.Bounds
import all TauCeti.Analysis.PositiveDefinite.Limits
import all TauCeti.Analysis.PositiveDefinite.Normalize
import all TauCeti.Analysis.PositiveDefinite.Pullback
import all TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import all TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import all TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import all TauCeti.Analysis.SpecialFunctions.Pow.Real
import all TauCeti.Analysis.SpecialFunctions.Sqrt
import all TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import all TauCeti.LinearAlgebra.Matrix.Block
import all TauCeti.LinearAlgebra.Matrix.PosSemidef
import all TauCeti.MeasureTheory.Measure.LevyConvergence

/-! # Spectral measures of a representation of the plane -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open Finset MeasureTheory Complex
open scoped ComplexOrder ENNReal

/-- The plane. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, b)`. -/
def pt (a b : ℝ) : Pl := WithLp.toLp 2 ![a, b]

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

theorem pl_ext {x y : Pl} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

theorem inner_pl (x y : Pl) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem cont_c0 : Continuous fun x : Pl ↦ x 0 := by fun_prop
theorem cont_c1 : Continuous fun x : Pl ↦ x 1 := by fun_prop

theorem cont_pt {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x ↦ pt (a x) (b x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> assumption

/-- Real cosine transform. -/
def ct (μ : Measure Pl) (v : Pl) : ℝ := ∫ ξ, Real.cos (inner ℝ ξ v) ∂μ

theorem int_cos (μ : Measure Pl) [IsFiniteMeasure μ] (v : Pl) :
    Integrable (fun ξ ↦ Real.cos (inner ℝ ξ v)) μ :=
  Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)

theorem re_charFun (μ : Measure Pl) [IsFiniteMeasure μ] (v : Pl) :
    (charFun μ v).re = ct μ v := by
  rw [charFun_apply, ← RCLike.re_eq_complex_re, ← integral_re (TauCeti.integrable_exp_inner_mul_I v)]
  simp only [ct, RCLike.re_eq_complex_re, exp_ofReal_mul_I_re]

/-- A representation of the additive group of the plane. -/
abbrev PRep (E : Type) [AddCommGroup E] [Module ℝ E] := Rep (Multiplicative Pl) E

namespace Rep

variable {E : Type} [AddCommGroup E] [Module ℝ E] (R : PRep E)

/-- Translation by `v`. -/
def tr (v : Pl) (x : E) : E := R.act (Multiplicative.ofAdd v) x

/-- The coefficient `⟨π(v) x, y⟩`. -/
def cf (x y : E) (v : Pl) : ℝ := R.ip (R.tr v x) y

theorem tr_add (v w : Pl) (x : E) : R.tr (v + w) x = R.tr v (R.tr w x) := R.act_mul _ _ _

theorem tr_zero (x : E) : R.tr 0 x = x := R.act_one x

theorem tr_comm (v w : Pl) (x : E) : R.tr v (R.tr w x) = R.tr w (R.tr v x) := by
  rw [← tr_add, ← tr_add, add_comm]

theorem ip_tr (v : Pl) (x y : E) : R.ip (R.tr v x) (R.tr v y) = R.ip x y := R.inv _ _ _

theorem cf_zero (x y : E) : R.cf x y 0 = R.ip x y := by rw [cf, tr_zero]

theorem cf_swap (x y : E) (v : Pl) : R.cf y x v = R.cf x y (-v) := by
  rw [cf, cf, R.symm]; exact R.ip_act_right _ _ _

theorem cf_neg (x : E) (v : Pl) : R.cf x x (-v) = R.cf x x v := (R.cf_swap x x v).symm

theorem ip_tr_tr (v w : Pl) (x y : E) : R.ip (R.tr v x) (R.tr w y) = R.cf x y (v - w) := by
  rw [← ip_tr R (-w), ← tr_add, ← tr_add, neg_add_cancel, tr_zero, neg_add_eq_sub]; rfl

theorem cf_add_left (x x' y : E) (v : Pl) : R.cf (x + x') y v = R.cf x y v + R.cf x' y v := by
  simp [cf, tr]
theorem cf_add_right (x y y' : E) (v : Pl) : R.cf x (y + y') v = R.cf x y v + R.cf x y' v := by
  simp [cf, tr]
theorem cf_smul_left (c : ℝ) (x y : E) (v : Pl) : R.cf (c • x) y v = c * R.cf x y v := by
  simp [cf, tr]
theorem cf_smul_right (c : ℝ) (x y : E) (v : Pl) : R.cf x (c • y) v = c * R.cf x y v := by
  simp [cf, tr]

theorem cf_sub_self (x y : E) (v : Pl) :
    R.cf (x - y) (x - y) v = R.cf x x v + R.cf y y v - R.cf x y v - R.cf y x v := by
  simp [cf, tr]; ring

theorem cf_add_self (x y : E) (v : Pl) :
    R.cf (x + y) (x + y) v = R.cf x x v + R.cf y y v + R.cf x y v + R.cf y x v := by
  simp [cf, tr]; ring

theorem n2_comb {ι : Type*} (s : Finset ι) (a : ι → ℝ) (v : ι → Pl) (x : E) :
    R.n2 (∑ i ∈ s, a i • R.tr (v i) x) = ∑ i ∈ s, ∑ j ∈ s, a i * a j * R.cf x x (v i - v j) := by
  simp only [n2, ip_sum_left, ip_sum_right, map_smul, LinearMap.smul_apply, smul_eq_mul, ip_tr_tr,
    mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← neg_sub, cf_neg]; ring

theorem posDef (x : E) : TauCeti.IsPositiveDefiniteSub fun v ↦ (R.cf x x v : ℂ) := by
  intro n c v
  have h1 := R.n2_nonneg (∑ i, (c i).re • R.tr (v i) x)
  have h2 := R.n2_nonneg (∑ i, (c i).im • R.tr (v i) x)
  rw [n2_comb] at h1 h2
  have h3 : ∑ i, ∑ j, ((c i).im * (c j).re - (c i).re * (c j).im) * R.cf x x (v i - v j) = 0 := by
    have : ∑ i, ∑ j, (c i).re * (c j).im * R.cf x x (v i - v j) =
        ∑ i, ∑ j, (c i).im * (c j).re * R.cf x x (v i - v j) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      rw [← neg_sub, cf_neg]; ring
    simp only [sub_mul, sum_sub_distrib, this, sub_self]
  rw [Complex.nonneg_iff]
  simp only [re_sum, im_sum, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, mul_zero,
    sub_zero, add_zero]
  refine ⟨?_, ?_⟩
  · convert add_nonneg h1 h2 using 1
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring
  · refine Eq.trans h3.symm (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
    ring

/-- Continuity of all coefficients. -/
def Cont : Prop := ∀ x y, Continuous (R.cf x y)

variable {R}

/-- The spectral measure of `x`. -/
def spec (R : PRep E) (x : E) : Measure Pl :=
  open Classical in
  if h : ∃ μ : Measure Pl, IsFiniteMeasure μ ∧ charFun μ = fun v ↦ (R.cf x x v : ℂ) then
    h.choose else 0

instance (x : E) : IsFiniteMeasure (R.spec x) := by
  unfold spec; split_ifs with h
  exacts [h.choose_spec.1, inferInstance]

theorem charFun_spec (hc : R.Cont) (x : E) : charFun (R.spec x) = fun v ↦ (R.cf x x v : ℂ) := by
  have h := ((TauCeti.bochner_charFun fun v ↦ (R.cf x x v : ℂ)).1
    ⟨continuous_ofReal.comp (hc x x), R.posDef x⟩).exists
  rw [spec, dif_pos h]; exact h.choose_spec.2

theorem ct_spec (hc : R.Cont) (x : E) (v : Pl) : ct (R.spec x) v = R.cf x x v := by
  rw [← re_charFun, charFun_spec hc]; rfl

theorem spec_eq (hc : R.Cont) {x : E} {μ : Measure Pl} [IsFiniteMeasure μ]
    (h : ∀ v, charFun μ v = R.cf x x v) : R.spec x = μ :=
  Measure.ext_of_charFun (by rw [charFun_spec hc]; exact funext fun v ↦ (h v).symm)

/-- Spectral mass of `x` in `Ω`. -/
def sm (R : PRep E) (x : E) (Ω : Set Pl) : ℝ := (R.spec x).real Ω

theorem sm_nonneg (x : E) (Ω : Set Pl) : 0 ≤ R.sm x Ω := measureReal_nonneg

theorem sm_mono (x : E) {Ω Ω' : Set Pl} (h : Ω ⊆ Ω') : R.sm x Ω ≤ R.sm x Ω' := measureReal_mono h

theorem sm_univ (hc : R.Cont) (x : E) : R.sm x Set.univ = R.n2 x := by
  have := congrFun (charFun_spec hc x) 0
  rw [charFun_zero, cf_zero] at this
  exact_mod_cast this

theorem sm_le (hc : R.Cont) (x : E) (Ω : Set Pl) : R.sm x Ω ≤ R.n2 x :=
  sm_univ hc x ▸ sm_mono x (Set.subset_univ _)

theorem sm_add_compl (hc : R.Cont) (x : E) {Ω : Set Pl} (h : MeasurableSet Ω) :
    R.sm x Ω + R.sm x Ωᶜ = R.n2 x := by
  rw [← sm_univ hc x]; exact measureReal_add_measureReal_compl h

/-- Transfer of linear identities from coefficients to spectral masses. -/
theorem sm_transfer (hc : R.Cont) {n m : ℕ} (a : Fin n → ℝ) (x : Fin n → E) (b : Fin m → ℝ)
    (y : Fin m → E) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ v, ∑ i, a i * R.cf (x i) (x i) v = ∑ j, b j * R.cf (y j) (y j) v) (Ω : Set Pl) :
    ∑ i, a i * R.sm (x i) Ω = ∑ j, b j * R.sm (y j) Ω := by
  have key : ∀ {k : ℕ} (a : Fin k → ℝ) (x : Fin k → E), (∀ i, 0 ≤ a i) →
      ∃ μ : Measure Pl, IsFiniteMeasure μ ∧
        (∀ v, charFun μ v = ((∑ i, a i * R.cf (x i) (x i) v : ℝ) : ℂ)) ∧
        μ.real Ω = ∑ i, a i * R.sm (x i) Ω := by
    intro k a x ha
    have : ∀ i, IsFiniteMeasure (ENNReal.ofReal (a i) • R.spec (x i)) := fun i ↦
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine ⟨∑ i, ENNReal.ofReal (a i) • R.spec (x i), inferInstance, fun v ↦ ?_, ?_⟩
    · rw [charFun_apply, integral_finsetSum_measure fun i _ ↦
        TauCeti.integrable_exp_inner_mul_I v, ofReal_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [integral_smul_measure, ← charFun_apply, charFun_spec hc, ENNReal.toReal_ofReal (ha i)]
      simp
    · rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
        ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha i)]; rfl
  obtain ⟨μ, _, h1, h2⟩ := key a x ha
  obtain ⟨ν, _, h3, h4⟩ := key b y hb
  rw [← h2, ← h4, Measure.ext_of_charFun (μ := μ) (ν := ν) (funext fun v ↦ by rw [h1, h3, h])]

end Rep

end

end LayerPart.Sh
