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

public import WaveKinetic.Kernel

/-!
# Bounds on the drift

Upper and lower bounds on the drift `D`, its finiteness and its continuity in the radius.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false

@[expose] public section

section
/-! ## Link with the shared definitions and basic measure facts. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame
open scoped ENNReal

noncomputable section

/-! ### Bridge between kernels -/

theorem sort3_eq (x y z : ℝ) : sort3 x y z =
    (min (min x y) z, max (min x y) (min (max x y) z), max (max x y) z) := by
  have h1 : lo3 x y z = min (min x y) z := by rw [lo3_eq, min_assoc]
  have h3 : hi3 x y z = max (max x y) z := by rw [hi3_eq, max_assoc]
  have h2 : mid3 x y z = max (min x y) (min (max x y) z) := by
    rw [mid3_eq, h1, h3]; simp only [min_def, max_def]; split_ifs <;> linarith
  rw [← h1, ← h2, ← h3]; rfl

theorem sortedKernel_eq (φ : ℝ → ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    sortedKernel φ a b c = Ks φ a b c := by
  unfold sortedKernel Ks
  split_ifs with hb he
  · rw [w1_eq_zero (by linarith), w2_eq_zero ha hab hbc (by linarith)]; simp
  · rw [w2_eq_zero ha hab hbc he, w1, diff1]; ring
  · rw [w1, w2, diff1, diff2]; ring

theorem kernel_eq (φ : ℝ → ℝ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    kernel φ x y z = K φ x y z := by
  have : kernel φ x y z = sym (sortedKernel φ) x y z := by
    simp only [sym, lo3, mid3, hi3, sort3_eq]; rfl
  rw [this]
  exact sym_ind (P := fun a b c => sortedKernel φ a b c = Ks φ a b c) hx hy hz
    fun _ _ _ => sortedKernel_eq φ

theorem kr3_eq (r : ℝ) {p : ℝ × ℝ × ℝ} (hx : 0 ≤ p.1) (hy : 0 ≤ p.2.1) (hz : 0 ≤ p.2.2) :
    kr3 r p = k r p.1 p.2.1 p.2.2 := by
  rw [kr3, kr, kernel_eq _ hx hy hz]; exact K_ramp _ _ _ _

theorem measurable_sortedKernel {X : Type*} [MeasurableSpace X] {φ : X → ℝ → ℝ}
    {a b c : X → ℝ} (hφ : Measurable fun q : X × ℝ => φ q.1 q.2)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun p => sortedKernel (φ p) (a p) (b p) (c p) := by
  have m : ∀ {f : X → ℝ}, Measurable f → Measurable fun p => φ p (f p) :=
    fun hf => hφ.comp (measurable_id.prodMk hf)
  unfold sortedKernel
  refine Measurable.ite (measurableSet_le hb measurable_const) measurable_const ?_
  refine Measurable.mul measurable_const (Measurable.add (Measurable.div ?_ (by fun_prop)) ?_)
  · exact ((m (by fun_prop)).add (m (by fun_prop))).sub (measurable_const.mul (m hc))
  · refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const ?_
    exact Measurable.mul (by fun_prop) ((((m hc).add (m (by fun_prop))).sub (m ha)).sub (m hb))

theorem measurable_kr3₂ : Measurable fun q : ℝ × (ℝ × ℝ × ℝ) => kr3 q.1 q.2 := by
  unfold kr3 kr kernel
  exact measurable_sortedKernel (φ := fun q : ℝ × (ℝ × ℝ × ℝ) => fun u => max (q.1 - u) 0)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem measurable_kr3 (r : ℝ) : Measurable (kr3 r) :=
  measurable_kr3₂.comp (measurable_const.prodMk measurable_id)

/-! ### Radon measures -/

theorem ae_nonneg {g : Measure ℝ} (hg : IsRadon g) : ∀ᵐ x ∂g, 0 ≤ x := by
  rw [ae_iff]; simpa [not_le, Iio] using hg.1

theorem sfinite {g : Measure ℝ} (hg : IsRadon g) : SFinite g := by
  have : SigmaFinite g := ⟨⟨⟨fun n => Iic (n : ℝ), fun _ => trivial, fun n => (hg.2 n).lt_top,
    iUnion_eq_univ_iff.2 fun x => exists_nat_ge x⟩⟩⟩
  infer_instance

theorem ae_cube {g : Measure ℝ} (hg : IsRadon g) :
    ∀ᵐ p ∂(cube g), 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
  have := sfinite hg
  have h := ae_nonneg hg
  have h2 : ∀ᵐ p ∂(g.prod g), 0 ≤ p.1 ∧ 0 ≤ p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h2)

theorem integrable_ramp {g : Measure ℝ} (hg : IsRadon g) (r : ℝ) :
    Integrable (fun x => max (r - x) 0) g := by
  have : IsFiniteMeasure (g.restrict (Iic r)) := isFiniteMeasure_restrict.2 (hg.2 r)
  have h1 : IntegrableOn (fun x => max (r - x) 0) (Iic r) g := by
    refine Integrable.of_bound (C := max r 0) (by fun_prop) ?_
    filter_upwards [ae_restrict_of_ae (ae_nonneg hg)] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max (by linarith) le_rfl
  have h2 : IntegrableOn (fun x => max (r - x) 0) (Iic r)ᶜ g := by
    refine (integrableOn_zero (μ := g)).congr_fun (fun x hx => ?_) measurableSet_Iic.compl
    simp only [mem_compl_iff, mem_Iic, not_le] at hx
    exact (max_eq_right (by linarith)).symm
  simpa using h1.union h2

theorem W_nonneg (g : Measure ℝ) (r : ℝ) : 0 ≤ W g r :=
  integral_nonneg fun _ => le_max_right _ _

theorem W_mono {g : Measure ℝ} (hg : IsRadon g) {r s : ℝ} (h : r ≤ s) : W g r ≤ W g s :=
  integral_mono (integrable_ramp hg r) (integrable_ramp hg s) fun x =>
    max_le_max (by linarith) le_rfl

theorem measurable_W (g : Measure ℝ) [SFinite g] : Measurable (W g) :=
  (StronglyMeasurable.integral_prod_right (f := fun r x => max (r - x) 0)
    (by fun_prop : Measurable fun q : ℝ × ℝ => max (q.1 - q.2) 0).stronglyMeasurable).measurable

theorem ae_kr3_nonneg {g : Measure ℝ} (hg : IsRadon g) (r : ℝ) : 0 ≤ᵐ[cube g] kr3 r := by
  filter_upwards [ae_cube hg] with p ⟨h1, h2, h3⟩
  rw [kr3_eq r h1 h2 h3]; exact k_nonneg _ _ _ _

theorem D_nonneg {g : Measure ℝ} (hg : IsRadon g) (r : ℝ) : 0 ≤ D g r :=
  integral_nonneg_of_ae (ae_kr3_nonneg hg r)

/-- From an `ℝ≥0∞` bound to integrability and a real bound. -/
theorem bound_of_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Measurable f) (h0 : 0 ≤ᵐ[μ] f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ B := by
  have hi : Integrable f μ :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h

theorem lintegral_cube (g : Measure ℝ) [SFinite g] {f₁ f₂ f₃ : ℝ → ℝ≥0∞}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    ∫⁻ p, f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2) ∂(cube g) =
      (∫⁻ x, f₁ x ∂g) * ((∫⁻ x, f₂ x ∂g) * ∫⁻ x, f₃ x ∂g) := by
  rw [cube, lintegral_prod_mul (g := fun q : ℝ × ℝ => f₂ q.1 * f₃ q.2) h₁.aemeasurable
    (by fun_prop), lintegral_prod_mul h₂.aemeasurable h₃.aemeasurable]

end
end WaveKinetic.Ramp
end

section
/-! ## Upper bound on `D` through a separable majorant. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame
open scoped ENNReal

noncomputable section

theorem lintegral_rpow {a c C : ℝ} (ha : a < -1) (hc : 0 < c) (hC : 0 ≤ C) :
    ∫⁻ q in Ioi c, ENNReal.ofReal (C * q ^ a) = ENNReal.ofReal (C * (c ^ (a + 1) / (-1 - a))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt ha hc).const_mul C),
    integral_const_mul, integral_Ioi_rpow_of_lt ha hc]
  · congr 2
    rw [show -1 - a = -(a + 1) by ring, div_neg, neg_div]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact mul_nonneg hC (rpow_nonneg (hc.trans hq).le _)

/-- Density in the radius of a weight dominating `θ_S`. -/
def dens (S q : ℝ) : ℝ := 2 * √S * q ^ (-(5 / 2) : ℝ)

theorem dens_nonneg (S : ℝ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ dens S q := by
  unfold dens; have := rpow_nonneg hq (-(5 / 2)); positivity

/-- A weight dominating `θ_S`, written as a superposition of ramps. -/
def wt (S x : ℝ) : ℝ≥0∞ := ∫⁻ q in Ioi S, ENNReal.ofReal (dens S q * max (q - x) 0)

theorem measurable_wt₂ (S : ℝ) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal (dens S p.2 * max (p.2 - p.1) 0) := by
  unfold dens; fun_prop

theorem measurable_wt (S : ℝ) : Measurable (wt S) :=
  (measurable_wt₂ S).lintegral_prod_right (f := fun x q => ENNReal.ofReal (dens S q * max (q - x) 0))

theorem theta_le_wt {S : ℝ} (hS : 0 < S) (x : ℝ) : ENNReal.ofReal (theta S x) ≤ wt S x := by
  set m := max x S with hm
  have hm0 : 0 < m := hS.trans_le (le_max_right _ _)
  have hxm : x ≤ m := le_max_left _ _
  have hval : theta S x ≤ √S * ((2 * m) ^ ((-(3 / 2) : ℝ) + 1) / (-1 - -(3 / 2))) := by
    rw [theta, ← hm, show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num, rpow_neg (by positivity),
      ← sqrt_eq_rpow, sqrt_div hS.le, sqrt_mul (by norm_num)]
    have h2 : √2 ≤ 2 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have : 0 < √m := sqrt_pos.2 hm0
    have : 0 < √2 := by positivity
    rw [show (-1 - -(3 / 2) : ℝ) = 1 / 2 by norm_num]
    field_simp
    nlinarith [sqrt_nonneg S]
  refine (ENNReal.ofReal_le_ofReal hval).trans ?_
  rw [← lintegral_rpow (by norm_num) (by positivity) (sqrt_nonneg _)]
  refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi (show S ≤ 2 * m by
    linarith [le_max_right x S])))
  refine setLIntegral_mono' measurableSet_Ioi fun q hq => ENNReal.ofReal_le_ofReal ?_
  have hq : 2 * m < q := hq
  have hq0 : 0 < q := by linarith
  rw [max_eq_left (by linarith), dens,
    show (-(3 / 2) : ℝ) = -(5 / 2) + 1 by norm_num, rpow_add_one hq0.ne']
  have := rpow_nonneg hq0.le (-(5 / 2))
  have : 0 ≤ √S * q ^ (-(5 / 2) : ℝ) := by positivity
  nlinarith

/-- The constant in the bound on `∫ θ_S dg`. -/
def cθ (ρ : ℝ) : ℝ := 2 / (ρ - 1 / 2)

theorem cθ_pos {ρ : ℝ} (hρ : Adm ρ) : 0 < cθ ρ := div_pos two_pos (by linarith [hρ.1])

theorem lintegral_wt_le {ρ A S : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g) (hA : 0 ≤ A)
    (hS : 0 < S) (hW : ∀ q, S ≤ q → W g q ≤ A * q ^ (2 - ρ)) :
    ∫⁻ x, wt S x ∂g ≤ ENNReal.ofReal (cθ ρ * A * S ^ (1 - ρ)) := by
  have := sfinite hg
  unfold wt
  rw [lintegral_lintegral_swap (measurable_wt₂ S).aemeasurable]
  have e : cθ ρ * A * S ^ (1 - ρ) =
      2 * √S * A * (S ^ ((-(1 / 2) - ρ) + 1) / (-1 - (-(1 / 2) - ρ))) := by
    rw [cθ, show (-(1 / 2) - ρ) + 1 = (1 - ρ) - 1 / 2 by ring, rpow_sub hS (1 - ρ), ← sqrt_eq_rpow,
      show -1 - (-(1 / 2) - ρ) = ρ - 1 / 2 by ring]
    have : 0 < √S := sqrt_pos.2 hS
    field_simp
  rw [e, ← lintegral_rpow (by linarith [hρ.1]) hS (by positivity)]
  refine setLIntegral_mono' measurableSet_Ioi fun q hq => ?_
  have hq : S < q := hq
  have hq0 : 0 < q := hS.trans hq
  simp_rw [ENNReal.ofReal_mul (dens_nonneg S hq0.le)]
  rw [lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_ramp hg q)
      (Eventually.of_forall fun _ => le_max_right _ _), ← ENNReal.ofReal_mul (dens_nonneg S hq0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc dens S q * W g q ≤ dens S q * (A * q ^ (2 - ρ)) :=
        mul_le_mul_of_nonneg_left (hW q hq.le) (dens_nonneg S hq0.le)
    _ = _ := by
      rw [dens, show (-(1 / 2) - ρ) = -(5 / 2) + (2 - ρ) by ring, rpow_add hq0]; ring

theorem lintegral_theta_le {ρ A S : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g)
    (hA : 0 ≤ A) (hS : 0 < S) (hW : ∀ q, S ≤ q → W g q ≤ A * q ^ (2 - ρ)) :
    ∫⁻ x, ENNReal.ofReal (theta S x) ∂g ≤ ENNReal.ofReal (cθ ρ * A * S ^ (1 - ρ)) :=
  (lintegral_mono (theta_le_wt hS)).trans (lintegral_wt_le hρ hg hA hS hW)

theorem measurable_theta (S : ℝ) : Measurable (theta S) := by unfold theta; fun_prop

/-- `D g r ≤ B³` whenever `∫ θ_{2r} dg ≤ B`. -/
theorem D_le_of_theta {g : Measure ℝ} (hg : IsRadon g) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (h : ∫⁻ x, ENNReal.ofReal (theta (2 * r) x) ∂g ≤ ENNReal.ofReal B) :
    Integrable (kr3 r) (cube g) ∧ D g r ≤ B ^ 3 := by
  have := sfinite hg
  refine bound_of_lintegral (measurable_kr3 r) (ae_kr3_nonneg hg r) (by positivity) ?_
  have hm := (measurable_theta (2 * r)).ennreal_ofReal
  calc ∫⁻ p, ENNReal.ofReal (kr3 r p) ∂(cube g)
      ≤ ∫⁻ p, ENNReal.ofReal (theta (2 * r) p.1) * (ENNReal.ofReal (theta (2 * r) p.2.1) *
          ENNReal.ofReal (theta (2 * r) p.2.2)) ∂(cube g) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_cube hg] with p ⟨h1, h2, h3⟩
        rw [kr3_eq r h1 h2 h3, ← ENNReal.ofReal_mul (theta_nonneg _ _),
          ← ENNReal.ofReal_mul (theta_nonneg _ _), ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (k_le_theta hr h1 h2 h3)
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal B * ENNReal.ofReal B) := by
        rw [lintegral_cube g hm hm hm]; gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hB]; congr 1; ring

theorem upperC : UpperC := by
  intro ρ hρ
  have hc := cθ_pos hρ
  refine ⟨(cθ ρ * 2 ^ (1 - ρ)) ^ 3, by positivity, fun g A Q hg hA hQ hW r hr => ?_⟩
  have hr0 : 0 < r := hQ.trans_le hr
  obtain ⟨hi, hD⟩ := D_le_of_theta hg hr0 (by positivity)
    (lintegral_theta_le hρ hg hA (by positivity : 0 < 2 * r) fun q hq => hW q (by linarith))
  refine ⟨hi, hD.trans_eq ?_⟩
  rw [mul_rpow (by norm_num) hr0.le, show (3 : ℝ) - 3 * ρ = (1 - ρ) * (3 : ℕ) by push_cast; ring,
    rpow_mul_natCast hr0.le]
  ring

end
end WaveKinetic.Ramp
end

section
/-! ## Finiteness, continuity in the radius and the lower bound for `D`. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame
open scoped ENNReal

noncomputable section

theorem normLE_nonneg {ρ A : ℝ} {g : Measure ℝ} (h : NormLE ρ g A) : 0 ≤ A := by
  have := (W_nonneg g 1).trans (h 1 le_rfl); simpa using this

/-- The amplitude controlling `W` from the radius `S` on. -/
def amp (ρ A S : ℝ) : ℝ := A * (min S 1) ^ (ρ - 2)

theorem amp_nonneg {ρ A S : ℝ} (hA : 0 ≤ A) (hS : 0 < S) : 0 ≤ amp ρ A S := by
  unfold amp; have : 0 < min S 1 := lt_min hS one_pos; positivity

theorem W_le_amp {ρ A S : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g) (h : NormLE ρ g A)
    (hS : 0 < S) : ∀ q, S ≤ q → W g q ≤ amp ρ A S * q ^ (2 - ρ) := by
  intro q hq
  have hA := normLE_nonneg h
  have hm : 0 < min S 1 := lt_min hS one_pos
  have hq0 : 0 < q := hS.trans_le hq
  unfold amp
  rcases le_total 1 q with h1 | h1
  · refine (h q h1).trans ?_
    have : 1 ≤ (min S 1) ^ (ρ - 2) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos hm (min_le_right _ _) (by linarith [hρ.2])
    gcongr
    exact le_mul_of_one_le_right hA this
  · refine (W_mono hg h1).trans ((h 1 le_rfl).trans ?_)
    rw [one_rpow, mul_assoc, show ρ - 2 = -(2 - ρ) by ring, rpow_neg hm.le, ← div_eq_inv_mul,
      ← div_rpow hq0.le hm.le]
    gcongr
    exact one_le_rpow ((one_le_div hm).2 ((min_le_left _ _).trans hq)) (by linarith [hρ.2])

/-- Bound on `∫ θ_S dg` in terms of the norm. -/
def bθ (ρ A S : ℝ) : ℝ := cθ ρ * amp ρ A S * S ^ (1 - ρ)

theorem bθ_nonneg {ρ A S : ℝ} (hρ : Adm ρ) (hA : 0 ≤ A) (hS : 0 < S) : 0 ≤ bθ ρ A S := by
  have := cθ_pos hρ; have := amp_nonneg (ρ := ρ) hA hS; unfold bθ; positivity

theorem lintegral_theta_le' {ρ A S : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g)
    (h : NormLE ρ g A) (hS : 0 < S) :
    ∫⁻ x, ENNReal.ofReal (theta S x) ∂g ≤ ENNReal.ofReal (bθ ρ A S) :=
  lintegral_theta_le hρ hg (amp_nonneg (normLE_nonneg h) hS) hS (W_le_amp hρ hg h hS)

theorem D_le {ρ A r : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g) (h : NormLE ρ g A)
    (hr : 0 < r) : Integrable (kr3 r) (cube g) ∧ D g r ≤ bθ ρ A (2 * r) ^ 3 :=
  D_le_of_theta hg hr (bθ_nonneg hρ (normLE_nonneg h) (by positivity))
    (lintegral_theta_le' hρ hg h (by positivity))

theorem integrable_kr3 {ρ r : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : InX ρ g) (hr : 0 < r) :
    Integrable (kr3 r) (cube g) :=
  let ⟨h1, _, h2⟩ := hg; (D_le hρ h1 h2 hr).1

theorem integrable_theta {ρ A S : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g)
    (h : NormLE ρ g A) (hS : 0 < S) : Integrable (theta S) g :=
  (bound_of_lintegral (measurable_theta S) (Eventually.of_forall (theta_nonneg S))
    (bθ_nonneg hρ (normLE_nonneg h) hS) (lintegral_theta_le' hρ hg h hS)).1

theorem integrable_cube {g : Measure ℝ} [SFinite g] {f₁ f₂ f₃ : ℝ → ℝ} (h₁ : Integrable f₁ g)
    (h₂ : Integrable f₂ g) (h₃ : Integrable f₃ g) :
    Integrable (fun p : ℝ × ℝ × ℝ => f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2)) (cube g) :=
  h₁.mul_prod (h₂.mul_prod h₃)

theorem integral_cube {g : Measure ℝ} [SFinite g] (f₁ f₂ f₃ : ℝ → ℝ) :
    ∫ p, f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2) ∂(cube g) =
      (∫ x, f₁ x ∂g) * ((∫ x, f₂ x ∂g) * ∫ x, f₃ x ∂g) := by
  rw [cube, integral_prod_mul f₁ (fun q : ℝ × ℝ => f₂ q.1 * f₃ q.2), integral_prod_mul f₂ f₃]

theorem continuous_kr3 (p : ℝ × ℝ × ℝ) : Continuous fun r => kr3 r p := by
  unfold kr3 kr kernel sortedKernel
  dsimp only
  split_ifs <;> fun_prop

theorem continuousOn_D {ρ : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : InX ρ g) :
    ContinuousOn (D g) (Ioi 0) := by
  obtain ⟨hg, A, hA⟩ := hg
  have := sfinite hg
  intro r hr
  have hr : 0 < r := hr
  have hθ := integrable_theta hρ hg hA (S := 2 * (2 * r)) (by positivity)
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (Eventually.of_forall fun u => (measurable_kr3 u).aestronglyMeasurable)
    (bound := fun p => theta (2 * (2 * r)) p.1 *
      (theta (2 * (2 * r)) p.2.1 * theta (2 * (2 * r)) p.2.2)) ?_ (integrable_cube hθ hθ hθ)
    (Eventually.of_forall fun p => (continuous_kr3 p).continuousAt)
  filter_upwards [Ioo_mem_nhds hr (show r < 2 * r by linarith)] with u hu
  filter_upwards [ae_cube hg] with p ⟨h1, h2, h3⟩
  rw [kr3_eq u h1 h2 h3, Real.norm_of_nonneg (k_nonneg _ _ _ _), ← mul_assoc]
  refine (k_le_theta hu.1 h1 h2 h3).trans ?_
  have hu0 : 0 < 2 * u := by linarith [hu.1]
  have m := fun x => theta_mono hu0 (show 2 * u ≤ 2 * (2 * r) by linarith [hu.2]) x
  have n1 := theta_nonneg (2 * u)
  have n2 := theta_nonneg (2 * (2 * r))
  gcongr <;> first | exact m _ | exact mul_nonneg (n2 _) (n2 _) | exact n2 _ | exact n1 _

theorem finC : FinC := fun ρ hρ g hg =>
  ⟨fun r hr => ⟨integrable_kr3 hρ hg hr, D_nonneg hg.1 r⟩, continuousOn_D hρ hg⟩

/-! ### Lower bound -/

theorem k_swap12 (r x y z : ℝ) : k r y x z = k r x y z := by
  have h1 : lo3 y x z = lo3 x y z := by rw [lo3_eq, lo3_eq, min_left_comm]
  have h3 : hi3 y x z = hi3 x y z := by rw [hi3_eq, hi3_eq, max_left_comm]
  have h2 : mid3 y x z = mid3 x y z := by rw [mid3_eq, mid3_eq, h1, h3]; ring_nf
  simp only [k, sym, h1, h2, h3]

theorem k_swap23 (r x y z : ℝ) : k r x z y = k r x y z := by
  have h1 : lo3 x z y = lo3 x y z := by rw [lo3_eq, lo3_eq, min_comm z]
  have h3 : hi3 x z y = hi3 x y z := by rw [hi3_eq, hi3_eq, max_comm z]
  have h2 : mid3 x z y = mid3 x y z := by rw [mid3_eq, mid3_eq, h1, h3]; ring_nf
  simp only [k, sym, h1, h2, h3]

/-- Indicator of a bounded interval. -/
def ind (s : Set ℝ) : ℝ → ℝ := s.indicator fun _ => 1

theorem ind_nonneg (s : Set ℝ) (x : ℝ) : 0 ≤ ind s x := indicator_nonneg (fun _ _ => zero_le_one) _

theorem integrable_ind {g : Measure ℝ} (hg : IsRadon g) {s : Set ℝ} (hs : MeasurableSet s)
    {R : ℝ} (hR : s ⊆ Iic R) : Integrable (ind s) g := by
  rw [ind, integrable_indicator_iff hs]
  exact integrableOn_const (ne_top_of_le_ne_top (hg.2 R) (measure_mono hR))

theorem integral_ind {g : Measure ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x, ind s x ∂g = (g s).toReal := by
  rw [ind, integral_indicator hs]; simp [measureReal_def]

/-- The box indicator. -/
def box (r x y z : ℝ) : ℝ := ind (Icc 0 (r / 4)) x * (ind (Ico r (5 * r / 4)) y *
  ind (Ico r (5 * r / 4)) z)

theorem box_cases (r x y z : ℝ) : box r x y z = 0 ∨ (box r x y z = 1 ∧ x ∈ Icc 0 (r / 4) ∧
    y ∈ Ico r (5 * r / 4) ∧ z ∈ Ico r (5 * r / 4)) := by
  unfold box ind
  by_cases a : x ∈ Icc 0 (r / 4) <;> by_cases b : y ∈ Ico r (5 * r / 4) <;>
    by_cases c : z ∈ Ico r (5 * r / 4) <;> simp [a, b, c]

theorem box_lower {r x y z : ℝ} (hr : 0 < r) (hx : x ∈ Icc 0 (r / 4))
    (hy : y ∈ Ico r (5 * r / 4)) (hz : z ∈ Ico r (5 * r / 4)) : 2 / 15 ≤ k r x y z :=
  k_lower hr hx.1 hx.2 hy.1 (by linarith [hy.2]) hz.1 (by linarith [hz.2])

theorem box_zero {r x y z : ℝ} (hr : 0 < r) (hx : r ≤ x) : box r x y z = 0 := by
  rcases box_cases r x y z with h | ⟨-, h, -⟩
  · exact h
  · linarith [h.2]

theorem boxes_le {r : ℝ} (hr : 0 < r) (x y z : ℝ) :
    2 / 15 * (box r x y z + box r y x z + box r z y x) ≤ k r x y z := by
  rcases box_cases r x y z with h1 | ⟨h1, a, b, c⟩
  · rcases box_cases r y x z with h2 | ⟨h2, a, b, c⟩
    · rcases box_cases r z y x with h3 | ⟨h3, a, b, c⟩
      · rw [h1, h2, h3]; simpa using k_nonneg r x y z
      · rw [h1, h2, h3, ← k_swap12, ← k_swap23, ← k_swap12]; simpa using box_lower hr a b c
    · rw [h1, h2, box_zero hr c.1, k_swap12]; simpa using box_lower hr a b c
  · rw [h1, box_zero hr b.1, box_zero hr c.1]; simpa using box_lower hr a b c

theorem lowerC : LowerC := by
  intro ρ hρ g hg r hr
  have := sfinite hg.1
  have hs : MeasurableSet (Icc 0 (r / 4)) := measurableSet_Icc
  have ht : MeasurableSet (Ico r (5 * r / 4)) := measurableSet_Ico
  have is := integrable_ind hg.1 hs (R := r / 4) Icc_subset_Iic_self
  have it := integrable_ind hg.1 ht (R := 5 * r / 4) fun x hx => hx.2.le
  have i1 : Integrable (fun p : ℝ × ℝ × ℝ => box r p.1 p.2.1 p.2.2) (cube g) :=
    integrable_cube is it it
  have i2 : Integrable (fun p : ℝ × ℝ × ℝ => ind (Ico r (5 * r / 4)) p.1 *
      (ind (Icc 0 (r / 4)) p.2.1 * ind (Ico r (5 * r / 4)) p.2.2)) (cube g) :=
    integrable_cube it is it
  have i3 : Integrable (fun p : ℝ × ℝ × ℝ => ind (Ico r (5 * r / 4)) p.1 *
      (ind (Ico r (5 * r / 4)) p.2.1 * ind (Icc 0 (r / 4)) p.2.2)) (cube g) :=
    integrable_cube it it is
  have i12 := i1.fun_add i2
  have key := integral_mono_ae ((i12.fun_add i3).const_mul (2 / 15)) (integrable_kr3 hρ hg hr)
    (by
      filter_upwards [ae_cube hg.1] with p ⟨h1, h2, h3⟩
      rw [kr3_eq r h1 h2 h3]
      refine le_trans (le_of_eq ?_) (boxes_le hr p.1 p.2.1 p.2.2)
      unfold box; ring)
  rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2] at key
  simp only [box] at key
  rw [integral_cube, integral_cube, integral_cube, integral_ind hs, integral_ind ht] at key
  unfold N shell D
  refine le_trans (le_of_eq ?_) key
  ring

end
end WaveKinetic.Ramp
end

end
