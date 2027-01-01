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

public import WaveKinetic.Drift

/-!
# Test functions as superpositions of ramps

Representation of test functions and of the kernel by superpositions of ramps, continuity of
the kernel on the closed octant, and the proof of `KernelSpec`.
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
/-! ## Superpositions of ramps and their integrals. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame

noncomputable section

/-- The superposition `∫₀ᴿ (u - x)₊ η(u) du`. -/
def mix (η : ℝ → ℝ) (R x : ℝ) : ℝ := ∫ u in Ioc 0 R, max (u - x) 0 * η u

/-- `φ` is the superposition of ramps with continuous density `η` on `(0, R]`. -/
structure IsMix (φ η : ℝ → ℝ) (R : ℝ) : Prop where
  cont : Continuous η
  pos : 0 < R
  eq : ∀ x, 0 ≤ x → φ x = mix η R x

theorem integrableOn_mul_cont {f η : ℝ → ℝ} {R : ℝ} (hf : Continuous f) (hη : Continuous η) :
    IntegrableOn (fun u => f u * η u) (Ioc 0 R) :=
  ((hf.mul hη).integrableOn_Icc (a := 0) (b := R)).mono_set Ioc_subset_Icc_self

theorem exists_bound_Ioc {η : ℝ → ℝ} (hη : Continuous η) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ u ∈ Ioc 0 R, |η u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hη.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun u hu => (hM u (Ioc_subset_Icc_self hu)).trans
    (le_max_left _ _)⟩

theorem integral_mix {φ η : ℝ → ℝ} {R : ℝ} (hm : IsMix φ η R) {g : Measure ℝ} (hg : IsRadon g) :
    ∫ x, φ x ∂g = ∫ u in Ioc 0 R, W g u * η u := by
  have := sfinite hg
  rw [integral_congr_ae ((ae_nonneg hg).mono fun x hx => hm.eq x hx)]
  obtain ⟨M, hM0, hM⟩ := exists_bound_Ioc hm.cont R
  have hint : Integrable (Function.uncurry fun x u => max (u - x) 0 * η u)
      (g.prod (volume.restrict (Ioc 0 R))) := by
    have hη := hm.cont
    refine ((integrable_ramp hg R).mul_prod (integrable_const M)).mono'
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) ?_
    have : ∀ᵐ q ∂(g.prod (volume.restrict (Ioc (0 : ℝ) R))), q.2 ∈ Ioc 0 R :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [this] with q hq
    simp only [Function.uncurry]
    rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le_max (by linarith [hq.2]) le_rfl) (hM _ hq) (norm_nonneg _)
      (le_max_right _ _)
  unfold mix
  rw [integral_integral_swap hint]
  simp only [integral_mul_const, W]

theorem integrable_mix {φ η : ℝ → ℝ} {R : ℝ} (hm : IsMix φ η R) (hφ : Measurable φ)
    {g : Measure ℝ} (hg : IsRadon g) : Integrable φ g := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_Ioc hm.cont R
  have hR := hm.pos
  refine ((integrable_ramp hg R).mul_const (M * R)).mono' hφ.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg hg] with x hx
  rw [hm.eq x hx, mix]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 R)
    (f := fun u => max (u - x) 0 * η u) (C := max (R - x) 0 * M) measure_Ioc_lt_top fun u hu => by
      rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
      exact mul_le_mul (max_le_max (by linarith [hu.2]) le_rfl) (hM _ hu) (norm_nonneg _)
        (le_max_right _ _)
  rw [Real.volume_real_Ioc_of_le hR.le, sub_zero] at this
  linarith

/-! ### The kernel of a superposition -/

theorem kernel_congr {φ ψ : ℝ → ℝ} (h : ∀ x, 0 ≤ x → φ x = ψ x) {x y z : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : kernel φ x y z = kernel ψ x y z := by
  rw [kernel_eq _ hx hy hz, kernel_eq _ hx hy hz]
  refine sym_ind (P := fun a b c => Ks φ a b c = Ks ψ a b c) hx hy hz fun a b c ha hab hbc => ?_
  unfold Ks diff1 diff2
  congr 2
  · rw [h (c + (b - a)) (by linarith), h (c - (b - a)) (by linarith), h c (by linarith)]
  · by_cases hw : w2 a b c = 0
    · simp [hw]
    obtain ⟨he, -⟩ := w2_pos_imp ha hab hbc hw
    rw [h c (by linarith), h _ he.le, h a ha, h b (by linarith)]

theorem continuous_ks (a b c : ℝ) : Continuous fun r => ks r a b c := by
  unfold ks tent trap; fun_prop

theorem Ks_mix {η : ℝ → ℝ} (hη : Continuous η) (R : ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Ks (mix η R) a b c = ∫ u in Ioc 0 R, ks u a b c * η u := by
  have I : ∀ x, IntegrableOn (fun u => max (u - x) 0 * η u) (Ioc 0 R) := fun x =>
    integrableOn_mul_cont (by fun_prop) hη
  have e : (fun u => ks u a b c * η u) = fun u =>
      (w1 b c * (max (u - (c + (b - a))) 0 * η u + max (u - (c - (b - a))) 0 * η u -
        2 * (max (u - c) 0 * η u)) +
      w2 a b c * (max (u - c) 0 * η u + max (u - (a + b - c)) 0 * η u - max (u - a) 0 * η u -
        max (u - b) 0 * η u)) / 3 := by
    ext u; rw [← Ks_ramp u hab hbc]; unfold Ks diff1 diff2 ramp; ring
  have i1 := (((I (c + (b - a))).fun_add (I (c - (b - a)))).fun_sub ((I c).const_mul 2)).const_mul
    (w1 b c)
  have i2 := ((((I c).fun_add (I (a + b - c))).fun_sub (I a)).fun_sub (I b)).const_mul (w2 a b c)
  rw [e, integral_div, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_sub ((I _).fun_add (I _)) ((I c).const_mul 2), integral_add (I _) (I _),
    integral_const_mul, integral_sub (((I c).fun_add (I _)).fun_sub (I a)) (I b),
    integral_sub ((I c).fun_add (I _)) (I a), integral_add (I _) (I _)]
  rfl

theorem kernel_mix {φ η : ℝ → ℝ} {R : ℝ} (hm : IsMix φ η R) {p : ℝ × ℝ × ℝ}
    (hx : 0 ≤ p.1) (hy : 0 ≤ p.2.1) (hz : 0 ≤ p.2.2) :
    kernel φ p.1 p.2.1 p.2.2 = ∫ u in Ioc 0 R, kr3 u p * η u := by
  simp_rw [kr3_eq _ hx hy hz]
  rw [kernel_congr hm.eq hx hy hz, kernel_eq _ hx hy hz]
  exact Ks_mix hm.cont R (sort3_le _ _ _).1 (sort3_le _ _ _).2

/-! ### Uniform domination -/

theorem k_le_theta' {u R x y z : ℝ} (hu : 0 < u) (huR : u ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) : k u x y z ≤ theta (2 * R) x * (theta (2 * R) y * theta (2 * R) z) := by
  rw [← mul_assoc]
  refine (k_le_theta hu hx hy hz).trans ?_
  have m := fun x => theta_mono (r := 2 * u) (r' := 2 * R) (by positivity) (by linarith) x
  have n := theta_nonneg (2 * u)
  have n' := theta_nonneg (2 * R)
  exact mul_le_mul (mul_le_mul (m x) (m y) (n _) (n' _)) (m z) (n _) (mul_nonneg (n' _) (n' _))

/-- `D g u ≤ bθ ρ A (2R)³` for `0 < u ≤ R`. -/
theorem D_le' {ρ A u R : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g) (h : NormLE ρ g A)
    (hu : 0 < u) (huR : u ≤ R) : D g u ≤ bθ ρ A (2 * R) ^ 3 := by
  refine (D_le_of_theta hg hu (bθ_nonneg hρ (normLE_nonneg h) (by linarith))
    (le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
      (lintegral_theta_le' hρ hg h (S := 2 * R) (by linarith)))).2
  exact theta_mono (by positivity) (by linarith) x

theorem measurable_D {g : Measure ℝ} (hg : IsRadon g) : Measurable (D g) := by
  have := sfinite hg
  have : SFinite (cube g) := by unfold cube; infer_instance
  exact (StronglyMeasurable.integral_prod_right (f := kr3)
    measurable_kr3₂.stronglyMeasurable).measurable

theorem integrableOn_D_mul {ρ A R : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g)
    (h : NormLE ρ g A) {η : ℝ → ℝ} (hη : Continuous η) :
    IntegrableOn (fun u => D g u * η u) (Ioc 0 R) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_Ioc hη R
  refine Integrable.mono' (integrable_const (bθ ρ A (2 * R) ^ 3 * M))
    ((measurable_D hg).mul hη.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_mul, Real.norm_of_nonneg (D_nonneg hg u)]
  have := D_le' hρ hg h hu.1 hu.2
  exact mul_le_mul this (hM u hu) (norm_nonneg _) ((D_nonneg hg u).trans this)

theorem collision_mix {ρ : ℝ} {φ η : ℝ → ℝ} {R : ℝ} (hρ : Adm ρ) (hm : IsMix φ η R)
    {g : Measure ℝ} (hg : InX ρ g) : collision g φ = ∫ u in Ioc 0 R, D g u * η u := by
  obtain ⟨hg, A, hA⟩ := hg
  have := sfinite hg
  have : SFinite (cube g) := by unfold cube; infer_instance
  have hR := hm.pos
  have hη := hm.cont
  obtain ⟨M, hM0, hM⟩ := exists_bound_Ioc hη R
  unfold collision
  rw [integral_congr_ae ((ae_cube hg).mono fun p hp => kernel_mix hm hp.1 hp.2.1 hp.2.2)]
  have hθ := integrable_theta hρ hg hA (S := 2 * R) (by positivity)
  have hint : Integrable (Function.uncurry fun p u => kr3 u p * η u)
      ((cube g).prod (volume.restrict (Ioc 0 R))) := by
    refine ((integrable_cube hθ hθ hθ).mul_prod (integrable_const M)).mono'
      ((measurable_kr3₂.comp measurable_swap).mul
        (hη.measurable.comp measurable_snd)).aestronglyMeasurable ?_
    have h1 : ∀ᵐ q ∂((cube g).prod (volume.restrict (Ioc (0 : ℝ) R))), q.2 ∈ Ioc 0 R :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    have h2 : ∀ᵐ q ∂((cube g).prod (volume.restrict (Ioc (0 : ℝ) R))),
        0 ≤ q.1.1 ∧ 0 ≤ q.1.2.1 ∧ 0 ≤ q.1.2.2 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_cube hg)
    filter_upwards [h1, h2] with q hq ⟨a1, a2, a3⟩
    simp only [Function.uncurry]
    rw [kr3_eq _ a1 a2 a3, norm_mul, Real.norm_of_nonneg (k_nonneg _ _ _ _)]
    have := k_le_theta' hq.1 hq.2 a1 a2 a3
    exact mul_le_mul this (hM _ hq) (norm_nonneg _) ((k_nonneg _ _ _ _).trans this)
  rw [integral_integral_swap hint]
  simp only [integral_mul_const, D]

end
end WaveKinetic.Ramp
end

section
/-! ## Test functions are superpositions of ramps. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame

noncomputable section

theorem mix_eq {η : ℝ → ℝ} (hη : Continuous η) {R x : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) :
    mix η R x = ∫ u in x..R, (u - x) * η u := by
  have hc : Continuous fun u => max (u - x) 0 * η u := by fun_prop
  rw [mix, ← intervalIntegral.integral_of_le (hx.trans hxR),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
      (hc.intervalIntegrable x R)]
  have h0 : ∫ u in (0 : ℝ)..x, max (u - x) 0 * η u = ∫ u in (0 : ℝ)..x, (0 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le hx] at hu
      simp [max_eq_right (sub_nonpos.2 hu.2)]
  rw [h0, intervalIntegral.integral_zero, zero_add]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hxR] at hu
  simp [max_eq_left (sub_nonneg.2 hu.1)]

theorem mix_eq_zero (η : ℝ → ℝ) {R x : ℝ} (hx : R ≤ x) : mix η R x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
    simp [max_eq_right (show u - x ≤ 0 by linarith [hu.2])]

/-- Taylor's formula with integral remainder. -/
theorem isMix_of_deriv {f f' η : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hη : Continuous η)
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (η x) x)
    (z1 : ∀ x, R ≤ x → f x = 0) (z2 : f' R = 0) : IsMix f η R := by
  refine ⟨hη, hR, fun x hx => ?_⟩
  rcases le_total R x with hxR | hxR
  · rw [z1 x hxR, mix_eq_zero η hxR]
  rw [mix_eq hη hx hxR, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => (u - x) * f' u - f u), z1 R le_rfl, z2]
  · ring
  · intro u _
    convert (((hasDerivAt_id' u).sub_const x).mul (h2 u)).sub (h1 u) using 1
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem deriv_eq_zero_of_vanish {f : ℝ → ℝ} {R : ℝ} (hf : ∀ x, R ≤ x → f x = 0)
    (hc : Continuous (deriv f)) {x : ℝ} (hx : R ≤ x) : deriv f x = 0 := by
  have : IsClosed {y | deriv f y = 0} := isClosed_eq hc continuous_const
  refine closure_minimal (s := Ioi R) (fun y hy => ?_) this (by rwa [closure_Ioi])
  have : f =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hy] with z hz using hf z hz.le
  simp [this.deriv_eq]

theorem contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Continuous (deriv (deriv f)) := by
  obtain ⟨h1, -, h2⟩ := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) f from hf)
  exact ⟨h1, contDiff_one_iff_deriv.1 h2⟩

theorem exists_isMix {φ : ℝ → ℝ} (hφ : IsTest φ) : ∃ R, IsMix φ (deriv (deriv φ)) R := by
  obtain ⟨hc, R, hR⟩ := hφ
  obtain ⟨h1, h2, h3⟩ := contDiff_two hc
  have z : ∀ x, max R 1 ≤ x → φ x = 0 := fun x hx => hR x ((le_max_left _ _).trans hx)
  exact ⟨max R 1, isMix_of_deriv (lt_max_of_lt_right one_pos) h3 (fun x => (h1 x).hasDerivAt)
    (fun x => (h2 x).hasDerivAt) z (deriv_eq_zero_of_vanish z h2.continuous le_rfl)⟩

/-! ### Construction of test functions -/

/-- The primitive vanishing at `R`. -/
def anti (η : ℝ → ℝ) (R x : ℝ) : ℝ := ∫ u in x..R, η u

theorem hasDerivAt_anti {η : ℝ → ℝ} (hη : Continuous η) (R x : ℝ) :
    HasDerivAt (anti η R) (-η x) x :=
  intervalIntegral.integral_hasDerivAt_left (hη.intervalIntegrable _ _)
    (hη.stronglyMeasurableAtFilter _ _) hη.continuousAt

theorem continuous_anti {η : ℝ → ℝ} (hη : Continuous η) (R : ℝ) : Continuous (anti η R) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_anti hη R x).continuousAt

theorem anti_eq_zero {η : ℝ → ℝ} {R x : ℝ} (hz : ∀ u, R ≤ u → η u = 0) (hx : R ≤ x) :
    anti η R x = 0 := by
  rw [anti, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_ge hx] at hu; exact hz u hu.1

/-- The test function with second derivative `η` vanishing above `R`. -/
def test (η : ℝ → ℝ) (R : ℝ) : ℝ → ℝ := anti (anti η R) R

theorem isTest_test {η : ℝ → ℝ} {R : ℝ} (hη : Continuous η) (hz : ∀ u, R ≤ u → η u = 0) :
    IsTest (test η R) := by
  have hc := continuous_anti hη R
  have d1 := hasDerivAt_anti hc R
  have e1 : deriv (anti (anti η R) R) = fun x => -anti η R x := funext fun x => (d1 x).deriv
  have d2 : ∀ x, HasDerivAt (fun x => -anti η R x) (η x) x := fun x => by
    simpa using (hasDerivAt_anti hη R x).fun_neg
  refine ⟨?_, R, fun x hx => anti_eq_zero (fun u hu => anti_eq_zero hz hu) hx⟩
  refine contDiff_succ_iff_deriv.2 (show _ ∧ _ ∧ ContDiff ℝ 1 _ from
    ⟨fun x => (d1 x).differentiableAt, by simp, ?_⟩)
  rw [e1, contDiff_one_iff_deriv, funext fun x => (d2 x).deriv]
  exact ⟨fun x => (d2 x).differentiableAt, hη⟩

theorem isMix_test {η : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hη : Continuous η)
    (hz : ∀ u, R ≤ u → η u = 0) : IsMix (test η R) η R :=
  isMix_of_deriv (f' := fun x => -anti η R x) hR hη (hasDerivAt_anti (continuous_anti hη R) R)
    (fun x => by simpa using (hasDerivAt_anti hη R x).fun_neg)
    (fun x hx => anti_eq_zero (fun u hu => anti_eq_zero hz hu) hx) (by simp [anti])

/-! ### A bump density -/

/-- Triangular density of mass one on `[r, r + ε]`. -/
def bump (r ε u : ℝ) : ℝ := 4 / ε ^ 2 * max (ε / 2 - |u - (r + ε / 2)|) 0

theorem continuous_bump (r ε : ℝ) : Continuous (bump r ε) := by unfold bump; fun_prop

theorem bump_nonneg (r ε u : ℝ) : 0 ≤ bump r ε u := by unfold bump; positivity

theorem bump_eq_zero {r ε u : ℝ} (h : u ≤ r ∨ r + ε ≤ u) : bump r ε u = 0 := by
  rw [bump, max_eq_right, mul_zero]
  rw [sub_nonpos]
  rcases h with h | h
  · exact le_abs.2 (Or.inr (by linarith))
  · exact le_abs.2 (Or.inl (by linarith))

theorem integral_bump {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∫ u in Ioc 0 (r + ε), bump r ε u = 1 := by
  have hc := continuous_bump r ε
  rw [← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 r)
      (hc.intervalIntegrable r (r + ε)),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable r (r + ε / 2))
      (hc.intervalIntegrable (r + ε / 2) (r + ε))]
  have h0 : ∫ u in (0 : ℝ)..r, bump r ε u = ∫ u in (0 : ℝ)..r, (0 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le hr.le] at hu; exact bump_eq_zero (Or.inl hu.2)
  have h1 : ∫ u in r..r + ε / 2, bump r ε u = ∫ u in r..r + ε / 2, 4 / ε ^ 2 * (u - r) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by linarith)] at hu
      simp only [bump]
      rw [abs_of_nonpos (by linarith [hu.2]), max_eq_left (by linarith [hu.1])]; ring
  have h2 : ∫ u in r + ε / 2..r + ε, bump r ε u =
      ∫ u in r + ε / 2..r + ε, 4 / ε ^ 2 * (r + ε - u) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by linarith)] at hu
      simp only [bump]
      rw [abs_of_nonneg (by linarith [hu.1]), max_eq_left (by linarith [hu.2])]; ring
  rw [h0, h1, h2, intervalIntegral.integral_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => 4 / ε ^ 2 * ((u - r) ^ 2 / 2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => 4 / ε ^ 2 * (-((r + ε - u) ^ 2) / 2))]
  · field_simp; ring
  · intro u _
    convert (((((hasDerivAt_id' u).const_sub (r + ε)).pow 2).neg.div_const 2).const_mul
      (4 / ε ^ 2)) using 1
    simp
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro u _
    convert ((((hasDerivAt_id' u).sub_const r).pow 2).div_const 2).const_mul (4 / ε ^ 2) using 1
    simp
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The bump average of `F` is close to `F r`. -/
theorem abs_bump_sub_le {r ε δ : ℝ} (hr : 0 < r) (hε : 0 < ε) {F : ℝ → ℝ}
    (hF : IntegrableOn (fun u => F u * bump r ε u) (Ioc 0 (r + ε)))
    (H : ∀ u, r ≤ u → u ≤ r + ε → |F u - F r| ≤ δ) :
    |(∫ u in Ioc 0 (r + ε), F u * bump r ε u) - F r| ≤ δ := by
  have hb : IntegrableOn (bump r ε) (Ioc 0 (r + ε)) :=
    ((continuous_bump r ε).integrableOn_Icc (a := 0)).mono_set Ioc_subset_Icc_self
  have e : F r = ∫ u in Ioc 0 (r + ε), F r * bump r ε u := by
    rw [integral_const_mul, integral_bump hr hε, mul_one]
  have e' : δ = ∫ u in Ioc 0 (r + ε), δ * bump r ε u := by
    rw [integral_const_mul, integral_bump hr hε, mul_one]
  rw [e, ← integral_sub hF (hb.const_mul _), e']
  refine (abs_integral_le_integral_abs).trans (integral_mono (hF.sub (hb.const_mul _)).abs
    (hb.const_mul _) fun u => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (bump_nonneg r ε u)]
  by_cases hu : u ≤ r ∨ r + ε ≤ u
  · simp [bump_eq_zero hu]
  push Not at hu
  exact mul_le_mul_of_nonneg_right (H u hu.1.le hu.2.le) (bump_nonneg _ _ _)

end
end WaveKinetic.Ramp
end

section
/-! ## Continuity of kernels on the closed octant. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame

noncomputable section

/-- The closed octant. -/
def oct : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}

/-- Sorted nonnegative triples. -/
def sord : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2}

def srt (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (lo3 p.1 p.2.1 p.2.2, mid3 p.1 p.2.1 p.2.2, hi3 p.1 p.2.1 p.2.2)

theorem continuous_srt : Continuous srt := by
  obtain ⟨h1, h2, h3⟩ := continuous_sym (X := ℝ × ℝ × ℝ) (x := fun p => p.1)
    (y := fun p => p.2.1) (z := fun p => p.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
  exact h1.prodMk (h2.prodMk h3)

theorem srt_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ oct) : srt p ∈ sord :=
  sym_ind (P := fun a b c => 0 ≤ a ∧ a ≤ b ∧ b ≤ c) hp.1 hp.2.1 hp.2.2 fun _ _ _ a b c => ⟨a, b, c⟩

theorem continuousOn_sym {F : ℝ → ℝ → ℝ → ℝ}
    (h : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) sord) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => sym F p.1 p.2.1 p.2.2) oct :=
  h.comp continuous_srt.continuousOn fun _ hp => srt_mem hp

/-- A product `w * f` is continuous if `w` is continuous off a set `Z` and the product is
dominated by a continuous function vanishing on `Z`. -/
theorem continuousOn_mul_of_bound {X : Type*} [TopologicalSpace X] {S Z : Set X} {w f B : X → ℝ}
    (hf : ContinuousOn f S) (hB : ContinuousOn B S) (hw : ∀ x ∈ S, x ∉ Z → ContinuousAt w x)
    (hZ : ∀ x ∈ S, x ∈ Z → B x = 0) (hbd : ∀ x ∈ S, |w x * f x| ≤ B x) :
    ContinuousOn (fun x => w x * f x) S := by
  intro x hx
  by_cases hz : x ∈ Z
  · have h0 : w x * f x = 0 := abs_nonpos_iff.1 ((hbd x hx).trans (hZ x hx hz).le)
    unfold ContinuousWithinAt
    beta_reduce
    rw [h0]
    refine squeeze_zero_norm' ?_ (hZ x hx hz ▸ (hB x hx).tendsto)
    filter_upwards [self_mem_nhdsWithin] with y hy using hbd y hy
  · exact (hw x hx hz).continuousWithinAt.mul (hf x hx)

/-- Continuity of a kernel of the form (2.1). -/
theorem continuousOn_comb {F₁ F₂ B₁ B₂ : ℝ → ℝ → ℝ → ℝ}
    (h₁ : Continuous fun p : ℝ × ℝ × ℝ => F₁ p.1 p.2.1 p.2.2)
    (h₂ : Continuous fun p : ℝ × ℝ × ℝ => F₂ p.1 p.2.1 p.2.2)
    (c₁ : Continuous fun p : ℝ × ℝ × ℝ => B₁ p.1 p.2.1 p.2.2)
    (c₂ : Continuous fun p : ℝ × ℝ × ℝ => B₂ p.1 p.2.1 p.2.2)
    (z₁ : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → b ≤ 0 → B₁ a b c = 0)
    (z₂ : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → a + b - c ≤ 0 → B₂ a b c = 0)
    (b₁ : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → |w1 b c * F₁ a b c| ≤ B₁ a b c)
    (b₂ : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → |w2 a b c * F₂ a b c| ≤ B₂ a b c) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      (w1 p.2.1 p.2.2 * F₁ p.1 p.2.1 p.2.2 + w2 p.1 p.2.1 p.2.2 * F₂ p.1 p.2.1 p.2.2) / 3) sord := by
  refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) _
  · refine continuousOn_mul_of_bound (Z := {p | p.2.1 ≤ 0})
      (w := fun p : ℝ × ℝ × ℝ => w1 p.2.1 p.2.2) h₁.continuousOn c₁.continuousOn ?_
      (fun p hp hz => z₁ _ _ _ hp.1 hp.2.1 hp.2.2 hz) (fun p hp => b₁ _ _ _ hp.1 hp.2.1 hp.2.2)
    intro p hp hz
    have hb : 0 < p.2.1 := not_le.1 hz
    have hc : 0 < p.2.2 := hb.trans_le hp.2.2
    unfold w1
    exact continuousAt_const.div (by fun_prop) (by positivity)
  · refine continuousOn_mul_of_bound (Z := {p | p.1 + p.2.1 - p.2.2 ≤ 0})
      (w := fun p : ℝ × ℝ × ℝ => w2 p.1 p.2.1 p.2.2) h₂.continuousOn c₂.continuousOn ?_
      (fun p hp hz => z₂ _ _ _ hp.1 hp.2.1 hp.2.2 hz) (fun p hp => b₂ _ _ _ hp.1 hp.2.1 hp.2.2)
    intro p hp hz
    obtain ⟨ha, hab, hbc⟩ := hp
    have he : 0 < p.1 + p.2.1 - p.2.2 := not_le.1 hz
    have ha : 0 < p.1 := by linarith
    have hb : 0 < p.2.1 := by linarith
    have hc : 0 < p.2.2 := by linarith
    unfold w2
    exact Continuous.continuousAt (f := fun p : ℝ × ℝ × ℝ => p.1 + p.2.1 - p.2.2) (by fun_prop)
      |>.div (g := fun p : ℝ × ℝ × ℝ => p.1 * p.2.1 * p.2.2) (Continuous.continuousAt (by fun_prop))
        (show p.1 * p.2.1 * p.2.2 ≠ 0 by positivity) |>.sqrt

theorem continuousOn_k {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => k r p.1 p.2.1 p.2.2) oct := by
  refine continuousOn_sym (F := ks r) (continuousOn_comb (F₁ := tent r) (F₂ := trap r)
    (B₁ := fun a b c => √(b * (2 / r))) (B₂ := fun a b c => √((a + b - c) * (2 / r)))
    ?_ ?_ (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_)
  · unfold tent; fun_prop
  · unfold trap; fun_prop
  · intro a b c _ _ _ hb; exact sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hb (by positivity))
  · intro a b c _ _ _ he; exact sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg he (by positivity))
  · intro a b c ha hab hbc
    have hb := ha.trans hab
    rw [abs_of_nonneg (mul_nonneg (w1_nonneg _ _) (tent_nonneg _ _ _ _))]
    rcases (tent_nonneg r a b c).eq_or_lt with ht | ht
    · rw [← ht, mul_zero]; exact sqrt_nonneg _
    obtain ⟨-, h2, -⟩ := tent_pos ht
    have hb0 : 0 < b := by linarith [tent_le (c := c) r hab]
    have hc0 : 0 < c := by linarith
    have htb : tent r a b c ≤ b := (tent_le r hab).trans (by linarith)
    refine le_sqrt_of_sq_le ?_
    rw [w1, mul_pow, div_pow, sq_sqrt (by positivity), one_pow, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity)]
    have : 1 ≤ 2 / r * c := by rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
    calc tent r a b c ^ 2 ≤ b * b * 1 := by nlinarith
      _ ≤ b * b * (2 / r * c) := by gcongr
      _ = _ := by ring
  · intro a b c ha hab hbc
    rw [abs_of_nonneg (mul_nonneg (w2_nonneg _ _ _) (trap_nonneg _ _ _ _))]
    by_cases hw : w2 a b c = 0
    · rw [hw, zero_mul]; exact sqrt_nonneg _
    obtain ⟨he, ha0, hb0, hc0⟩ := w2_pos_imp ha hab hbc hw
    rcases (trap_nonneg r a b c).eq_or_lt with ht | ht
    · rw [← ht, mul_zero]; exact sqrt_nonneg _
    obtain ⟨-, h2, -⟩ := trap_pos ht
    have htl := trap_le (a := a) r hbc
    refine le_sqrt_of_sq_le ?_
    rw [w2, mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h3 : 1 ≤ 2 / r * b := by rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
    have h4 : trap r a b c ^ 2 ≤ a * c := by nlinarith
    calc (a + b - c) * trap r a b c ^ 2 ≤ (a + b - c) * (a * c) * 1 := by
          rw [mul_one]; gcongr
      _ ≤ (a + b - c) * (a * c) * (2 / r * b) := by gcongr
      _ = _ := by ring

end
end WaveKinetic.Ramp
end

section
/-! ## The kernel is the continuous extension of the permutation average. -/

open MeasureTheory Set Filter Topology

namespace WaveKinetic.Frame

theorem kernelC : KernelC := by
  intro φ hφ
  refine ⟨fun x y z hx hy hz => ?_, ?_⟩
  · rw [Ramp.kernel_eq φ hx.le hy.le hz.le, ← Ramp.Kperm_eq_K φ hx hy hz]; rfl
  obtain ⟨R, hm⟩ := Ramp.exists_isMix hφ
  set η := deriv (deriv φ)
  have hη : Continuous η := hm.cont
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => ∫ u in Ioc 0 R, Ramp.k u p.1 p.2.1 p.2.2 * η u)
      Ramp.oct := by
    refine continuousOn_of_dominated (bound := fun u => |η u|) (fun p _ => ?_) (fun p hp => ?_)
      ((hη.abs.integrableOn_Icc (a := 0) (b := R)).mono_set Ioc_subset_Icc_self) ?_
    · exact ((Ramp.continuous_ks _ _ _).mul hη).aestronglyMeasurable
    · refine Eventually.of_forall fun u => ?_
      rw [norm_mul, Real.norm_of_nonneg (Ramp.k_nonneg _ _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Ramp.k_le_one u hp.1 hp.2.1 hp.2.2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (Ramp.continuousOn_k hu.1).mul continuousOn_const
  refine hc.congr fun p hp => ?_
  rw [Ramp.kernel_mix hm hp.1 hp.2.1 hp.2.2]
  simp only [Ramp.kr3_eq _ hp.1 hp.2.1 hp.2.2]

end WaveKinetic.Frame
end

end
