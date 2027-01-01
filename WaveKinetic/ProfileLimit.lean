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

public import WaveKinetic.Budget

/-!
# The profile identity and limits of discrete profiles

The profile identity, positivity of the tail amplitude, and passage to the limit from discrete
profiles.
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
/-! ## The profile identity and positivity of the tail amplitude. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame

/-- `a(u) = u^(ρ-2) W(u)`. -/
noncomputable def amp (ρ : ℝ) (Φ : Measure ℝ) (u : ℝ) : ℝ := u ^ (ρ - 2) * W Φ u

/-- The continuous version of `N` for a profile. -/
noncomputable def dens (ρ : ℝ) (Φ : Measure ℝ) (u : ℝ) : ℝ :=
  (2 - ρ) * (W Φ u / u) - D Φ u / u / beta ρ

theorem le_of_deriv_nonneg {f f' : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hf : ∀ z ∈ Icc x y, HasDerivAt f (f' z) z) (h : ∀ z ∈ Icc x y, 0 ≤ f' z) : f x ≤ f y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    (fun z hz => hf z (Ioo_subset_Icc_self hz))
  have := h c (Ioo_subset_Icc_self hc)
  rw [he] at this
  have := (div_nonneg_iff.mp this)
  rcases this with ⟨h1, -⟩ | ⟨-, h1⟩ <;> linarith

theorem rpow_comb {u : ℝ} (hu : 0 < u) (p q : ℝ) {e : ℝ} (h : p + q = e) :
    u ^ p * u ^ q = u ^ e := by rw [← Real.rpow_add hu, h]

theorem rpow_rpow {u : ℝ} (hu : 0 < u) (p q : ℝ) {e : ℝ} (h : p * q = e) :
    (u ^ p) ^ q = u ^ e := by rw [← Real.rpow_mul hu.le, h]

theorem amp_mul {ρ : ℝ} (Φ : Measure ℝ) {u : ℝ} (hu : 0 < u) :
    amp ρ Φ u * u ^ (2 - ρ) = W Φ u := by
  rw [amp, mul_right_comm, rpow_comb hu _ _ (e := 0) (by ring), Real.rpow_zero, one_mul]

theorem amp_nonneg (ρ : ℝ) (Φ : Measure ℝ) {u : ℝ} (hu : 0 < u) : 0 ≤ amp ρ Φ u :=
  mul_nonneg (by positivity) (W_nonneg _ _)

section
variable {ρ : ℝ} {Φ : Measure ℝ}

theorem hasDerivAt_time (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => W (selfSimilar ρ Φ τ) 1) (D (selfSimilar ρ Φ t) 1) t := by
  set g := selfSimilar ρ Φ
  have ht2 : 0 < t / 2 := by positivity
  have hc := h.dcont 1 one_pos
  have hsub : uIcc (t / 2) t ⊆ Ioi 0 := by
    rw [uIcc_of_le (by linarith)]; exact fun x hx => lt_of_lt_of_le ht2 hx.1
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hc.continuousAt (Ioi_mem_nhds ht))
  refine (hd.const_add (W (g (t / 2)) 1)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with τ hτ
  have := h.ramp (t / 2) (show (0:ℝ) < t / 2 by linarith) τ
    (show (0:ℝ) < τ from lt_trans ht2 hτ) hτ 1 one_pos
  linarith

theorem hasDerivAt_amp (hρ : Adm ρ) (hΦ : IsRadon Φ) (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ))
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (amp ρ Φ) (-(u ^ (ρ - 3) * D Φ u / beta ρ)) u := by
  have hβ := beta_pos hρ
  set e := -(2 * ρ - 1) with he
  have heb : e * -beta ρ = 1 := by rw [he]; linarith [beta_mul hρ]
  have ht : 0 < u ^ e := Real.rpow_pos_of_pos hu _
  have hd := (hasDerivAt_time h ht).comp u (Real.hasDerivAt_rpow_const (p := e) (Or.inl hu.ne'))
  have hinv : ∀ v : ℝ, 0 < v → (v ^ e) ^ (-beta ρ) * 1 = v := fun v hv => by
    rw [mul_one, rpow_rpow hv _ _ heb, Real.rpow_one]
  have hsc : ∀ v : ℝ, 0 < v → (v ^ e) ^ (gamma ρ + beta ρ) = v ^ (ρ - 2) := fun v hv =>
    rpow_rpow hv _ _ (by rw [gamma_add_beta, he]; linear_combination (-(2 - ρ)) * beta_mul hρ)
  rw [D_ss ρ hΦ ht, hinv u hu] at hd
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have : (u ^ e) ^ (3 * gamma ρ) * u ^ (e - 1) = u ^ (ρ - 3) := by
      rw [← Real.rpow_mul hu.le]
      refine rpow_comb hu _ _ ?_
      have := two_gamma hρ
      have h2 : 3 * gamma ρ + 1 = gamma ρ + beta ρ := by linarith
      have h3 : e * (gamma ρ + beta ρ) = ρ - 2 := by
        rw [gamma_add_beta, he]; linear_combination (-(2 - ρ)) * beta_mul hρ
      rw [← h2] at h3; linarith
    have he' : e = -(1 / beta ρ) := by
      rw [he, beta, one_div_one_div]
    rw [← this]
    conv_lhs => rw [show e * u ^ (e - 1) = -(1 / beta ρ) * u ^ (e - 1) by rw [← he']]
    ring
  · filter_upwards [Ioi_mem_nhds hu] with v hv
    simp only [Function.comp, W_ss ρ Φ (Real.rpow_pos_of_pos hv _), hinv v hv, hsc v hv, amp]

theorem hasDerivAt_W (hρ : Adm ρ) (hΦ : IsRadon Φ) (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ))
    {u : ℝ} (hu : 0 < u) : HasDerivAt (W Φ) (dens ρ Φ u) u := by
  have hd := (Real.hasDerivAt_rpow_const (p := 2 - ρ) (Or.inl hu.ne')).mul
    (hasDerivAt_amp hρ hΦ h hu)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have h1 : u ^ (2 - ρ) * u ^ (ρ - 3) = u⁻¹ := by
      rw [rpow_comb hu _ _ (e := -1) (by ring), Real.rpow_neg_one]
    have h2 : u ^ (2 - ρ - 1) * amp ρ Φ u = W Φ u / u := by
      rw [Real.rpow_sub_one hu.ne', ← amp_mul (ρ := ρ) Φ hu]; ring
    unfold dens
    rw [mul_assoc, h2]
    linear_combination (-(D Φ u / beta ρ)) * h1
  · filter_upwards [Ioi_mem_nhds hu] with v hv
    simp only [Pi.mul_apply]
    rw [mul_comm, amp_mul Φ hv]

theorem N_eq_of_hasDerivAt (hΦ : IsRadon Φ) {u d : ℝ} (hd : HasDerivAt (W Φ) d u) :
    N Φ u = d := by
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀' hx]
    simpa using le_W_sub hΦ (u := u) (v := u + x) (by linarith)
  · refine le_of_tendsto hd.tendsto_slope_zero_left ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    have h1 := W_sub_le hΦ (u := u + x) (v := u) (by linarith)
    have h2 : (Φ (Iio u)).toReal ≤ N Φ u := by
      rw [N, ← Iic_eq hΦ]; exact toReal_mono hΦ Iio_subset_Iic_self le_rfl
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ u - (u + x))
    rw [smul_eq_mul, ← div_eq_inv_mul, div_le_iff_of_neg hx]
    linarith

theorem N_eq_dens (hρ : Adm ρ) (hΦ : IsRadon Φ) (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ))
    {u : ℝ} (hu : 0 < u) : N Φ u = dens ρ Φ u :=
  N_eq_of_hasDerivAt hΦ (hasDerivAt_W hρ hΦ h hu)

theorem amp_anti (hρ : Adm ρ) (hΦ : IsRadon Φ) (hD : ∀ r, 0 < r → 0 ≤ D Φ r)
    (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ)) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    amp ρ Φ v ≤ amp ρ Φ u := by
  have hβ := beta_pos hρ
  have := le_of_deriv_nonneg (f := fun z => -amp ρ Φ z) huv
    (fun z hz => (hasDerivAt_amp hρ hΦ h (hu.trans_le hz.1)).neg) fun z hz => by
      have hz0 := hu.trans_le hz.1
      have := hD z hz0
      rw [neg_neg]; positivity
  linarith

theorem D_le_gamma (hρ : Adm ρ) (hΦ : IsRadon Φ) (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ))
    {u : ℝ} (hu : 0 < u) : D Φ u ≤ gamma ρ * W Φ u := by
  have hβ := beta_pos hρ
  have h1 := P_le_N hΦ hu
  rw [N_eq_dens hρ hΦ h hu, dens, P, div_div, le_sub_comm, div_le_iff₀ (by positivity)] at h1
  refine h1.trans_eq ?_
  unfold gamma; field_simp; ring

theorem eq_zero_of_W (hΦ : IsRadon Φ) (h : ∀ r, 0 < r → W Φ r = 0) : Φ = 0 := by
  rw [← Measure.measure_univ_eq_zero]
  have : (univ : Set ℝ) ⊆ ⋃ n : ℕ, Iic (n : ℝ) := fun x _ => mem_iUnion.mpr (exists_nat_ge x)
  refine measure_mono_null this (measure_iUnion_null fun n => ?_)
  have h1 := N_le_W hΦ (q := n + 1) (by positivity)
  rw [h _ (by positivity), zero_div, N, ← Iic_eq hΦ] at h1
  have h2 : Φ (Iic ((n : ℝ) + 1)) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h1 ENNReal.toReal_nonneg) with h | h
    · exact h
    · exact absurd h (hΦ.2 _)
  exact measure_mono_null (Iic_subset_Iic.mpr (by linarith)) h2

/-- The tail amplitude is bounded below. -/
theorem exists_amp_lower (hU : UpperC) (hρ : Adm ρ) (hΦ : IsRadon Φ)
    (hD : ∀ r, 0 < r → 0 ≤ D Φ r) (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ)) (hne : Φ ≠ 0) :
    ∃ A₀, 0 < A₀ ∧ ∀ u, 0 < u → A₀ ≤ amp ρ Φ u := by
  obtain ⟨C₀, hC₀, hup⟩ := hU ρ hρ
  have hβ := beta_pos hρ
  have hanti := fun {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) => amp_anti hρ hΦ hD h hu huv
  have hpos : ∀ r, 0 < r → 0 < amp ρ Φ r := by
    intro r hr
    refine (amp_nonneg ρ Φ hr).lt_of_ne fun h0 => hne (eq_zero_of_W hΦ fun q hq => ?_)
    have hm : 0 < max q r := lt_max_of_lt_left hq
    have h1 := hanti hr (le_max_right q r)
    rw [← h0] at h1
    have h2 : amp ρ Φ (max q r) = 0 := le_antisymm h1 (amp_nonneg _ _ hm)
    have h3 := amp_mul (ρ := ρ) Φ hm
    rw [h2, zero_mul] at h3
    exact le_antisymm ((W_mono hΦ (le_max_left q r)).trans h3.ge) (W_nonneg _ _)
  -- choose a large radius
  set B := amp ρ Φ 1
  have hB := hpos 1 one_pos
  obtain ⟨r, hr1, hr⟩ := exists_large (e := 2 * ρ - 1) (by linarith [hρ.1]) (2 * C₀ * B ^ 2)
  have hr0 : 0 < r := by linarith
  set A := amp ρ Φ r with hA
  have hA0 : 0 < A := hpos r hr0
  have hAB : A ≤ B := hanti one_pos hr1
  have hDq : ∀ q, r ≤ q → D Φ q ≤ C₀ * A ^ 3 * q ^ (3 - 3 * ρ) := fun q hq =>
    (hup Φ A r hΦ hA0.le hr0 (fun q hq => by
      rw [← amp_mul (ρ := ρ) Φ (hr0.trans_le hq)]
      exact mul_le_mul_of_nonneg_right (hanti hr0 hq) (Real.rpow_nonneg (by linarith) _)) q hq).2
  have hdrop : ∀ v, r ≤ v → A / 2 ≤ amp ρ Φ v := by
    intro v hv
    have key := le_of_deriv_nonneg
      (f := fun z => amp ρ Φ z - C₀ * A ^ 3 * z ^ (1 - 2 * ρ))
      (f' := fun z => -(z ^ (ρ - 3) * D Φ z / beta ρ) -
        C₀ * A ^ 3 * ((1 - 2 * ρ) * z ^ (1 - 2 * ρ - 1))) hv
      (fun z hz => (hasDerivAt_amp hρ hΦ h (hr0.trans_le hz.1)).sub
        ((Real.hasDerivAt_rpow_const (Or.inl (hr0.trans_le hz.1).ne')).const_mul _))
      (fun z hz => by
        have hz0 := hr0.trans_le hz.1
        have h1 : (1 - 2 * ρ) = -(1 / beta ρ) := by rw [beta, one_div_one_div]; ring
        have h2 : z ^ (1 - 2 * ρ - 1) = z ^ (ρ - 3) * z ^ (3 - 3 * ρ) :=
          (rpow_comb hz0 _ _ (by ring)).symm
        rw [h2, h1]
        have h3 : z ^ (ρ - 3) * D Φ z / beta ρ ≤
            z ^ (ρ - 3) * (C₀ * A ^ 3 * z ^ (3 - 3 * ρ)) / beta ρ := by
          gcongr; exact hDq z hz.1
        have : C₀ * A ^ 3 * (-(1 / beta ρ) * (z ^ (ρ - 3) * z ^ (3 - 3 * ρ))) =
            -(z ^ (ρ - 3) * (C₀ * A ^ 3 * z ^ (3 - 3 * ρ)) / beta ρ) := by ring
        rw [this]; linarith)
    have hv0 := hr0.trans_le hv
    have h1 : 0 ≤ C₀ * A ^ 3 * v ^ (1 - 2 * ρ) := by positivity
    have h2 : r ^ (1 - 2 * ρ) * r ^ (2 * ρ - 1) = 1 := by
      rw [rpow_comb hr0 _ _ (e := 0) (by ring), Real.rpow_zero]
    have h3 : C₀ * A ^ 2 * r ^ (1 - 2 * ρ) ≤ 1 / 2 := by
      have hp : 0 < r ^ (1 - 2 * ρ) := by positivity
      have : 2 * C₀ * A ^ 2 ≤ r ^ (2 * ρ - 1) := le_trans (by gcongr) hr.le
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hA0.le
    simp only [← hA] at key
    linarith
  refine ⟨A / 2, by positivity, fun u hu => ?_⟩
  rcases le_total r u with hu' | hu'
  · exact hdrop u hu'
  · exact (by linarith : A / 2 ≤ A).trans (hanti hu hu')

end

end WaveKinetic.Laws
end

section
/-! ## From the integrated profile identity to a self-similar solution. -/

open MeasureTheory Set Filter Topology

namespace WaveKinetic.Frame

noncomputable section

/-- Derivative of `x W(x)` for a profile. -/
def pd (ρ : ℝ) (Φ : Measure ℝ) (q : ℝ) : ℝ := (3 - ρ) * W Φ q - D Φ q / beta ρ

/-- The integrated profile identity. -/
def ProfId (ρ : ℝ) (Φ : Measure ℝ) : Prop := ∀ u v : ℝ, 0 < u → u ≤ v →
  v * W Φ v - u * W Φ u = ∫ q in u..v, pd ρ Φ q

variable {ρ : ℝ} {Φ : Measure ℝ}

theorem cont_pd (hΦ : IsRadon Φ) (hD : ContinuousOn (D Φ) (Ioi 0)) :
    ContinuousOn (pd ρ Φ) (Ioi 0) :=
  (continuousOn_const.mul (W_continuous hΦ).continuousOn).sub (hD.div_const _)

theorem deriv_W (hρ : Adm ρ) (hΦ : IsRadon Φ) (hD : ContinuousOn (D Φ) (Ioi 0))
    (hI : ProfId ρ Φ) {u : ℝ} (hu : 0 < u) : HasDerivAt (W Φ) (Laws.dens ρ Φ u) u := by
  have hc := cont_pd (ρ := ρ) hΦ hD
  have hu2 : 0 < u / 2 := by positivity
  have hlt : u / 2 < u := by linarith
  have hsub : uIcc (u / 2) u ⊆ Ioi 0 := by
    rw [uIcc_of_le hlt.le]; exact fun x hx => lt_of_lt_of_le hu2 hx.1
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hc.continuousAt (Ioi_mem_nhds hu))
  have h1 : HasDerivAt (fun x => x * W Φ x) (pd ρ Φ u) u := by
    refine (hd.const_add (u / 2 * W Φ (u / 2))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hlt] with x hx
    have := hI _ x hu2 (le_of_lt hx)
    linarith
  refine ((h1.div (hasDerivAt_id u) hu.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
  · have := (beta_pos hρ).ne'
    simp only [pd, Laws.dens, id]
    field_simp; ring
  · filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x)
    simp [hx.ne']

theorem deriv_ss (hρ : Adm ρ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hW : HasDerivAt (W Φ) (Laws.dens ρ Φ (t ^ (-beta ρ) * r)) (t ^ (-beta ρ) * r)) :
    HasDerivAt (fun τ => W (selfSimilar ρ Φ τ) r) (t ^ (3 * gamma ρ) * D Φ (t ^ (-beta ρ) * r)) t := by
  have h1 := Real.hasDerivAt_rpow_const (x := t) (p := gamma ρ + beta ρ) (Or.inl ht.ne')
  have h2 := (Real.hasDerivAt_rpow_const (x := t) (p := -beta ρ) (Or.inl ht.ne')).mul_const r
  have h3 := h1.mul (hW.comp t h2)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hβ := (beta_pos hρ).ne'
    have e1 : t ^ (gamma ρ + beta ρ - 1) = t ^ (3 * gamma ρ) := by
      congr 1; linarith [Laws.two_gamma hρ]
    have e2 : t ^ (gamma ρ + beta ρ) * t ^ (-beta ρ - 1) = t ^ (3 * gamma ρ) * t ^ (-beta ρ) := by
      rw [Laws.rpow_comb ht _ _ rfl, Laws.rpow_comb ht _ _ (e := gamma ρ + beta ρ + (-beta ρ - 1))
        (by linarith [Laws.two_gamma hρ])]
    have hq : 0 < t ^ (-beta ρ) * r := by positivity
    have key : (gamma ρ + beta ρ) * W Φ (t ^ (-beta ρ) * r) -
        beta ρ * (t ^ (-beta ρ) * r) * Laws.dens ρ Φ (t ^ (-beta ρ) * r) =
          D Φ (t ^ (-beta ρ) * r) := by
      rw [Laws.gamma_add_beta]
      generalize t ^ (-beta ρ) * r = q at *
      unfold Laws.dens
      field_simp; ring
    rw [← key, e1]
    simp only [Function.comp]
    linear_combination (-beta ρ * r * Laws.dens ρ Φ (t ^ (-beta ρ) * r)) * e2
  · filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact Laws.W_ss ρ Φ hτ r

theorem rampSol_of_profId (hS : SSC) (hF : FinC) (hρ : Adm ρ) (hΦ : InX ρ Φ)
    (hI : ProfId ρ Φ) : RampSol ρ (Ioi 0) (selfSimilar ρ Φ) := by
  obtain ⟨hD0, hD⟩ := hF ρ hρ Φ hΦ
  have hcont : ∀ r : ℝ, 0 < r → ContinuousOn (fun τ => D (selfSimilar ρ Φ τ) r) (Ioi 0) := by
    intro r hr
    have c1 : ContinuousOn (fun τ : ℝ => τ ^ (3 * gamma ρ)) (Ioi 0) :=
      continuousOn_id.rpow_const fun x (hx : 0 < x) => Or.inl hx.ne'
    have c2 : ContinuousOn (fun τ : ℝ => τ ^ (-beta ρ) * r) (Ioi 0) :=
      (continuousOn_id.rpow_const fun x (hx : 0 < x) => Or.inl hx.ne').mul continuousOn_const
    have c3 : ContinuousOn (fun τ : ℝ => D Φ (τ ^ (-beta ρ) * r)) (Ioi 0) :=
      hD.comp c2 fun x (hx : 0 < x) => show 0 < x ^ (-beta ρ) * r by positivity
    exact (c1.mul c3).congr fun τ hτ => ((hS ρ hρ Φ hΦ τ hτ).2 r hr).2
  have hsub : ∀ s t : ℝ, 0 < s → Icc s t ⊆ Ioi 0 := fun s t hs x hx => lt_of_lt_of_le hs hx.1
  have hramp : ∀ s t : ℝ, 0 < s → s ≤ t → ∀ r : ℝ, 0 < r →
      W (selfSimilar ρ Φ t) r - W (selfSimilar ρ Φ s) r =
        ∫ τ in s..t, D (selfSimilar ρ Φ τ) r := by
    intro s t hs hst r hr
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => W (selfSimilar ρ Φ τ) r) (fun τ hτ => ?_)
      (((hcont r hr).mono (hsub s t hs)).intervalIntegrable_of_Icc hst)).symm
    rw [uIcc_of_le hst] at hτ
    have hτ0 : 0 < τ := hs.trans_le hτ.1
    rw [((hS ρ hρ Φ hΦ τ hτ0).2 r hr).2]
    exact deriv_ss hρ hτ0 hr (deriv_W hρ hΦ.1 hD hI (by positivity))
  refine ⟨fun t ht => (hS ρ hρ Φ hΦ t ht).1, fun s hs t ht hst => ?_, hcont,
    fun s hs t _ hst r hr => hramp s t hs hst.le r hr⟩
  obtain ⟨-, A, hA⟩ := (hS ρ hρ Φ hΦ t ht).1
  refine ⟨A, fun τ hτ r hr => le_trans ?_ (hA r hr)⟩
  have hτ0 : 0 < τ := lt_of_lt_of_le hs hτ.1
  have hr0 : 0 < r := by linarith
  rw [← sub_nonneg, hramp τ t hτ0 hτ.2 r hr0]
  refine intervalIntegral.integral_nonneg hτ.2 fun u hu => ?_
  have hu0 := hτ0.trans_le hu.1
  rw [((hS ρ hρ Φ hΦ u hu0).2 r hr0).2]
  exact mul_nonneg (by positivity) (hD0 _ (by positivity)).2

end

end WaveKinetic.Frame
end

section
/-! ## Interface between the discrete fixed point and the limit passage for profiles. -/

open MeasureTheory Set Filter Topology

namespace WaveKinetic.Frame

noncomputable section

/-- `W (lat h n m)` at node `k`. -/
def Wk (h : ℝ) (n : ℕ) (m : ℕ → ℝ) (k : ℕ) : ℝ := W (lat h n m) (pos h k)

/-- The output of Lemma 5.2 on one lattice: barriers and the stationary identity
`QL(x_k) = β ((2-ρ) W_k - k (W_{k+1} - W_k))`, where `k (W_{k+1} - W_k) = x_k N_k`. -/
structure FixedSol (ρ B r₀ A h : ℝ) (n : ℕ) (m : ℕ → ℝ) : Prop where
  pos_h : 0 < h
  nonneg : NonNeg n m
  norm : NormLE ρ (lat h n m) A
  lower : ∀ k, k ≤ n → pos h k ^ (2 - ρ) ≤ Wk h n m k
  upper : ∀ k, k ≤ n → r₀ ≤ pos h k → Wk h n m k ≤ pos h k ^ (2 - ρ) + B * pos h k ^ (3 - 3 * ρ)
  stat : ∀ k, k < n → QL h n m (pos h k) =
    beta ρ * ((2 - ρ) * Wk h n m k - k * (Wk h n m (k + 1) - Wk h n m k))

/-- A sequence of discrete profiles with mesh `→ 0` and length `→ ∞`. -/
def FixedC : Prop := ∀ ρ, Adm ρ → ∃ (B r₀ A : ℝ) (hs : ℕ → ℝ) (ns : ℕ → ℕ) (ms : ℕ → ℕ → ℝ),
  0 < B ∧ 0 < r₀ ∧ (∀ j, FixedSol ρ B r₀ A (hs j) (ns j) (ms j)) ∧
  Tendsto hs atTop (𝓝 0) ∧ Tendsto (fun j => pos (hs j) (ns j)) atTop atTop

end

end WaveKinetic.Frame
end

section
/-! ## Passage to the limit for discrete profiles. -/

open MeasureTheory Set Filter Topology Finset

namespace WaveKinetic.Frame

noncomputable section

/-! ### Rescaling a lattice -/

section scale
variable {h c : ℝ} {n : ℕ} {m : ℕ → ℝ}

theorem pos_scale (c h : ℝ) (i : ℕ) : pos (c * h) i = c * pos h i := by unfold pos; ring

theorem D_scale (hm : NonNeg n m) (hc : 0 < c) (r : ℝ) :
    D (lat (c * h) n m) (c * r) = D (lat h n m) r := by
  simp only [D_lat hm, pos_scale, Laws.kr_scale hc]

theorem QL_scale (hh : 0 < h) (hc : 0 < c) (r : ℝ) : QL (c * h) n m (c * r) = QL h n m r := by
  have hc' := mul_pos hc hh
  rw [QL_eq hc', QL_eq hh]
  refine sum_congr rfl fun p _ => ?_
  unfold kev
  split_ifs
  · rw [← kr_sorted hc', ← kr_sorted hh]; simp only [pos_scale, Laws.kr_scale hc]
  · rfl

theorem W_scale (hm : NonNeg n m) (hc : 0 < c) (q : ℝ) :
    W (lat (c * h) n m) q = c * W (lat h n m) (q / c) := by
  rw [W_lat hm, W_lat hm, ← pr_smul]
  refine sum_congr rfl fun i _ => ?_
  simp only [pos_scale]
  have e : c * max (q / c - pos h i) 0 = max (q - c * pos h i) 0 := by
    rw [← Laws.ramp_scale hc, mul_div_cancel₀ _ hc.ne']
  rw [← e]; ring

end scale

/-! ### Moving points -/

theorem W_lip {ρ A R x y : ℝ} {g : Measure ℝ} (hg : IsRadon g) (hA : NormLE ρ g A)
    (hx : x ≤ R) (hy : y ≤ R) : |W g x - W g y| ≤ A * (2 * max R 1) ^ (2 - ρ) * |x - y| := by
  have key : ∀ x y, y ≤ x → x ≤ R → |W g x - W g y| ≤ A * (2 * max R 1) ^ (2 - ρ) * |x - y| := by
    intro x y h hx
    rw [abs_of_nonneg (sub_nonneg.2 (W_mono hg h)), abs_of_nonneg (sub_nonneg.2 h), mul_comm]
    exact (W_sub_le hg h).trans (mul_le_mul_of_nonneg_left
      ((N_mono hg hx).trans (N_bound hg hA R)) (sub_nonneg.2 h))
  rcases le_total y x with h | h
  · exact key x y h hx
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y x h hy

theorem tendsto_W_move {ρ A x : ℝ} {gs : ℕ → Measure ℝ} {g : Measure ℝ} {ys : ℕ → ℝ}
    (hg : ∀ j, IsRadon (gs j) ∧ NormLE ρ (gs j) A) (hW : WTendsto gs atTop g) (hx : 0 < x)
    (hy : Tendsto ys atTop (𝓝 x)) : Tendsto (fun j => W (gs j) (ys j)) atTop (𝓝 (W g x)) := by
  have h1 : Tendsto (fun j => W (gs j) (ys j) - W (gs j) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun j => A * (2 * max (x + 1) 1) ^ (2 - ρ) * |ys j - x|) ?_ ?_
    · filter_upwards [hy.eventually (gt_mem_nhds (show x < x + 1 by linarith))] with j hj
      exact W_lip (hg j).1 (hg j).2 hj.le (by linarith)
    · simpa using ((hy.sub_const x).abs).const_mul (A * (2 * max (x + 1) 1) ^ (2 - ρ))
  simpa using h1.add (hW x hx)

/-! ### A sequence of discrete profiles -/

structure Seq (ρ B r₀ A : ℝ) (hs : ℕ → ℝ) (ns : ℕ → ℕ) (ms : ℕ → ℕ → ℝ) : Prop where
  sol : ∀ j, FixedSol ρ B r₀ A (hs j) (ns j) (ms j)
  mesh : Tendsto hs atTop (𝓝 0)
  len : Tendsto (fun j => pos (hs j) (ns j)) atTop atTop

/-- Left node. -/
def nd (h x : ℝ) : ℝ := pos h (idx h x)

theorem nd_le {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) : nd h x ≤ x := sub_nonneg.1 (fr_nonneg hh hx)

theorem le_nd {h x : ℝ} (hh : 0 < h) : x - h ≤ nd h x := by
  have := fr_le hh x; unfold fr at this; unfold nd pos; linarith

theorem pos_succ (h : ℝ) (k : ℕ) : pos h (k + 1) = pos h k + h := by unfold pos; push_cast; ring

/-- The discrete integrand. -/
def fk (ρ h : ℝ) (n : ℕ) (m : ℕ → ℝ) (k : ℕ) : ℝ :=
  (2 - ρ) * Wk h n m k + Wk h n m (k + 1) - QL h n m (pos h k) / beta ρ

/-- Defect of the discrete identity between nodes. -/
def defect (ρ h : ℝ) (n : ℕ) (m : ℕ → ℝ) (x : ℝ) : ℝ :=
  x * W (lat h n m) x - prim h (fk ρ h n m) x

section one
variable {ρ B r₀ A h : ℝ} {n : ℕ} {m : ℕ → ℝ} (H : FixedSol ρ B r₀ A h n m)
include H

theorem sum_fk (hρ : Adm ρ) {k : ℕ} (hk : k ≤ n) :
    h * ∑ i ∈ range k, fk ρ h n m i = pos h k * Wk h n m k := by
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih (by omega), pos_succ, fk, H.stat k hk,
      mul_div_cancel_left₀ _ (beta_pos hρ).ne']
    unfold pos; ring

theorem idx_lt {x : ℝ} (hx : 0 ≤ x) (hL : x < pos h n) : idx h x < n := by
  have := (nd_le H.pos_h hx).trans_lt hL
  exact (pos_mono H.pos_h).reflect_lt this

theorem defect_eq (hρ : Adm ρ) {x : ℝ} (hx : 0 ≤ x) (hL : x < pos h n) :
    defect ρ h n m x = (x - nd h x) * (W (lat h n m) x - fk ρ h n m (idx h x)) +
      nd h x * (W (lat h n m) x - W (lat h n m) (nd h x)) := by
  rw [defect, prim, sum_fk H hρ (idx_lt H hx hL).le]
  unfold nd fr Wk pos; ring

end one

/-- Uniform bound on `D` over an interval. -/
theorem D_unif {ρ : ℝ} (hρ : Adm ρ) {A u v : ℝ} (hA : 0 ≤ A) (hu : 0 < u) (huv : u ≤ v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g, IsRadon g → NormLE ρ g A → ∀ q ∈ Icc u v, D g q ≤ K := by
  obtain ⟨C, hC, hU⟩ := Ramp.upperC ρ hρ
  have hamp := Ramp.amp_nonneg (ρ := ρ) hA hu
  have hv : 0 < v := hu.trans_le huv
  refine ⟨C * Ramp.amp ρ A u ^ 3 * v ^ (3 - 3 * ρ), by positivity, fun g hg hn q hq => ?_⟩
  refine (hU g _ u hg hamp hu (Ramp.W_le_amp hρ hg hn hu) q hq.1).2.trans ?_
  have : 0 ≤ q := hu.le.trans hq.1
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow this hq.2 (by linarith [hρ.2])) (by positivity)

namespace Seq
variable {ρ B r₀ A : ℝ} {hs : ℕ → ℝ} {ns : ℕ → ℕ} {ms : ℕ → ℕ → ℝ} {Φ : Measure ℝ}

theorem bd (S : Seq ρ B r₀ A hs ns ms) (j : ℕ) :
    IsRadon (lat (hs j) (ns j) (ms j)) ∧ NormLE ρ (lat (hs j) (ns j) (ms j)) A :=
  ⟨lat_radon (S.sol j).pos_h _ _, (S.sol j).norm⟩

theorem tendsto_nd (S : Seq ρ B r₀ A hs ns ms) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun j => nd (hs j) x) atTop (𝓝 x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j => x - hs j) ?_
    tendsto_const_nhds (fun j => le_nd (S.sol j).pos_h) fun j => nd_le (S.sol j).pos_h hx
  simpa using (tendsto_const_nhds (x := x)).sub S.mesh

theorem tendsto_nd' (S : Seq ρ B r₀ A hs ns ms) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun j => pos (hs j) (idx (hs j) x + 1)) atTop (𝓝 x) := by
  simp only [pos_succ]
  have := (S.tendsto_nd hx).add S.mesh
  rw [add_zero] at this; exact this

theorem ev_lt (S : Seq ρ B r₀ A hs ns ms) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ j in atTop, idx (hs j) x < ns j :=
  (S.len.eventually_gt_atTop x).mono fun j hj => idx_lt (S.sol j) hx hj

theorem tendsto_QL (S : Seq ρ B r₀ A hs ns ms) (hρ : Adm ρ) (hD : DContC) (hΦ : InX ρ Φ)
    (hW : WTendsto (fun j => lat (hs j) (ns j) (ms j)) atTop Φ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun j => QL (hs j) (ns j) (ms j) (nd (hs j) x)) atTop (𝓝 (D Φ x)) := by
  let y := fun j => nd (hs j) x
  let c := fun j => x / y j
  let G := fun j => lat (c j * hs j) (ns j) (ms j)
  have hy : Tendsto y atTop (𝓝 x) := S.tendsto_nd hx.le
  have hc : Tendsto c atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := x)).div hy hx.ne'
    rw [div_self hx.ne'] at this; exact this
  have hev : ∀ᶠ j in atTop, 0 < y j ∧ 1 ≤ c j ∧ c j ≤ 2 ∧ c j * y j = x := by
    filter_upwards [hy.eventually (lt_mem_nhds (show x / 2 < x by linarith))] with j hj
    have h0 : 0 < y j := by linarith
    exact ⟨h0, (one_le_div h0).2 (nd_le (S.sol j).pos_h hx.le), (div_le_iff₀ h0).2 (by linarith),
      div_mul_cancel₀ _ h0.ne'⟩
  have hG : ∀ᶠ j in atTop, IsRadon (G j) ∧ NormLE ρ (G j) (2 * A) := by
    filter_upwards [hev] with j ⟨_, h1, h2, _⟩
    have hc0 : 0 < c j := by linarith
    refine ⟨lat_radon (mul_pos hc0 (S.sol j).pos_h) _ _, fun q hq => ?_⟩
    simp only [G]
    rw [W_scale (S.sol j).nonneg hc0, mul_assoc]
    exact mul_le_mul h2 ((W_mono (S.bd j).1 (div_le_self (by linarith) h1)).trans ((S.bd j).2 q hq))
      (W_nonneg _ _) zero_le_two
  have hGW : WTendsto G atTop Φ := fun q hq => by
    have h1 : Tendsto (fun j => q / c j) atTop (𝓝 q) := by
      have := (tendsto_const_nhds (x := q)).div hc one_ne_zero
      rw [div_one] at this; exact this
    have h2 := hc.mul (tendsto_W_move S.bd hW hq h1)
    rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [hev] with j ⟨_, h1, _⟩
    exact (W_scale (S.sol j).nonneg (by linarith) q).symm
  have hGD := hD ρ hρ ℕ atTop G Φ (2 * A) inferInstance hΦ hG hGW x hx
  have herr : Tendsto (fun j => D (G j) x - QL (c j * hs j) (ns j) (ms j) x) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [hev] with j ⟨_, h1, _⟩
      exact ha.trans_le (sub_nonneg.2 (QL_le (mul_pos (by linarith) (S.sol j).pos_h)
        (S.sol j).nonneg x))
    · obtain ⟨R, hR⟩ := trunc_small hρ (2 * A) hx (half_pos hb)
      filter_upwards [hev, hG, S.len.eventually_ge_atTop (max R 0)] with j ⟨_, h1, _⟩ hGj hj
      have hc0 : 0 < c j := by linarith
      refine (hR _ _ _ (mul_pos hc0 (S.sol j).pos_h) (S.sol j).nonneg ?_ hGj.2).trans_lt (by linarith)
      rw [pos_scale]
      exact (le_max_left R 0).trans (hj.trans (le_mul_of_one_le_left ((le_max_right _ _).trans hj) h1))
  have := hGD.sub herr
  simp only [sub_sub_cancel, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [hev] with j ⟨_, h1, _, h3⟩
  conv_lhs => rw [← h3]
  exact QL_scale (S.sol j).pos_h (by linarith) _

theorem tendsto_fk (S : Seq ρ B r₀ A hs ns ms) (hρ : Adm ρ) (hD : DContC) (hΦ : InX ρ Φ)
    (hW : WTendsto (fun j => lat (hs j) (ns j) (ms j)) atTop Φ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun j => fk ρ (hs j) (ns j) (ms j) (idx (hs j) x)) atTop (𝓝 (pd ρ Φ x)) := by
  have h1 := tendsto_W_move S.bd hW hx (S.tendsto_nd hx.le)
  have h2 := tendsto_W_move S.bd hW hx (S.tendsto_nd' hx.le)
  have h3 := S.tendsto_QL hρ hD hΦ hW hx
  have : pd ρ Φ x = (2 - ρ) * W Φ x + W Φ x - D Φ x / beta ρ := by unfold pd; ring
  rw [this]
  exact ((h1.const_mul _).add h2).sub (h3.div_const _)

theorem tendsto_defect (S : Seq ρ B r₀ A hs ns ms) (hρ : Adm ρ) (hD : DContC) (hΦ : InX ρ Φ)
    (hW : WTendsto (fun j => lat (hs j) (ns j) (ms j)) atTop Φ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun j => defect ρ (hs j) (ns j) (ms j) x) atTop (𝓝 0) := by
  have hn := S.tendsto_nd hx.le
  have h1 := ((tendsto_const_nhds (x := x)).sub hn).mul ((hW x hx).sub (S.tendsto_fk hρ hD hΦ hW hx))
  have h2 := hn.mul ((hW x hx).sub (tendsto_W_move S.bd hW hx hn))
  have h3 := h1.add h2
  simp only [sub_self, zero_mul, mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [S.len.eventually_gt_atTop x] with j hj
  exact (defect_eq (S.sol j) hρ hx.le hj).symm

theorem profId (S : Seq ρ B r₀ A hs ns ms) (hρ : Adm ρ) (hD : DContC) (hΦ : InX ρ Φ)
    (hW : WTendsto (fun j => lat (hs j) (ns j) (ms j)) atTop Φ) : ProfId ρ Φ := by
  intro u v hu huv
  have hv := hu.trans_le huv
  have hA := normLE_nonneg (S.bd 0).2
  have hβ := beta_pos hρ
  obtain ⟨K, hK, hKb⟩ := D_unif hρ hA (half_pos hu) ((half_le_self hu.le).trans huv)
  set Nb := A * (2 * max (2 * v) 1) ^ (2 - ρ) with hNb
  have hNb0 : 0 ≤ Nb := by positivity
  have hbd : ∀ᶠ j in atTop, ∀ x ∈ Icc u v,
      |fk ρ (hs j) (ns j) (ms j) (idx (hs j) x)| ≤ 3 * (2 * v * Nb) + K / beta ρ := by
    filter_upwards [S.mesh.eventually (gt_mem_nhds (half_pos hu))] with j hj x hx
    have H := S.sol j
    have hx0 : 0 ≤ x := hu.le.trans hx.1
    have h1 := le_nd (x := x) H.pos_h
    have h2 := nd_le H.pos_h hx0
    have hWb : ∀ q, 0 ≤ q → q ≤ 2 * v → W (lat (hs j) (ns j) (ms j)) q ≤ 2 * v * Nb := fun q a b =>
      (W_le (S.bd j).1 a).trans (mul_le_mul b ((N_mono (S.bd j).1 b).trans (N_bound (S.bd j).1 H.norm _))
        (N_nonneg _ _) (by linarith))
    have w1 := hWb (nd (hs j) x) (pos_nonneg H.pos_h _) (by linarith [hx.2])
    have w2 := hWb (pos (hs j) (idx (hs j) x + 1)) (pos_nonneg H.pos_h _) (by
      rw [pos_succ]; unfold nd at h2; linarith [hx.2])
    have w3 := W_nonneg (lat (hs j) (ns j) (ms j)) (nd (hs j) x)
    have w4 := W_nonneg (lat (hs j) (ns j) (ms j)) (pos (hs j) (idx (hs j) x + 1))
    have q1 := div_nonneg (QL_nonneg H.pos_h H.nonneg (nd (hs j) x)) hβ.le
    have q2 : QL (hs j) (ns j) (ms j) (nd (hs j) x) / beta ρ ≤ K / beta ρ :=
      div_le_div_of_nonneg_right ((QL_le H.pos_h H.nonneg _).trans
        (hKb _ (S.bd j).1 H.norm _ ⟨by linarith [hx.1], h2.trans hx.2⟩)) hβ.le
    have p1 : 0 ≤ (2 - ρ) * W (lat (hs j) (ns j) (ms j)) (nd (hs j) x) :=
      mul_nonneg (by linarith [hρ.2]) w3
    have p2 : (2 - ρ) * W (lat (hs j) (ns j) (ms j)) (nd (hs j) x) ≤
        2 * W (lat (hs j) (ns j) (ms j)) (nd (hs j) x) :=
      mul_le_mul_of_nonneg_right (by linarith [hρ.1]) w3
    unfold nd at *
    unfold fk Wk
    rw [abs_le]; constructor <;> linarith
  have hint := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := u) (b := v) (l := atTop) (f := pd ρ Φ)
    (F := fun j => stp (hs j) (fk ρ (hs j) (ns j) (ms j)))
    (fun _ => 3 * (2 * v * Nb) + K / beta ρ)
    (Eventually.of_forall fun j => (measurable_stp _ _).aestronglyMeasurable)
    (hbd.mono fun j hj => Eventually.of_forall fun x hx => by
      rw [uIoc_of_le huv] at hx; exact hj x ⟨hx.1.le, hx.2⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x hx => by
      rw [uIoc_of_le huv] at hx; exact S.tendsto_fk hρ hD hΦ hW (hu.trans hx.1))
  have htot := (hint.add (S.tendsto_defect hρ hD hΦ hW hv)).sub (S.tendsto_defect hρ hD hΦ hW hu)
  simp only [add_zero, sub_zero] at htot
  refine tendsto_nhds_unique (((hW v hv).const_mul v).sub ((hW u hu).const_mul u))
    (htot.congr fun j => ?_)
  rw [integral_stp' (S.sol j).pos_h _ hu.le huv]
  unfold defect; ring

theorem lower (S : Seq ρ B r₀ A hs ns ms) (hρ : Adm ρ)
    (hW : WTendsto (fun j => lat (hs j) (ns j) (ms j)) atTop Φ) {r : ℝ} (hr : 0 < r) :
    r ^ (2 - ρ) ≤ W Φ r := by
  refine le_of_tendsto_of_tendsto ((S.tendsto_nd hr.le).rpow_const (Or.inr (by linarith [hρ.2])))
    (hW r hr) ?_
  filter_upwards [S.ev_lt hr.le] with j hj
  exact ((S.sol j).lower _ hj.le).trans (W_mono (S.bd j).1 (nd_le (S.sol j).pos_h hr.le))

theorem upper (S : Seq ρ B r₀ A hs ns ms) (hρ : Adm ρ) (hr₀ : 0 < r₀)
    (hW : WTendsto (fun j => lat (hs j) (ns j) (ms j)) atTop Φ) {r : ℝ} (hr : r₀ ≤ r) :
    W Φ r ≤ r ^ (2 - ρ) + B * r ^ (3 - 3 * ρ) := by
  have hr0 := hr₀.trans_le hr
  have hn := S.tendsto_nd' hr0.le
  refine le_of_tendsto_of_tendsto (hW r hr0)
    ((hn.rpow_const (Or.inr (by linarith [hρ.2]))).add
      ((hn.rpow_const (p := 3 - 3 * ρ) (Or.inr (by linarith [hρ.2]))).const_mul B)) ?_
  filter_upwards [S.ev_lt hr0.le] with j hj
  have hle : r ≤ pos (hs j) (idx (hs j) r + 1) := by
    have := le_nd (x := r) (S.sol j).pos_h
    rw [pos_succ]; unfold nd at this; linarith
  exact (W_mono (S.bd j).1 hle).trans ((S.sol j).upper _ hj (hr.trans hle))

end Seq

theorem profExistC (hFx : FixedC) (hS : SSC) (hF : FinC) (hD : DContC) : ProfExistC := by
  intro ρ hρ
  obtain ⟨B, r₀, A, hs, ns, ms, hB, hr₀, hsol, hm, hl⟩ := hFx ρ hρ
  have S : Seq ρ B r₀ A hs ns ms := ⟨hsol, hm, hl⟩
  obtain ⟨Φ, σ, hσ, hΦ, hA, hW⟩ := compactC ρ hρ _ A S.bd
  have S' : Seq ρ B r₀ A (fun j => hs (σ j)) (fun j => ns (σ j)) (fun j => ms (σ j)) :=
    ⟨fun j => hsol _, hm.comp hσ.tendsto_atTop, hl.comp hσ.tendsto_atTop⟩
  have hΦX : InX ρ Φ := ⟨hΦ, A, hA⟩
  exact ⟨Φ, B, r₀, ⟨hΦX, rampSol_of_profId hS hF hρ hΦX (S'.profId hρ hD hΦX hW)⟩, hB, hr₀,
    fun r hr => S'.lower hρ hW hr, fun r hr => S'.upper hρ hr₀ hW hr⟩

end

end WaveKinetic.Frame
end

end
