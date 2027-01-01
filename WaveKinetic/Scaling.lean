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

public import WaveKinetic.RampForm

/-!
# Scaling laws and structure of profiles

The scaling laws for solutions in ramp form, and absolute continuity and the condensate for
every nonzero profile.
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
/-! ## Scaling laws for ramp solutions. The shell mass is replaced by the continuous majorant
`√(D / c)`, which avoids measurability of the shell mass in time. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame
open Finset (range sum_range_succ sum_le_sum)

theorem shl_succ (j : ℕ) : shl (j + 1) = 5 * shl j / 4 := by unfold shl; ring

theorem toReal_union_le {g : Measure ℝ} (hg : IsRadon g) {s u v : Set ℝ} {R : ℝ}
    (h : s ⊆ u ∪ v) (hu : u ⊆ Iic R) (hv : v ⊆ Iic R) :
    (g s).toReal ≤ (g u).toReal + (g v).toReal := by
  rw [← ENNReal.toReal_add (ne_top_of_sub hg hu) (ne_top_of_sub hg hv)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_top_of_sub hg hu, ne_top_of_sub hg hv⟩)
    ((measure_mono h).trans (measure_union_le _ _))

theorem cover_shells {g : Measure ℝ} (hg : IsRadon g) (n : ℕ) :
    (g (Iio (shl n))).toReal ≤ (g (Iio 4)).toReal + ∑ j ∈ range n, shell g (shl j) := by
  induction n with
  | zero => simp [shl]
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc]
    refine le_trans (toReal_union_le hg (u := Iio (shl n)) (v := Ico (shl n) (5 * shl n / 4))
      (R := shl (n + 1)) ?_ ?_ ?_) (by change _ + shell g (shl n) ≤ _; linarith)
    · intro x hx
      rw [mem_Iio, shl_succ] at hx
      rcases lt_or_ge x (shl n) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    · intro x hx; rw [mem_Iic, shl_succ]; rw [mem_Iio] at hx; linarith [four_le_shl n]
    · intro x hx; rw [mem_Iic, shl_succ]; exact hx.2.le

theorem half_le_P8 {g : Measure ℝ} (hg : IsRadon g) : (g (Iio 4)).toReal ≤ 2 * (W g 8 / 8) := by
  have := mul_le_W hg (measurableSet_Iio (a := (4 : ℝ))) (r := 8) (c := 4)
    Iio_subset_Iic_self fun x hx => by rw [mem_Iio] at hx; linarith
  linarith

/-- Rate in the shell budget. -/
noncomputable def rate (g : ℝ → Measure ℝ) (r : ℝ) : ℝ := 2 / 5 * (W (g 0) (r / 4) / (r / 4))

/-- Continuous majorant of the shell mass. -/
noncomputable def maj (g : ℝ → Measure ℝ) (s r : ℝ) : ℝ := √(D (g s) r / rate g r)

theorem scalingC (hA : AprioriC) (hF : FinC) (hL : LowerC) : ScalingC := by
  intro ρ hρ κ hκ _
  obtain ⟨C, hC, hT⟩ := hA ρ hρ
  obtain ⟨c, C', L, hc, hC', hL0, hS⟩ := scaling_laws (C₂ := C) hρ.1 hρ.2 hκ hC.le
  refine ⟨c, C', L, hc, hC', hL0, fun g A h hinit t ht hΛ => ?_⟩
  have h0I : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  have hA0 : 0 < A := by
    have := (hinit 1 le_rfl)
    have h1 := (W_nonneg (g 0) 1).trans this.2
    simp only [Real.one_rpow, mul_one] at h1
    rcases h1.eq_or_lt with h1 | h1
    · subst h1
      have hβ : beta ρ ≠ 0 := by
        have : 0 < 2 * ρ - 1 := by linarith [hρ.1]
        unfold beta; positivity
      simp [Lam, Real.zero_rpow hβ] at hΛ
      linarith
    · exact h1
  have hrate : ∀ r, 4 ≤ r → 0 < rate g r := fun r hr => by
    have hr4 : 0 < r / 4 := by linarith
    have : 0 < W (g 0) (r / 4) := lt_of_lt_of_le (by positivity) (hinit (r / 4) (by linarith)).1
    unfold rate; positivity
  have hD0 : ∀ s r, 0 ≤ s → 0 < r → 0 ≤ D (g s) r := fun s r hs hr =>
    ((hF ρ hρ _ (h.mem s hs)).1 r hr).2
  have hmaj : ∀ s r, 0 ≤ s → 4 ≤ r → maj g s r ^ 2 = D (g s) r / rate g r := fun s r hs hr =>
    Real.sq_sqrt (div_nonneg (hD0 s r hs (by linarith)) (hrate r hr).le)
  have hle : ∀ s r, 0 ≤ s → 4 ≤ r → shell (g s) r ≤ maj g s r := fun s r hs hr => by
    have hr0 : 0 < r := by linarith
    have hr4 : 0 < r / 4 := by linarith
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀' (hrate r hr)]
    refine le_trans ?_ (hL ρ hρ _ (h.mem s hs) r hr0)
    have : W (g 0) (r / 4) / (r / 4) ≤ N (g s) (r / 4) :=
      (div_le_div_of_nonneg_right (ramp_mono hF hρ h (Icc_sub_Ici le_rfl) hs hr4) hr4.le).trans
        (P_le_N (radon_of h hs) hr4)
    unfold rate; gcongr
  obtain ⟨hd, hm⟩ := hT g A h (fun r hr => (hinit r hr).2) t ht.le
  refine hS A t (fun s r => W (g s) r) (fun s r => N (g s) r) (maj g) hA0 ht
    ⟨fun r hr => (hinit r hr).1, fun r hr => (hinit r hr).2,
      fun s u r hs hsu _ hr => ramp_mono hF hρ h (Icc_sub_Ici hs) hsu hr,
      fun r _ => W_nonneg _ _,
      fun s r q hs _ hr hrq => P_mono (radon_of h hs) hr hrq,
      fun r hr => P_le_N (radon_of h ht.le) hr,
      fun r hr => (hd r hr).2, hm, ?_, ?_, ?_⟩ hΛ
  · intro r hr
    have : ContinuousOn (fun s => maj g s r ^ 2) (Icc 0 t) :=
      (((h.dcont r (by linarith)).mono (Icc_sub_Ici le_rfl)).div_const (rate g r)).sqrt.pow 2
    exact this.integrableOn_Icc
  · intro r a b hr ha hab _
    rw [ramp_eq h ha (ha.trans hab) hab (by linarith), intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    refine le_of_eq (setIntegral_congr_fun measurableSet_Icc fun s hs => ?_)
    rw [hmaj s r (ha.trans hs.1) hr]
    exact mul_div_cancel₀ _ (hrate r hr).ne'
  · intro s R n hs _ hR hcov
    have hg := radon_of h hs
    have h1 := (P_le_Iio hg (by linarith : 0 < R)).trans
      (toReal_mono hg (Iio_subset_Iio hcov) Iio_subset_Iic_self)
    have h2 := cover_shells hg n
    have h3 := half_le_P8 hg
    have h4 : ∑ j ∈ range n, shell (g s) (shl j) ≤ ∑ j ∈ range n, maj g s (shl j) :=
      sum_le_sum fun j _ => hle s _ hs (four_le_shl j)
    unfold P at h1
    linarith

end WaveKinetic.Laws
end

section
/-! ## Domination of measures on intervals implies global domination. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology

theorem cdf_add (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    (μ (Iic b)).toReal = (μ (Iic a)).toReal + (μ (Ioc a b)).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hab]

theorem cdf_rightCont (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    ContinuousWithinAt (fun y => (μ (Iic y)).toReal) (Ici x) x := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have := tendsto_measure_biInter_gt (μ := μ) (s := Iic) (a := x)
    (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ _ h => Iic_subset_Iic.mpr h)
    ⟨x + 1, by linarith, measure_ne_top _ _⟩
  have e : (⋂ r > x, Iic r) = Iic x := by
    ext y
    simp only [mem_iInter, mem_Iic]
    exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense h, fun h r hr => h.trans hr.le⟩
  rw [e] at this
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this

theorem measure_le_of_Ioc {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, a ≤ b → (μ (Ioc a b)).toReal ≤ (ν (Ioc a b)).toReal) : μ ≤ ν := by
  let F : ℝ → ℝ := fun x => (ν (Iic x)).toReal - (μ (Iic x)).toReal
  have hF : ∀ a b, a ≤ b → F b - F a = (ν (Ioc a b)).toReal - (μ (Ioc a b)).toReal := by
    intro a b hab
    simp only [F, cdf_add ν hab, cdf_add μ hab]; ring
  let f : StieltjesFunction ℝ :=
    ⟨F, fun a b hab => by linarith [hF a b hab, h a b hab],
      fun x => (cdf_rightCont ν x).sub (cdf_rightCont μ x)⟩
  have : μ + f.measure = ν := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) fun a b hab => ?_
    · rw [add_apply, StieltjesFunction.measure_Ioc]
      exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    · rw [add_apply, StieltjesFunction.measure_Ioc]
      change _ + ENNReal.ofReal (F b - F a) = _
      rw [hF a b hab.le, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact add_tsub_cancel_of_le ((ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (measure_ne_top _ _)).mp (h a b hab.le))
  rw [← this]
  exact Measure.le_add_right le_rfl

/-- If the increments of `μ` inside `(r₁, r₂]` are dominated by the integral of `H`, then
`μ` restricted there is absolutely continuous. -/
theorem ac_of_dominated {μ : Measure ℝ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {H : ℝ → ℝ}
    (hH0 : ∀ s, 0 ≤ H s) (hH : IntervalIntegrable H volume r₁ r₂)
    (hdom : ∀ u v, r₁ ≤ u → u ≤ v → v ≤ r₂ →
      μ (Ioc u v) ≤ ENNReal.ofReal (∫ s in u..v, H s)) :
    μ.restrict (Ioc r₁ r₂) ≪ volume := by
  have hHi : IntegrableOn H (Ioc r₁ r₂) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp hH
  set ν := (volume.restrict (Ioc r₁ r₂)).withDensity fun s => ENNReal.ofReal (H s) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hHi.2
  have : IsFiniteMeasure (μ.restrict (Ioc r₁ r₂)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdom r₁ r₂ le_rfl hr le_rfl))
  refine (Measure.absolutelyContinuous_of_le (measure_le_of_Ioc (ν := ν) fun a b hab => ?_)).trans
    ((withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict)
  set u := max a r₁
  set v := min b r₂
  have hset : Ioc a b ∩ Ioc r₁ r₂ = Ioc u v := Ioc_inter_Ioc
  rw [Measure.restrict_apply measurableSet_Ioc, hν, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, hset]
  rcases le_or_gt u v with huv | huv
  · have hu : r₁ ≤ u := le_max_right _ _
    have hv : v ≤ r₂ := min_le_right _ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hHi.mono_set (Ioc_subset_Ioc hu hv))
      (Eventually.of_forall hH0), ← intervalIntegral.integral_of_le huv]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdom u v hu huv hv)
  · rw [Ioc_eq_empty_of_le huv.le]; simp

end WaveKinetic.Laws
end

section
/-! ## Structure of nonzero profiles: absolute continuity and condensate. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame

section
variable {ρ : ℝ} {Φ : Measure ℝ}

theorem Ioc_eq_sub (hΦ : IsRadon Φ) {u v : ℝ} (huv : u ≤ v) :
    Φ (Ioc u v) = ENNReal.ofReal (N Φ v - N Φ u) := by
  rw [N, N, ← Iic_eq hΦ, ← Iic_eq hΦ, ← Iic_union_Ioc_eq_Iic huv,
    measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    ENNReal.toReal_add (hΦ.2 u) (ne_top_of_sub hΦ Ioc_subset_Iic_self), add_sub_cancel_left,
    ENNReal.ofReal_toReal (ne_top_of_sub hΦ Ioc_subset_Iic_self)]

theorem ac_Ioc (hDom : DomC) (hρ : Adm ρ) (hX : InX ρ Φ)
    (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    Φ.restrict (Ioc r₁ r₂) ≪ volume := by
  have hΦ := hX.1
  have hβ := beta_pos hρ
  obtain ⟨k, hk0, hk, hdom⟩ := hDom ρ hρ Φ hX r₁ r₂ hr₁ hr
  have h2ρ : 0 ≤ 2 - ρ := by linarith [hρ.2]
  set c := (2 - ρ) * N Φ r₂ / r₁ with hc
  have hc0 : 0 ≤ c := by have := N_nonneg Φ r₂; positivity
  set d := 1 / (beta ρ * r₁) with hd
  have hd0 : 0 ≤ d := by positivity
  refine ac_of_dominated hr.le (H := fun s => c + d * k s) (fun s => by have := hk0 s; positivity)
    (intervalIntegrable_const.add (hk.const_mul d)) fun u v hu huv hv => ?_
  have hu0 := hr₁.trans_le hu
  have hv0 := hu0.trans_le huv
  have hki := sub_intervalIntegrable hk hu huv hv
  rw [Ioc_eq_sub hΦ huv, intervalIntegral.integral_add intervalIntegrable_const (hki.const_mul d),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  set I := ∫ s in u..v, k s
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg huv fun s _ => hk0 s
  have hQ : ∀ w, 0 < w → w * N Φ w = (2 - ρ) * W Φ w - D Φ w / beta ρ := fun w hw => by
    rw [N_eq_dens hρ hΦ h hw, dens]; field_simp
  have h1 : r₁ * (N Φ v - N Φ u) ≤ v * N Φ v - u * N Φ u := by
    have := N_mono hΦ huv; have := N_nonneg Φ v; nlinarith
  have h2 : W Φ v - W Φ u ≤ (v - u) * N Φ r₂ := by
    refine (W_sub_le hΦ huv).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [N, ← Iic_eq hΦ]
    exact toReal_mono hΦ (fun x hx => (le_of_lt hx).trans hv) le_rfl
  have h3 : D Φ u - D Φ v ≤ I := (abs_sub_le_iff.mp (hdom u v hu huv hv)).2
  have h4 : (v - u) * c + d * I = ((2 - ρ) * ((v - u) * N Φ r₂) + I / beta ρ) / r₁ := by
    rw [hc, hd]; field_simp
  rw [h4, le_div_iff₀' hr₁]
  rw [hQ v hv0, hQ u hu0] at h1
  have h5 := mul_le_mul_of_nonneg_left h2 h2ρ
  have h6 := div_le_div_of_nonneg_right h3 hβ.le
  rw [sub_div] at h6
  linarith

theorem ac_Ioi (hDom : DomC) (hρ : Adm ρ) (hX : InX ρ Φ)
    (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ)) : Φ.restrict (Ioi 0) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.restrict_apply hs]
  have hcov : s ∩ Ioi 0 ⊆ ⋃ n : ℕ, s ∩ Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2) := by
    rintro x ⟨hxs, hx : 0 < x⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max x (1 / x))
    refine mem_iUnion.mpr ⟨n, hxs, ?_, by linarith [le_max_left x (1 / x)]⟩
    rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hx]
    linarith [le_max_right x (1 / x)]
  refine measure_mono_null hcov (measure_iUnion_null fun n => ?_)
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; simp
  have := ac_Ioc hDom hρ hX h (r₁ := 1 / ((n : ℝ) + 1)) (r₂ := (n : ℝ) + 2) (by positivity)
    (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) h0
  rwa [Measure.restrict_apply hs] at this

/-- Bound on the mass in `(0, R)` from a geometric bound on shells. -/
theorem Ioo_le_of_shells (hΦ : IsRadon Φ) {R B θ : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) (hs : ∀ j : ℕ, shell Φ (R * (4 / 5) ^ (j + 1)) ≤ B * θ ^ j) :
    (Φ (Ioo 0 R)).toReal ≤ B / (1 - θ) := by
  have hθ' : 0 < 1 - θ := by linarith
  set r : ℕ → ℝ := fun j => R * (4 / 5) ^ (j + 1)
  have hcov : Ioo 0 R ⊆ ⋃ j : ℕ, Ico (r j) (5 * r j / 4) := by
    rintro x ⟨hx, hxR⟩
    classical
    have hex : ∃ j : ℕ, r j ≤ x := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx hR) (by norm_num : (4 / 5 : ℝ) < 1)
      refine ⟨n, ?_⟩
      rw [lt_div_iff₀' hR] at hn
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        n.le_succ) hR.le).trans hn.le
    refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases hj : Nat.find hex with _ | j
    · simp only [r]; linarith
    · have := not_le.mp (Nat.find_min hex (m := j) (by omega))
      have e : 5 * r (j + 1) / 4 = r j := by simp only [r]; ring
      rwa [e]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hsum := (hasSum_geometric_of_lt_one hθ0 hθ).mul_left B
  rw [div_eq_mul_inv, ← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    hsum.summable]
  refine (measure_mono hcov).trans ((measure_iUnion_le _).trans (_root_.tsum_le_tsum fun j => ?_))
  rw [← ENNReal.ofReal_toReal (ne_top_of_sub hΦ (s := Ico (r j) (5 * r j / 4)) (R := 5 * r j / 4) fun _ hx => le_of_lt hx.2)]
  exact ENNReal.ofReal_le_ofReal (hs j)

theorem atom_pos (hU : UpperC) (hL : LowerC) (hρ : Adm ρ) (hX : InX ρ Φ)
    (hD : ∀ r, 0 < r → 0 ≤ D Φ r) (h : RampSol ρ (Ioi 0) (selfSimilar ρ Φ)) (hne : Φ ≠ 0) :
    0 < Φ {0} := by
  have hΦ := hX.1
  obtain ⟨A, hA, hamp⟩ := exists_amp_lower hU hρ hΦ hD h hne
  have hγ : 0 < gamma ρ := mul_pos (by linarith [hρ.2]) (beta_pos hρ)
  have hPlow : ∀ r, 0 < r → A * r ^ (1 - ρ) ≤ P Φ r := fun r hr => by
    rw [P, le_div_iff₀ hr, mul_assoc, mul_comm (r ^ _), mul_rpow' hr, ← amp_mul (ρ := ρ) Φ hr]
    gcongr; exact hamp r hr
  set K := √(10 * gamma ρ / A) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hshell : ∀ r R, 0 < r → r ≤ R → shell Φ r ≤ K * √(P Φ R) * r ^ (ρ / 2) := by
    intro r R hr hrR
    have hr4 : 0 < r / 4 := by positivity
    have hPR : 0 ≤ P Φ R := div_nonneg (W_nonneg _ _) (hr.le.trans hrR)
    have h1 := (hL ρ hρ Φ hX r hr).trans (D_le_gamma hρ hΦ h hr)
    have h2 : A * (r ^ (1 - ρ) / 4) ≤ N Φ (r / 4) :=
      ((mul_le_mul_of_nonneg_left (quarter_rpow (by linarith [hρ.1]) hr) hA.le).trans
        (hPlow _ hr4)).trans (P_le_N hΦ hr4)
    have h3 : W Φ r ≤ r * P Φ R := by
      rw [← div_le_iff₀' hr]; exact P_mono hΦ hr hrR
    have h4 : 2 / 5 * (A * (r ^ (1 - ρ) / 4)) * shell Φ r ^ 2 ≤ gamma ρ * (r * P Φ R) := by
      refine le_trans ?_ (h1.trans (by gcongr)); gcongr
    have hprod : r ^ ρ * r ^ (1 - ρ) = r := by rw [rpow_comb hr _ _ (e := 1) (by ring), Real.rpow_one]
    refine (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hPR, sq_rpow_half hr]
    have hp : 0 < A * r ^ (1 - ρ) := by positivity
    refine le_of_mul_le_mul_left ?_ hp
    calc A * r ^ (1 - ρ) * shell Φ r ^ 2 ≤ 10 * (gamma ρ * (r * P Φ R)) := by linarith
      _ = 10 * (gamma ρ * ((r ^ ρ * r ^ (1 - ρ)) * P Φ R)) := by rw [hprod]
      _ = _ := by field_simp
  set θ := (4 / 5 : ℝ) ^ (ρ / 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith [hρ.1])
  have hθ' : 0 < 1 - θ := by linarith
  set K' := K / (1 - θ) + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  obtain ⟨η, hη, -, hηe⟩ := exists_small (e := 2 * ρ - 1) (ε := A / (2 * K' ^ 2))
    (by linarith [hρ.1]) (by positivity)
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  set R := η
  have hPR : 0 < P Φ R := lt_of_lt_of_le (by positivity) (hPlow R hη)
  have hmass := Ioo_le_of_shells hΦ hη (B := K * √(P Φ R) * R ^ (ρ / 2)) (by positivity) hθ0.le
    hθ1 fun j => by
      have hr : 0 < R * (4 / 5) ^ (j + 1) := by positivity
      have hle : R * (4 / 5) ^ (j + 1) ≤ R :=
        mul_le_of_le_one_right hη.le (pow_le_one₀ (by norm_num) (by norm_num))
      refine (hshell _ R hr hle).trans ?_
      rw [Real.mul_rpow hη.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_comm ((j + 1 : ℕ) : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast, ← hθ,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0.le hθ1.le j.le_succ)
        (by positivity)
  have hP2 : P Φ R ≤ (Φ (Ioo 0 R)).toReal := by
    refine (P_le_Iio hΦ hη).trans (ENNReal.toReal_mono (ne_top_of_sub hΦ (R := R) fun _ hx => le_of_lt hx.2) ?_)
    rw [Iio_eq hΦ]
    calc Φ (Ico 0 R) ≤ Φ ({0} ∪ Ioo 0 R) := measure_mono fun x hx => by
          rcases hx.1.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr ⟨h, hx.2⟩
      _ ≤ Φ {0} + Φ (Ioo 0 R) := measure_union_le _ _
      _ = _ := by rw [h0, zero_add]
  have h5 : √(P Φ R) ≤ K' * R ^ (ρ / 2) := by
    have hs := Real.sqrt_pos.mpr hPR
    refine le_of_mul_le_mul_left ?_ hs
    rw [Real.mul_self_sqrt hPR.le]
    calc P Φ R ≤ _ := hP2.trans hmass
      _ = √(P Φ R) * (K / (1 - θ) * R ^ (ρ / 2)) := by ring
      _ ≤ _ := by gcongr; linarith
  have h6 : P Φ R ≤ K' ^ 2 * R ^ ρ := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
    rwa [Real.sq_sqrt hPR.le, mul_pow, sq_rpow_half hη] at this
  have h7 := (hPlow R hη).trans h6
  rw [rpow_comb hη (2 * ρ - 1) (1 - ρ) (e := ρ) (by ring) |>.symm] at h7
  have h8 : A ≤ K' ^ 2 * R ^ (2 * ρ - 1) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hη (1 - ρ))
    linarith
  rw [le_div_iff₀ (by positivity)] at hηe
  linarith

end

theorem structC (hU : UpperC) (hF : FinC) (hL : LowerC) (hDom : DomC) : StructC :=
  fun ρ hρ Φ hX h hne => ⟨ac_Ioi hDom hρ hX h,
    atom_pos hU hL hρ hX (fun r hr => ((hF ρ hρ Φ hX).1 r hr).2) h hne⟩

end WaveKinetic.Laws
end

end
