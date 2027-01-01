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

public import WidomContinuum.Distortion
public import WidomContinuum.Weight

/-!
# Growth of the Green function and mass

Lemmas 3, 4 and 8 for a connected lemniscate, with a discretized harmonic measure on a low
level line in place of the equilibrium measure.
-/

@[expose] public section

section

/-! # Growth of the Green function (Lemma 3)

Walking outward along a ray of the exterior map from height `u` to height `2u` multiplies the
distance to any point of `L` by a bounded factor. -/

open Set Metric Filter
open scoped Real

namespace WidomContinuum.Proof.Geom

open WidomContinuum.Proof.Core (Setting wpt prodNorm green lemniscate)

noncomputable section

variable (E : Setting)

lemma N_real_pos : (0 : ℝ) < E.N := by exact_mod_cast E.N_pos

lemma prodNorm_nonneg (z : ℂ) : 0 ≤ prodNorm E.x z :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

lemma continuous_prodNorm' : Continuous (prodNorm E.x) := by
  unfold prodNorm; fun_prop

lemma continuous_G : Continuous E.G :=
  (Continuous.log ((continuous_prodNorm' E).max continuous_const)
    fun _ => (lt_max_of_lt_right one_pos).ne').div_const _

lemma G_nonneg (z : ℂ) : 0 ≤ E.G z :=
  div_nonneg (Real.log_nonneg (le_max_right _ _)) (N_real_pos E).le

lemma G_of_mem {z : ℂ} (hz : z ∈ E.L) : E.G z = 0 := by
  have : prodNorm E.x z ≤ 1 := hz
  simp [Setting.G, green, max_eq_right this]

lemma prodNorm_psi {w : ℂ} (hw : w ∈ ext) : prodNorm E.x (E.ψ w) = ‖w‖ ^ E.N := by
  rw [prodNorm, ← norm_prod, E.eval w hw, norm_pow]

lemma G_psi {w : ℂ} (hw : w ∈ ext) : E.G (E.ψ w) = Real.log ‖w‖ := by
  have h1 : 1 ≤ ‖w‖ ^ E.N := one_le_pow₀ (le_of_lt hw)
  rw [Setting.G, green, prodNorm_psi E hw, max_eq_left h1, Real.log_pow,
    mul_div_cancel_left₀ _ (N_real_pos E).ne']

lemma G_pt {u : ℝ} (hu : 0 < u) (θ : ℝ) : E.G (E.pt u θ) = u := by
  rw [Setting.pt, G_psi E (Ker.wpt_mem hu θ), Ker.norm_wpt, Real.log_exp]

lemma exists_w {z : ℂ} (hz : z ∉ E.L) : ∃ w ∈ ext, E.ψ w = z := by
  have : z ∈ E.ψ '' ext := by
    change z ∈ E.ψ '' WidomContinuum.Proof.Core.ext
    rw [E.image]; exact hz
  exact this

lemma exists_pt {z : ℂ} (hz : 0 < E.G z) : ∃ θ, E.pt (E.G z) θ = z := by
  have hzL : z ∉ E.L := fun h => by rw [G_of_mem E h] at hz; exact lt_irrefl _ hz
  obtain ⟨w, hw, rfl⟩ := exists_w E hzL
  refine ⟨w.arg, ?_⟩
  have hw0 : 0 < ‖w‖ := one_pos.trans hw
  rw [Setting.pt, G_psi E hw, wpt, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hw0,
    Complex.norm_mul_exp_arg_mul_I]

lemma G_pos_of_notMem {z : ℂ} (hz : z ∉ E.L) : 0 < E.G z := by
  obtain ⟨w, hw, rfl⟩ := exists_w E hz
  rw [G_psi E hw]; exact Real.log_pos hw

/-- A priori bound near `L`. -/
lemma G_le_two {x z : ℂ} (hx : x ∈ E.L) (hz : ‖z - x‖ ≤ 1) : E.G z ≤ 2 := by
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = (1 + 1) by norm_num, Real.exp_add]; nlinarith
  have hp : prodNorm E.x z ≤ Real.exp 2 ^ E.N := by
    calc prodNorm E.x z ≤ ∏ _i : Fin E.N, Real.exp 2 :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
            linarith [norm_sub_le_norm_sub_add_norm_sub z x (E.x i),
              Ker.diam_le E (Ker.root_mem E i) hx]
      _ = _ := by simp
  rw [Setting.G, green, div_le_iff₀ (N_real_pos E), Real.log_le_iff_le_exp (by positivity),
    mul_comm, Real.exp_nat_mul]
  exact max_le hp (one_le_pow₀ (by linarith))

/-! ### The maximum of `G` on a disc -/

/-- `S(x, r) = max_{‖z - x‖ ≤ r} G z`. -/
def supG (x : ℂ) (r : ℝ) : ℝ := sSup (E.G '' closedBall x r)

lemma bdd_G (x : ℂ) (r : ℝ) : BddAbove (E.G '' closedBall x r) :=
  ((isCompact_closedBall x r).image (continuous_G E)).bddAbove

lemma le_supG {x z : ℂ} {r : ℝ} (hz : ‖z - x‖ ≤ r) : E.G z ≤ supG E x r :=
  le_csSup (bdd_G E x r) ⟨z, by rwa [mem_closedBall, dist_eq_norm], rfl⟩

lemma exists_supG (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z, ‖z - x‖ ≤ r ∧ E.G z = supG E x r := by
  obtain ⟨z, hz, h⟩ := ((isCompact_closedBall x r).image (continuous_G E)).sSup_mem
    ((nonempty_closedBall.2 hr).image _)
  exact ⟨z, by rwa [mem_closedBall, dist_eq_norm] at hz, h⟩

lemma supG_nonneg (x : ℂ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ supG E x r :=
  (G_nonneg E x).trans (le_supG E (by simpa using hr))

lemma supG_mono (x : ℂ) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) : supG E x r ≤ supG E x t := by
  obtain ⟨z, hz, h⟩ := exists_supG E x hr
  rw [← h]; exact le_supG E (hz.trans hrt)

/-! ### Doubling along a ray -/

lemma hasDerivAt_ray {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => E.pt t θ) (deriv E.ψ (wpt u θ) * wpt u θ) u := by
  have h1 : HasDerivAt (fun t : ℂ => Complex.exp (t + θ * Complex.I)) (wpt u θ) u :=
    ((hasDerivAt_id' (u : ℂ)).add_const _).cexp.congr_deriv (mul_one _)
  have h2 := (E.holo.differentiableAt (isOpen_ext.mem_nhds (Ker.wpt_mem hu θ))).hasDerivAt
  exact (h2.comp (u : ℂ) h1).comp_ofReal

lemma exp_le_gap {u u₀ : ℝ} (h0 : 0 < u₀) (h2 : u₀ ≤ 2) (hu : u₀ ≤ u) :
    u₀ * Real.exp u ≤ 3 * (Real.exp u - 1) := by
  have h := Real.add_one_le_exp u
  have h5 : 0 ≤ Real.exp u - 1 := by linarith
  have h4 : u * Real.exp u ≤ (1 + u) * (Real.exp u - 1) := by nlinarith
  have h6 : u₀ * (1 + u) ≤ 3 * u := by nlinarith
  have h7 := mul_le_mul_of_nonneg_right h6 h5
  have h8 := mul_le_mul_of_nonneg_left h4 h0.le
  have hu0 : 0 < u := h0.trans_le hu
  refine le_of_mul_le_mul_left ?_ hu0
  nlinarith

lemma exp_twelve_le : Real.exp 12 ≤ 2 ^ 20 := by
  have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 12 ≤ (3 : ℝ) ^ 12 :=
        pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ _ := by norm_num

/-- Doubling the height along a ray. -/
lemma ray_double {x : ℂ} (hx : x ∈ E.L) {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) (θ : ℝ) :
    ‖E.pt (2 * u) θ - x‖ ≤ 2 ^ 20 * ‖E.pt u θ - x‖ := by
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => E.pt t θ - x)
    (f' := fun t => deriv E.ψ (wpt t θ) * wpt t θ) (δ := ‖E.pt u θ - x‖) (K := 12 / u) (ε := 0)
    (a := u) (b := 2 * u)
    (fun t ht => ((hasDerivAt_ray E (hu.trans_le ht.1) θ).sub_const x).continuousAt.continuousWithinAt)
    (fun t ht => ((hasDerivAt_ray E (hu.trans_le ht.1) θ).sub_const x).hasDerivWithinAt)
    le_rfl (fun t ht => ?_) (2 * u) ⟨by linarith, le_rfl⟩
  · rw [gronwallBound_of_K_ne_0 (by positivity)] at hg
    simp only [zero_div, zero_mul, add_zero] at hg
    rw [show 12 / u * (2 * u - u) = 12 by field_simp; ring] at hg
    calc _ ≤ _ := hg
      _ ≤ ‖E.pt u θ - x‖ * 2 ^ 20 := by gcongr; exact exp_twelve_le
      _ = _ := mul_comm _ _
  · have ht0 : 0 < t := hu.trans_le ht.1
    have h1 := (Ker.extMap E).le_dist (w := wpt t θ) (Ker.wpt_mem ht0 θ)
    have h2 : infDist (E.ψ (wpt t θ)) E.L ≤ ‖E.pt t θ - x‖ := Ker.dist_le_norm E t θ hx
    rw [Ker.norm_wpt] at h1
    rw [norm_mul, Ker.norm_wpt, add_zero, div_mul_eq_mul_div, le_div_iff₀ hu]
    have h3 := mul_le_mul_of_nonneg_right (exp_le_gap hu hu2 ht.1)
      (norm_nonneg (deriv E.ψ (wpt t θ)))
    nlinarith

/-- **Lemma 3**, one doubling. -/
lemma two_mul_supG_le {x : ℂ} (hx : x ∈ E.L) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * supG E x r ≤ supG E x (2 ^ 20 * r) := by
  obtain ⟨z, hz, h⟩ := exists_supG E x hr
  rw [← h]
  rcases (G_nonneg E z).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact supG_nonneg E x (by positivity)
  obtain ⟨θ, hθ⟩ := exists_pt E h0
  have h1 := ray_double E hx h0 (G_le_two E hx (hz.trans hr1)) θ
  rw [hθ] at h1
  have := le_supG E (r := 2 ^ 20 * r) (h1.trans (by gcongr))
  rwa [G_pt E (by positivity)] at this

/-- **Lemma 3**, `n` doublings. -/
lemma pow_mul_supG_le {x : ℂ} (hx : x ∈ E.L) {r : ℝ} (hr : 0 ≤ r) (n : ℕ)
    (hn : (2 ^ 20) ^ n * r ≤ 1) : 2 ^ n * supG E x r ≤ supG E x ((2 ^ 20) ^ n * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : (2 ^ 20 : ℝ) ^ n * r ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) n.le_succ) hr) hn
    have h1 := two_mul_supG_le E hx (r := (2 ^ 20) ^ n * r) (by positivity) hle
    have h2 := ih hle
    rw [show (2 ^ 20 : ℝ) ^ (n + 1) * r = 2 ^ 20 * ((2 ^ 20) ^ n * r) by ring, pow_succ]
    linarith

end
end WidomContinuum.Proof.Geom

end

section

/-! # The potential of harmonic measure on a level line

The image of normalized arc length on the level line `{G = ε}` has logarithmic potential
`max (G z) ε`. Its circular means are computed by Fubini's theorem. -/

open Set Metric Filter MeasureTheory Real
open scoped Real

namespace WidomContinuum.Proof.Geom

open WidomContinuum.Proof.Core (Setting wpt prodNorm green lemniscate)

noncomputable section

/-- Mean over one period. -/
def avg (f : ℝ → ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ

lemma avg_eq (f : ℂ → ℝ) (c : ℂ) (r : ℝ) :
    circleAverage f c r = avg fun θ => f (circleMap c r θ) := rfl

lemma int_of_cont {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 (2 * π) :=
  hf.intervalIntegrable _ _

lemma avg_const (a : ℝ) : avg (fun _ => a) = a := by
  rw [avg, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

lemma avg_mono {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (2 * π))
    (hg : IntervalIntegrable g volume 0 (2 * π)) (h : ∀ θ, f θ ≤ g θ) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono two_pi_pos.le hf hg h)
    (by positivity)

lemma avg_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (2 * π))
    (hg : IntervalIntegrable g volume 0 (2 * π)) :
    avg (fun θ => f θ + g θ) = avg f + avg g := by
  rw [avg, avg, avg, intervalIntegral.integral_add hf hg, mul_add]

lemma avg_mul (a : ℝ) (f : ℝ → ℝ) : avg (fun θ => a * f θ) = a * avg f := by
  rw [avg, avg, intervalIntegral.integral_const_mul]; ring

lemma avg_congr_ae {f g : ℝ → ℝ} {c a : ℂ} {r : ℝ} (hr : r ≠ 0)
    (h : ∀ θ, circleMap c r θ ≠ a → f θ = g θ) : avg f = avg g := by
  unfold avg
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [((countable_singleton a).preimage_circleMap c hr).ae_notMem volume] with θ hθ _
  exact h θ hθ

lemma log_add_posLog {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    log r + posLog (r⁻¹ * d) = log (max r d) := by
  rw [posLog_eq_log_max_one (by positivity), ← log_mul hr.ne' (by positivity),
    mul_max_of_nonneg _ _ hr.le, mul_one, mul_inv_cancel_left₀ hr.ne']

lemma avg_log_norm_sub (c a : ℂ) {r : ℝ} (hr : 0 < r) :
    avg (fun θ => log ‖circleMap c r θ - a‖) = log (max r ‖c - a‖) := by
  rw [← avg_eq (fun z => log ‖z - a‖), circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
    hr.ne', log_add_posLog hr (norm_nonneg _)]

lemma int_log_norm_sub (c a : ℂ) (r : ℝ) :
    IntervalIntegrable (fun θ => log ‖circleMap c r θ - a‖) volume 0 (2 * π) :=
  circleIntegrable_log_norm_sub_const r

lemma continuous_log_max {γ : ℝ → ℂ} (hγ : Continuous γ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous fun θ => log (max r ‖c - γ θ‖) :=
  Continuous.log (by fun_prop) fun _ => (lt_max_of_lt_left hr).ne'

/-! ### Fubini -/

/-- Fubini for the logarithmic potential of a continuous closed curve. -/
lemma avg_swap {γ : ℝ → ℂ} (hγ : Continuous γ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    avg (fun α => avg fun θ => log ‖circleMap c r α - γ θ‖) =
      avg fun θ => log (max r ‖c - γ θ‖) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    (f := fun θ => c - γ θ) (by fun_prop)
  set K := max (B + r) 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  let F : ℝ → ℝ → ℝ := fun θ α => log ‖circleMap c r α - γ θ‖
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hmeas : Measurable fun p : ℝ × ℝ => F p.1 p.2 := by
    simp only [F]; fun_prop
  have hslice : ∀ θ, Integrable (F θ) μ := fun θ =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 (int_log_norm_sub c (γ θ) r)
  have hint : Integrable (fun p : ℝ × ℝ => F p.1 p.2) (μ.prod μ) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2
      ⟨Eventually.of_forall hslice, ?_⟩
    refine Integrable.of_bound hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (2 * π * (2 * K - log r)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hle : ∀ α, ‖F θ α‖ ≤ 2 * K - F θ α := fun α => by
      have h1 : ‖circleMap c r α - γ θ‖ ≤ K := by
        have := hB θ (Ioc_subset_Icc_self hθ)
        have h2 := norm_sub_le_norm_sub_add_norm_sub (circleMap c r α) c (γ θ)
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr] at h2
        exact le_max_of_le_left (by linarith)
      have h3 : F θ α ≤ K := by
        simp only [F]
        rcases (norm_nonneg (circleMap c r α - γ θ)).eq_or_lt with h | h
        · rw [← h, log_zero]; exact hK0
        · linarith [log_le_sub_one_of_pos h]
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have h4 : ∫ α, F θ α ∂μ = 2 * π * log (max r ‖c - γ θ‖) := by
      rw [← avg_log_norm_sub c (γ θ) hr, avg, intervalIntegral.integral_of_le two_pi_pos.le,
        mul_inv_cancel_left₀ two_pi_pos.ne']
    have h5 : ∫ α, ‖F θ α‖ ∂μ ≤ ∫ α, 2 * K - F θ α ∂μ :=
      integral_mono (hslice θ).norm ((integrable_const _).sub (hslice θ)) hle
    rw [integral_sub (integrable_const _) (hslice θ), h4] at h5
    have h6 : ∫ _α, 2 * K ∂μ = 2 * π * (2 * K) := by
      simp only [μ]
      rw [← intervalIntegral.integral_of_le two_pi_pos.le, intervalIntegral.integral_const]
      simp
    rw [h6] at h5
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h7 := mul_le_mul_of_nonneg_left (log_le_log hr (le_max_left r ‖c - γ θ‖)) two_pi_pos.le
    linarith
  have hswap : ∫ α in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, F θ α =
      ∫ θ in (0 : ℝ)..2 * π, ∫ α in (0 : ℝ)..2 * π, F θ α := by
    simp only [intervalIntegral.integral_of_le two_pi_pos.le]
    exact (integral_integral_swap (f := F) hint).symm
  simp_rw [← avg_log_norm_sub c _ hr]
  simp only [avg, intervalIntegral.integral_const_mul]
  rw [hswap]

/-! ### Jensen's formula -/

variable (E : Setting)

/-- The level line `{G = ε}`, traversed clockwise. -/
def lev (ε θ : ℝ) : ℂ := E.ψ (circleMap 0 (exp (-ε)) θ)⁻¹

lemma norm_inv_circle (ε θ : ℝ) : ‖(circleMap 0 (exp (-ε)) θ)⁻¹‖ = exp ε := by
  rw [norm_inv, norm_circleMap_zero, abs_of_pos (exp_pos _), exp_neg, inv_inv]

lemma inv_circle_mem {ε : ℝ} (hε : 0 < ε) (θ : ℝ) : (circleMap 0 (exp (-ε)) θ)⁻¹ ∈ ext := by
  change 1 < ‖(circleMap 0 (exp (-ε)) θ)⁻¹‖
  rw [norm_inv_circle]; exact one_lt_exp_iff.2 hε

lemma continuous_lev {ε : ℝ} (hε : 0 < ε) : Continuous (lev E ε) :=
  E.holo.continuousOn.comp_continuous
    ((continuous_circleMap _ _).inv₀ fun θ => by
      rw [← norm_ne_zero_iff, norm_circleMap_zero, abs_of_pos (exp_pos _)]; positivity)
    (inv_circle_mem hε)

lemma G_lev {ε : ℝ} (hε : 0 < ε) (θ : ℝ) : E.G (lev E ε θ) = ε := by
  rw [lev, G_psi E (inv_circle_mem hε θ), norm_inv_circle, log_exp]

lemma deriv_h_sub_ne {w : ℂ} (hw : w ∈ ext) : deriv E.h w⁻¹ - E.ψ w ≠ 0 := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
  have hd : HasDerivAt E.h (deriv E.h w⁻¹) w⁻¹ :=
    (E.h_holo.differentiableAt (isOpen_ball.mem_nhds (Ker.inv_mem_ball hw))).hasDerivAt
  have h2 := (hasDerivAt_id' w).mul (hd.comp w (hasDerivAt_inv hw0))
  have h3 : HasDerivAt E.ψ _ w := h2.congr_of_eventuallyEq
    (by filter_upwards [isOpen_ext.mem_nhds hw] with v hv using E.h_eq v hv)
  have hne := Koebe.deriv_ne_zero_of_injOn isOpen_ext E.holo E.inj hw
  rw [h3.deriv] at hne
  intro h
  apply hne
  rw [sub_eq_zero.1 h, E.h_eq w hw]
  simp only [Function.comp]
  field_simp
  ring

/-- **The potential of the level line.** -/
lemma avg_lev {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    avg (fun θ => log ‖z - lev E ε θ‖) = max (E.G z) ε := by
  set ρ := exp (-ε) with hρdef
  have hρ : 0 < ρ := exp_pos _
  have hsub : closedBall (0 : ℂ) |ρ| ⊆ ball 0 1 := by
    rw [abs_of_pos hρ]; exact closedBall_subset_ball (exp_lt_one_iff.2 (by linarith))
  set g : ℂ → ℂ := fun u => E.h u - z * u with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun u hu =>
    (Ker.hasDerivAt_h_sub E hu z).differentiableAt.differentiableWithinAt
  have hga : AnalyticOnNhd ℂ g (closedBall 0 |ρ|) := (hgd.analyticOnNhd isOpen_ball).mono hsub
  have hg0 : g 0 = 1 := by simp [hg, E.h_zero]
  have hlogρ : log ρ = -ε := log_exp _
  suffices key : circleAverage (fun u => log ‖g u‖) 0 ρ = max (E.G z) ε - ε by
    have hgi : IntervalIntegrable (fun θ => log ‖g (circleMap 0 ρ θ)‖) volume 0 (2 * π) :=
      (hga.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    rw [avg_eq] at key
    have : avg (fun θ => log ‖z - lev E ε θ‖) = avg fun θ => ε + log ‖g (circleMap 0 ρ θ)‖ := by
      refine avg_congr_ae (c := 0) (a := (Function.invFunOn E.ψ WidomContinuum.Proof.Core.ext z)⁻¹) hρ.ne' fun θ hθ => ?_
      have hn : ‖circleMap 0 ρ θ‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ]
      have hne : circleMap 0 ρ θ ≠ 0 := norm_pos_iff.1 (hρ.trans_eq hn.symm)
      have hb : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 :=
        hsub (by rw [mem_closedBall_zero_iff, hn, abs_of_pos hρ])
      have hdiff : E.ψ (circleMap 0 ρ θ)⁻¹ - z ≠ 0 := fun h => hθ (by
        rw [← sub_eq_zero.1 h, E.inj.leftInvOn_invFunOn (Ker.inv_mem_ext hne hb), inv_inv])
      simp only [hg]
      rw [Ker.h_sub_eq E hne hb, norm_mul, log_mul (norm_ne_zero_iff.2 hne)
        (norm_ne_zero_iff.2 hdiff), hn, hlogρ, norm_sub_rev]
      change log ‖E.ψ (circleMap 0 ρ θ)⁻¹ - z‖ = _
      ring
    rw [this, avg_add intervalIntegrable_const hgi, avg_const, key]; ring
  by_cases hz : z ∈ E.L
  · rw [hga.circleAverage_log_norm_of_ne_zero fun u hu => Ker.h_sub_ne E (hsub hu) hz, hg0,
      G_of_mem E hz, max_eq_right hε.le]
    simp
  obtain ⟨w, hw, rfl⟩ := exists_w E hz
  have hw1 : 0 < ‖w‖ := one_pos.trans hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 hw1
  set a := w⁻¹ with ha
  have hab : a ∈ ball (0 : ℂ) 1 := Ker.inv_mem_ball hw
  have ha0 : a ≠ 0 := inv_ne_zero hw0
  have hga0 : g a = 0 := by
    simp only [hg]; rw [Ker.h_sub_eq E ha0 hab, ha, inv_inv]; simp
  set f := dslope g a with hf
  have hfac : ∀ u, g u = (u - a) * f u := fun u => (sub_smul_dslope_of_zero hga0 u).symm
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 |ρ|) :=
    (((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hab)).2 hgd).analyticOnNhd
      isOpen_ball).mono hsub
  have hfne : ∀ u ∈ ball (0 : ℂ) 1, f u ≠ 0 := fun u hu h => by
    by_cases hua : u = a
    · subst hua
      rw [hf, dslope_same, (Ker.hasDerivAt_h_sub E hab _).deriv] at h
      exact deriv_h_sub_ne E hw h
    have hgu : g u = 0 := by rw [hfac, h, mul_zero]
    by_cases hu0 : u = 0
    · rw [hu0, hg0] at hgu; exact one_ne_zero hgu
    simp only [hg] at hgu
    rw [Ker.h_sub_eq E hu0 hu] at hgu
    have := E.inj (Ker.inv_mem_ext hu0 hu) hw (sub_eq_zero.1 ((mul_eq_zero.1 hgu).resolve_left hu0))
    exact hua (by rw [ha, ← this, inv_inv])
  have hfi : IntervalIntegrable (fun θ => log ‖f (circleMap 0 ρ θ)‖) volume 0 (2 * π) :=
    (hfa.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hfavg := hfa.circleAverage_log_norm_of_ne_zero fun u hu => hfne u (hsub hu)
  rw [avg_eq] at hfavg ⊢
  rw [avg_congr_ae (c := 0) (a := a) hρ.ne' (g := fun θ => log ‖circleMap 0 ρ θ - a‖ +
    log ‖f (circleMap 0 ρ θ)‖) fun θ hθ => ?_]
  · rw [avg_add (int_log_norm_sub 0 a ρ) hfi, avg_log_norm_sub 0 a hρ, hfavg]
    have hna : ‖a‖ = ‖w‖⁻¹ := norm_inv w
    have hf0 : log ‖f 0‖ = log ‖w‖ := by
      have := congrArg norm (hfac 0)
      rw [hg0, norm_one, norm_mul, zero_sub, norm_neg, hna] at this
      have : ‖f 0‖ = ‖w‖ := by field_simp at this; linarith
      rw [this]
    rw [hf0, zero_sub, norm_neg, hna, G_psi E hw]
    rcases le_total (log ‖w‖) ε with h | h
    · have : ρ ≤ ‖w‖⁻¹ := by
        rw [← log_le_log_iff hρ (inv_pos.2 hw1), hlogρ, log_inv]; linarith
      rw [max_eq_right this, max_eq_right h, log_inv]; ring
    · have : ‖w‖⁻¹ ≤ ρ := by
        rw [← log_le_log_iff (inv_pos.2 hw1) hρ, hlogρ, log_inv]; linarith
      rw [max_eq_left this, max_eq_left h, hlogρ]; ring
  · have hb : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 :=
      hsub (sphere_subset_closedBall (circleMap_mem_sphere' 0 ρ θ))
    rw [hfac, norm_mul, log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hθ))
      (norm_ne_zero_iff.2 (hfne _ hb))]

/-- Circular mean of the potential about `x`. -/
def meanV (ε : ℝ) (x : ℂ) (r : ℝ) : ℝ := avg fun θ => log (max r ‖x - lev E ε θ‖)

lemma meanV_eq {ε : ℝ} (hε : 0 < ε) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    meanV E ε x r = avg fun α => max (E.G (circleMap x r α)) ε := by
  rw [meanV, ← avg_swap (continuous_lev E hε) x hr]
  simp_rw [avg_lev E hε]

end
end WidomContinuum.Proof.Geom

end

section

/-! # Mass of harmonic measure (Lemma 4) -/

open Set Metric Filter MeasureTheory Real
open scoped Real ComplexConjugate

namespace WidomContinuum.Proof.Geom

open WidomContinuum.Proof.Core (Setting wpt prodNorm green lemniscate)

noncomputable section

/-! ### A Harnack bound through the Poisson integral -/

/-- Holomorphic factor without zeros in the disc of radius `R`, with modulus `‖b - a‖` on its
boundary. -/
def fac (R : ℝ) (a b : ℂ) : ℂ :=
  if ‖a‖ < R then ((R : ℂ) ^ 2 - conj a * b) / R else b - a

lemma refl_sq (R : ℝ) (a b : ℂ) :
    ‖(R : ℂ) ^ 2 - conj a * b‖ ^ 2 - (R * ‖b - a‖) ^ 2 = (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖b‖ ^ 2) := by
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma norm_refl {R : ℝ} (hR : 0 < R) (a b : ℂ) :
    ‖((R : ℂ) ^ 2 - conj a * b) / R‖ * R = ‖(R : ℂ) ^ 2 - conj a * b‖ := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_mul_cancel₀ _ hR.ne']

lemma analyticAt_fac (R : ℝ) (a c z : ℂ) : AnalyticAt ℂ (fun z => fac R a (z - c)) z := by
  unfold fac
  split_ifs <;> fun_prop

lemma norm_fac_eq {R : ℝ} (hR : 0 < R) (a : ℂ) {b : ℂ} (hb : ‖b‖ = R) : ‖fac R a b‖ = ‖b - a‖ := by
  unfold fac
  split_ifs
  · have h := refl_sq R a b
    rw [← norm_refl hR, hb] at h
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have hR2 : 0 < R ^ 2 := by positivity
    refine mul_right_cancel₀ hR2.ne' ?_
    linear_combination h
  · rfl

lemma le_norm_fac {R : ℝ} (hR : 0 < R) (a : ℂ) {b : ℂ} (hb : ‖b‖ ≤ R) : ‖b - a‖ ≤ ‖fac R a b‖ := by
  unfold fac
  split_ifs with ha
  · have h := refl_sq R a b
    rw [← norm_refl hR] at h
    have h1 : 0 ≤ (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖b‖ ^ 2) :=
      mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) ha.le 2))
        (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hb 2))
    have h2 : (R * ‖b - a‖) ^ 2 ≤ (‖((R : ℂ) ^ 2 - conj a * b) / R‖ * R) ^ 2 := by linarith
    have h3 := (sq_le_sq₀ (by positivity) (by positivity)).1 h2
    rw [mul_comm] at h3
    exact le_of_mul_le_mul_right h3 hR
  · rfl

lemma fac_ne_zero {R : ℝ} (hR : 0 < R) {a b : ℂ} (ha : ‖a‖ ≠ R) (hb : ‖b‖ ≤ R) :
    fac R a b ≠ 0 := by
  unfold fac
  split_ifs with h
  · rw [← norm_pos_iff]
    rcases hb.lt_or_eq with hb | hb
    · have h1 := refl_sq R a b
      rw [← norm_refl hR] at h1
      have h2 : 0 < (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖b‖ ^ 2) :=
        mul_pos (sub_pos.2 (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero))
          (sub_pos.2 (pow_lt_pow_left₀ hb (norm_nonneg _) two_ne_zero))
      refine (norm_nonneg _).lt_of_ne fun h0 => ?_
      rw [← h0] at h1
      nlinarith [sq_nonneg (R * ‖b - a‖)]
    · have := norm_fac_eq hR a hb
      rw [fac, ite_eq_left h] at this
      rw [this, norm_pos_iff, sub_ne_zero]
      rintro rfl; exact ha hb
  · rw [sub_ne_zero]
    rintro rfl; exact h (lt_of_le_of_ne hb ha)

lemma poisson_bounds {c w z : ℂ} {R : ℝ} (hR : 0 < R) (hw : 2 * ‖w - c‖ ≤ R) (hz : ‖z - c‖ = R) :
    0 ≤ poissonKernel c w z ∧ poissonKernel c w z ≤ 3 := by
  rw [poissonKernel_def, hz]
  set ρ := ‖w - c‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hd : R - ρ ≤ ‖z - c - (w - c)‖ := hz ▸ norm_sub_norm_le _ _
  have hpos : 0 < R - ρ := by linarith
  have hnum : 0 ≤ R ^ 2 - ρ ^ 2 := by nlinarith
  refine ⟨div_nonneg hnum (sq_nonneg _), ?_⟩
  rw [div_le_iff₀ (pow_pos (hpos.trans_le hd) 2)]
  have := pow_le_pow_left₀ hpos.le hd 2
  nlinarith

lemma norm_circleMap_sub (c : ℂ) {R : ℝ} (hR : 0 < R) (θ : ℝ) : ‖circleMap c R θ - c‖ = R := by
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]

variable (E : Setting)

lemma exists_radius (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ R, 2 * r ≤ R ∧ R ≤ 3 * r ∧ ∀ i, ‖E.x i - c‖ ≠ R := by
  obtain ⟨R, hR, hn⟩ := (Icc_infinite (show 2 * r < 3 * r by linarith)).exists_notMem_finite
    (finite_range fun i => ‖E.x i - c‖)
  exact ⟨R, hR.1, hR.2, fun i h => hn ⟨i, h⟩⟩

/-- The value of `G` inside a disc is controlled by its mean on the boundary. -/
lemma G_le_avg {c w : ℂ} {R : ℝ} (hR : 0 < R) (hw : 2 * ‖w - c‖ ≤ R)
    (hfree : ∀ i, ‖E.x i - c‖ ≠ R) :
    E.G w ≤ 3 * avg fun θ => E.G (circleMap c R θ) := by
  have hGc : Continuous fun θ => E.G (circleMap c R θ) := (continuous_G E).comp (by fun_prop)
  rcases (G_nonneg E w).eq_or_lt with h0 | h0
  · rw [← h0]
    have := avg_mono intervalIntegrable_const (int_of_cont hGc) fun θ => G_nonneg E _
    rw [avg_const] at this; linarith
  have hwL : w ∉ E.L := fun h => by rw [G_of_mem E h] at h0; linarith
  have hp1 : 1 < prodNorm E.x w := not_le.1 hwL
  let Q : ℂ → ℂ := fun z => ∏ i, fac R (E.x i - c) (z - c)
  have hQne : ∀ z, ‖z - c‖ ≤ R → Q z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.2 fun i _ => fac_ne_zero hR (hfree i) hz
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z => log ‖Q z‖) (closedBall c R) :=
    fun z hz => AnalyticAt.harmonicAt_log_norm
      (Finset.analyticAt_fun_prod _ fun i _ => analyticAt_fac R _ c z)
      (hQne z (by rwa [mem_closedBall, dist_eq_norm] at hz))
  have hwR : ‖w - c‖ < R := by linarith
  have hP := hharm.circleAverage_poissonKernel_smul (w := w)
    (by rwa [mem_ball, dist_eq_norm])
  rw [avg_eq] at hP
  have hQw : prodNorm E.x w ≤ ‖Q w‖ := by
    simp only [Q, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    simpa using le_norm_fac hR (E.x i - c) hwR.le
  have hGw : E.N * E.G w = log (prodNorm E.x w) := by
    rw [Setting.G, green, max_eq_left hp1.le, mul_div_cancel₀ _ (N_real_pos E).ne']
  have hQc : Continuous fun θ => log ‖Q (circleMap c R θ)‖ := by
    have : (fun θ => log ‖Q (circleMap c R θ)‖) = fun θ => log (prodNorm E.x (circleMap c R θ)) := by
      funext θ
      simp only [Q, norm_prod, prodNorm, norm_fac_eq hR _ (norm_circleMap_sub c hR θ),
        sub_sub_sub_cancel_right]
    rw [this]
    refine Continuous.log ((continuous_prodNorm' E).comp (by fun_prop)) fun θ => ?_
    exact Finset.prod_ne_zero_iff.2 fun i _ h => hfree i (by
      rw [← sub_eq_zero.1 (norm_eq_zero.1 h), norm_circleMap_sub c hR])
  have hKc : Continuous fun θ => poissonKernel c w (circleMap c R θ) := by
    simp only [poissonKernel_def]
    have hc := continuous_circleMap c R
    refine Continuous.div (f := fun θ => ‖circleMap c R θ - c‖ ^ 2 - ‖w - c‖ ^ 2)
      (g := fun θ => ‖circleMap c R θ - c - (w - c)‖ ^ 2) (by fun_prop) (by fun_prop) fun θ => ?_
    refine pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => ?_))
    have := norm_circleMap_sub c hR θ
    rw [h] at this; linarith
  have hbd := avg_mono (f := fun θ => (poissonKernel c w • fun z => log ‖Q z‖) (circleMap c R θ))
    (g := fun θ => (3 * E.N) * E.G (circleMap c R θ)) (int_of_cont (hKc.mul hQc))
    (int_of_cont (continuous_const.mul hGc)) fun θ => ?_
  · rw [hP, avg_mul] at hbd
    have := log_le_log (one_pos.trans hp1) hQw
    refine le_of_mul_le_mul_left ?_ (N_real_pos E)
    linarith
  · obtain ⟨k0, k3⟩ := poisson_bounds hR hw (norm_circleMap_sub c hR θ)
    have hQ : ‖Q (circleMap c R θ)‖ = prodNorm E.x (circleMap c R θ) := by
      simp only [Q, norm_prod, prodNorm, norm_fac_eq hR _ (norm_circleMap_sub c hR θ),
        sub_sub_sub_cancel_right]
    have hpos : 0 < ‖Q (circleMap c R θ)‖ :=
      norm_pos_iff.2 (hQne _ (norm_circleMap_sub c hR θ).le)
    have hle : log ‖Q (circleMap c R θ)‖ ≤ E.N * E.G (circleMap c R θ) := by
      rw [Setting.G, green, mul_div_cancel₀ _ (N_real_pos E).ne', ← hQ]
      exact log_le_log hpos (le_max_left _ _)
    have hG0 : 0 ≤ E.N * E.G (circleMap c R θ) := mul_nonneg (N_real_pos E).le (G_nonneg E _)
    simp only [Pi.smul_apply', smul_eq_mul]
    calc _ ≤ poissonKernel c w (circleMap c R θ) * (E.N * E.G (circleMap c R θ)) :=
          mul_le_mul_of_nonneg_left hle k0
      _ ≤ 3 * (E.N * E.G (circleMap c R θ)) := mul_le_mul_of_nonneg_right k3 hG0
      _ = _ := by ring

/-! ### The smoothed mass -/

/-- The kernel of `smooth`. -/
def kp (r d : ℝ) : ℝ := 1 / (1 + d / r) ^ 6

lemma kp_nonneg {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) : 0 ≤ kp r d := by unfold kp; positivity

lemma continuous_kp {γ : ℝ → ℂ} (hγ : Continuous γ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous fun θ => kp r ‖x - γ θ‖ :=
  continuous_const.div (g := fun θ => (1 + ‖x - γ θ‖ / r) ^ 6) (by fun_prop) fun _ => by positivity

lemma log_two_pow_le (n : ℕ) : log ((2 : ℝ) ^ n) ≤ n := by
  rw [log_pow]
  have := log_le_sub_one_of_pos (two_pos (α := ℝ))
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma diff_le_kp {r t R d : ℝ} (n : ℕ) (hr : 0 < r) (ht : 0 < t) (htR : t ≤ R)
    (hRn : R ≤ 2 ^ n * t) (hRr : R ≤ 3 * r) (hd : 0 ≤ d) :
    log (max R d) ≤ log (max t d) + (n * 4 ^ 6) * kp r d := by
  have hR : 0 < R := ht.trans_le htR
  have hk := kp_nonneg hr hd
  rcases le_total R d with h | h
  · rw [max_eq_right h, max_eq_right (htR.trans h)]
    have : 0 ≤ (n : ℝ) * 4 ^ 6 * kp r d := by positivity
    linarith
  · rw [max_eq_left h]
    have h1 : log R ≤ log (max t d) + n := by
      have := log_le_log hR (show R ≤ 2 ^ n * max t d from
        hRn.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
      rw [log_mul (by positivity) (lt_max_of_lt_left ht).ne'] at this
      linarith [log_two_pow_le n]
    have h2 : 1 ≤ 4 ^ 6 * kp r d := by
      rw [kp, mul_one_div, le_div_iff₀ (by positivity), one_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ 6
      have : d / r ≤ 3 := by rw [div_le_iff₀ hr]; linarith
      linarith
    have := mul_le_mul_of_nonneg_left h2 n.cast_nonneg
    linarith

/-- Smoothed mass of harmonic measure on the level line `{G = ε}`. -/
def mass (ε : ℝ) (x : ℂ) (r : ℝ) : ℝ := avg fun θ => kp r ‖x - lev E ε θ‖

/-- **Lemma 4.** -/
lemma supG_le_mass {ε : ℝ} (hε : 0 < ε) {x : ℂ} (hx : x ∈ E.L) {t : ℝ} (ht : 0 < t)
    (hr1 : (2 ^ 20) ^ 3 * t ≤ 1) (hT : 8 * ε ≤ supG E x ((2 ^ 20) ^ 3 * t)) :
    supG E x ((2 ^ 20) ^ 3 * t) ≤ 8 * (62 * 4 ^ 6) * mass E ε x ((2 ^ 20) ^ 3 * t) := by
  set r := (2 ^ 20 : ℝ) ^ 3 * t with hrdef
  have hr : 0 < r := by positivity
  have hgrow := pow_mul_supG_le E hx ht.le 3 hr1
  rw [← hrdef] at hgrow
  obtain ⟨w, hw, hwT⟩ := exists_supG E x hr.le
  obtain ⟨R, hR2, hR3, hfree⟩ := exists_radius E x hr
  have hR : 0 < R := by linarith
  have hlev := continuous_lev E hε
  have h1 := G_le_avg E hR (show 2 * ‖w - x‖ ≤ R by linarith) hfree
  have hGc : ∀ q, Continuous fun θ => E.G (circleMap x q θ) := fun q =>
    (continuous_G E).comp (by fun_prop)
  have h2 : (avg fun θ => E.G (circleMap x R θ)) ≤ meanV E ε x R := by
    rw [meanV_eq E hε x hR]
    exact avg_mono (int_of_cont (hGc R)) (int_of_cont ((hGc R).max continuous_const))
      fun _ => le_max_left _ _
  have h3 : meanV E ε x t ≤ supG E x r / 8 := by
    rw [meanV_eq E hε x ht, ← avg_const (supG E x r / 8)]
    refine avg_mono (int_of_cont ((hGc t).max continuous_const)) intervalIntegrable_const
      fun θ => max_le ?_ (by linarith)
    have := le_supG E (norm_circleMap_sub x ht θ).le
    norm_num at hgrow
    linarith
  have htr : t ≤ r := le_mul_of_one_le_left ht.le (by norm_num)
  have h4 : meanV E ε x R ≤ meanV E ε x t + ((62 : ℕ) * 4 ^ 6) * mass E ε x r := by
    rw [mass, meanV, meanV, ← avg_mul, ← avg_add (int_of_cont (continuous_log_max hlev x ht))
      ((int_of_cont (continuous_kp hlev x hr)).const_mul _)]
    refine avg_mono (int_of_cont (continuous_log_max hlev x hR))
      ((int_of_cont (continuous_log_max hlev x ht)).add
        ((int_of_cont (continuous_kp hlev x hr)).const_mul _)) fun θ => ?_
    refine diff_le_kp 62 hr ht (by linarith) ?_ hR3 (norm_nonneg _)
    have : (2 : ℝ) ^ 62 * t = 4 * r := by rw [hrdef]; norm_num; ring
    linarith
  push_cast at h4
  linarith

end
end WidomContinuum.Proof.Geom

end

section

/-! # Discretization and the mass data `GreenC` -/

open Set Metric Filter MeasureTheory Real Finset
open scoped Real

namespace WidomContinuum.Proof.Geom

open WidomContinuum.Proof.Core (Setting wpt prodNorm green lemniscate smooth scale Active MassData GreenC)

noncomputable section

/-! ### Discretization -/

lemma kp_le_mul {r d d' : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hd' : 0 ≤ d') (h : d' ≤ d + r) :
    kp r d ≤ 64 * kp r d' := by
  unfold kp
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (64 : ℝ) = 2 ^ 6 by norm_num, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 6
  have : d' / r ≤ d / r + 1 := by
    rw [div_add_one hr.ne']; exact div_le_div_of_nonneg_right h hr.le
  have : 0 ≤ d / r := by positivity
  linarith

lemma le_kp {r d : ℝ} (hr : 1 ≤ r) (hd : 0 ≤ d) (hd4 : d ≤ 4) : 1 / 5 ^ 6 ≤ kp r d := by
  unfold kp
  refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 6)
  have : d / r ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

lemma smooth_eq {k : ℕ} (v : Fin k → ℂ) (x : ℂ) (r : ℝ) :
    smooth v (fun _ => 1 / k) x r = ∑ i, (1 / k) * kp r ‖x - v i‖ := by
  simp [smooth, kp, div_eq_mul_inv]

/-- An atomic measure on `L` dominating the smoothed mass of a nearby curve. -/
lemma exists_atoms {L : Set ℂ} (hL : IsClosed L) (hne : L.Nonempty) {γ : ℝ → ℂ}
    (hγ : Continuous γ) {η : ℝ} (hη : 0 < η) (hnear : ∀ θ, infDist (γ θ) L ≤ η / 2) :
    ∃ (k : ℕ) (v : Fin k → ℂ), 0 < k ∧ (∀ i, v i ∈ L) ∧
      ∀ (x : ℂ) (r : ℝ), η ≤ r → (avg fun θ => kp r ‖x - γ θ‖) ≤ 64 * smooth v (fun _ => 1 / k) x r := by
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).uniformContinuousOn_of_continuous
      hγ.continuousOn) (η / 2) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * π / δ)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  set h := 2 * π / k with hh
  have hh0 : 0 < h := by positivity
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hk0]; rw [div_lt_iff₀ hδ] at hk; linarith
  have hkh : (k : ℝ) * h = 2 * π := by rw [hh]; field_simp
  choose v hvL hv using fun i : Fin k => hL.exists_infDist_eq_dist hne (γ ((i : ℕ) * h))
  refine ⟨k, v, by exact_mod_cast hk0, hvL, fun x r hr => ?_⟩
  have hr0 : 0 < r := hη.trans_le hr
  have hc := continuous_kp hγ x hr0
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun i : ℕ => (i : ℝ) * h) (n := k) fun i _ => hc.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul, hkh] at hsum
  have hpiece : ∀ i : Fin k, ∫ θ in ((i : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h, kp r ‖x - γ θ‖ ≤
      h * (64 * kp r ‖x - v i‖) := fun i => by
    have hi1 : ((i + 1 : ℕ) : ℝ) * h = (i : ℕ) * h + h := by push_cast; ring
    have hik : ((i + 1 : ℕ) : ℝ) * h ≤ 2 * π := by
      rw [← hkh]; gcongr; exact_mod_cast i.2
    rw [hi1] at hik ⊢
    have hi0 : (0 : ℝ) ≤ (i : ℕ) * h := by positivity
    have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => 64 * kp r ‖x - v i‖)
      (show ((i : ℕ) : ℝ) * h ≤ (i : ℕ) * h + h by linarith) (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun θ hθ => ?_
    · rwa [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at this
    refine kp_le_mul hr0 (norm_nonneg _) (norm_nonneg _) ?_
    have d1 : ‖γ θ - γ ((i : ℕ) * h)‖ < η / 2 := by
      rw [← dist_eq_norm]
      refine hU θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ _ ⟨hi0, by linarith⟩ ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2]
    have d2 : ‖γ ((i : ℕ) * h) - v i‖ ≤ η / 2 := by
      rw [← dist_eq_norm, ← hv]; exact hnear _
    linarith [norm_sub_le_norm_sub_add_norm_sub x (γ θ) (v i),
      norm_sub_le_norm_sub_add_norm_sub (γ θ) (γ ((i : ℕ) * h)) (v i)]
  rw [avg, ← hsum, ← Fin.sum_univ_eq_sum_range, smooth_eq]
  calc (2 * π)⁻¹ * ∑ i : Fin k, ∫ θ in ((i : ℕ) : ℝ) * h..((i + 1 : ℕ) : ℝ) * h, kp r ‖x - γ θ‖
      ≤ (2 * π)⁻¹ * ∑ i : Fin k, h * (64 * kp r ‖x - v i‖) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hpiece i) (by positivity)
    _ = _ := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [hh]; field_simp

/-! ### Choice of the level -/

variable (E : Setting)

lemma periodic_pt (s : ℝ) : Function.Periodic (E.pt s) (2 * π) := fun θ => by
  simp only [Setting.pt, Ker.wpt_eq_pt, pt_add_two_pi]

lemma exists_min_dist {s : ℝ} (hs : 0 < s) : ∃ m, 0 < m ∧ ∀ θ, m ≤ E.dist s θ := by
  have hp : Function.Periodic (E.dist s) (2 * π) := fun θ => by
    simp only [Setting.dist, periodic_pt E s θ]
  obtain ⟨_, ⟨θ, rfl⟩, hmin⟩ := (hp.compact_of_continuous two_pi_pos.ne'
    (Ker.continuous_dist E hs)).exists_isMinOn (range_nonempty _) continuousOn_id
  exact ⟨_, Ker.dist_pos E hs θ, fun t => hmin ⟨t, rfl⟩⟩

lemma dist_lev_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (θ : ℝ) :
    infDist (lev E ε θ) E.L ≤ 2 := by
  obtain ⟨t, ht⟩ := exists_pt E (z := lev E ε θ) (by rwa [G_lev E hε])
  rw [G_lev E hε] at ht
  rw [← ht]
  exact (Ker.dist_le_exp E hε t).trans (Ker.exp_le_two hε1)

lemma exists_level {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∃ ε, 0 < ε ∧ ε ≤ b ∧ ∀ θ, infDist (lev E ε θ) E.L ≤ η := by
  obtain ⟨x0, hx0⟩ := E.connected.nonempty
  set K : Set ℂ := closedBall x0 6 ∩ {z | η ≤ infDist z E.L} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _))
  obtain ⟨g, hg, hgK⟩ : ∃ g, 0 < g ∧ ∀ z ∈ K, g < E.G z := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn h (continuous_G E).continuousOn
    have : 0 < E.G z := G_pos_of_notMem E fun hzL => by
      have : η ≤ infDist z E.L := hz.2
      rw [infDist_zero_of_mem hzL] at this; linarith
    exact ⟨E.G z / 2, by positivity, fun y hy => by
      have : E.G z ≤ E.G y := hmin hy
      linarith⟩
  set ε := min (min b g) (1 / 2) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hεg : ε ≤ g := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, (min_le_left _ _).trans (min_le_left _ _), fun θ => ?_⟩
  by_contra hcon
  have hmem : lev E ε θ ∈ K := by
    refine ⟨?_, (not_le.1 hcon).le⟩
    obtain ⟨y, hy, hd⟩ := E.compact.isClosed.exists_infDist_eq_dist E.connected.nonempty
      (lev E ε θ)
    have := dist_lev_le E hε hε1 θ
    rw [show infDist (lev E ε θ) E.L = ‖lev E ε θ - y‖ by rw [← dist_eq_norm]; exact hd] at this
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (lev E ε θ) y x0, Ker.diam_le E hx0 hy]
  have := hgK _ hmem
  rw [G_lev E hε] at this; linarith

/-! ### Scales -/

lemma scale_pos' (j : ℤ) : 0 < scale j := zpow_pos two_pos j

lemma scale_add' (j : ℤ) (k : ℕ) : scale (j + k) = scale j * 2 ^ k := by
  rw [scale, scale, zpow_add₀ two_ne_zero, zpow_natCast]

lemma scale_mono' {i j : ℤ} (h : i ≤ j) : scale i ≤ scale j :=
  zpow_le_zpow_right₀ one_le_two h

lemma scale_le_one {j : ℤ} (h : j ≤ 0) : scale j ≤ 1 := by
  simpa [scale] using scale_mono' h

lemma one_le_scale {j : ℤ} (h : 0 ≤ j) : 1 ≤ scale j := by
  simpa [scale] using scale_mono' h

/-- The constant of Lemma 4 after discretization. -/
def cG : ℝ := 1 / (64 * (8 * (62 * 4 ^ 6)))

lemma cG_pos : 0 < cG := by unfold cG; norm_num

lemma sq_bound {b s U : ℝ} (hs : 0 < s) (h : 1 ≤ b * √(U / s)) (hU : 0 ≤ U) :
    s ≤ b ^ 2 * U := by
  have h1 : (1 : ℝ) ^ 2 ≤ (b * √(U / s)) ^ 2 := pow_le_pow_left₀ zero_le_one h 2
  rw [mul_pow, sq_sqrt (by positivity), mul_div_assoc', one_pow, le_div_iff₀ hs] at h1
  linarith

/-- **Lemma 8** at one point. -/
lemma exists_beta (J : ℤ) {s : ℝ} (hs : 0 < s) {j1 : ℤ} (hj1 : j1 ≤ 0) {x : ℂ} (hx : x ∈ E.L)
    {U : ℝ → ℝ} (hU0 : ∀ r, 0 < r → 0 ≤ U r)
    (hact : ∀ j, Active (E.pt s) x (scale j) → j1 ≤ j)
    (hsmall : ∀ r, scale j1 ≤ r → r ≤ 1 → s ≤ supG E x r → cG * supG E x r ≤ U r)
    (hlarge : ∀ r, 1 ≤ r → cG * s ≤ U r) :
    ∃ β : ℤ → ℝ, (∀ j, 0 ≤ β j) ∧
      (∀ j ≤ J, Active (E.pt s) x (scale j) → s ≤ β j ^ 2 * U (scale j)) ∧
      ∀ F : Finset ℤ, (∀ j ∈ F, j ≤ J ∧ Active (E.pt s) x (scale j)) →
        ∑ j ∈ F, β j ≤ (2 * (40 : ℕ) + J.toNat) * (1 / √cG) := by
  let M : ℕ → ℝ := fun k => supG E x (scale (j1 + k)) / s
  let n : ℕ := (1 - j1).toNat
  have hn : (n : ℤ) = 1 - j1 := Int.toNat_of_nonneg (by omega)
  have hM : ∀ j, Active (E.pt s) x (scale j) → 1 ≤ M (j - j1).toNat := fun j hj => by
    have := hact j hj
    obtain ⟨θ, hθ⟩ := hj
    simp only [M]
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, le_div_iff₀ hs, one_mul, ← G_pt E hs θ]
    exact le_supG E hθ
  refine ⟨fun j => if j1 ≤ j then Wt.beta M n cG (j - j1).toNat else 0, fun j => ?_,
    fun j _ hj => ?_, fun F hF => ?_⟩
  · dsimp only; split_ifs
    · exact Wt.beta_nonneg _ _ _ _
    · exact le_rfl
  · have hj' := hact j hj
    have hr := scale_pos' j
    have e : j1 + ((j - j1).toNat : ℤ) = j := by omega
    simp only [hj', ↓reduceIte]
    refine sq_bound hs (Wt.one_le_beta_mul cG_pos (hM j hj)
      (fun hk => ?_) fun hk => ?_) (hU0 _ hr)
    · have h1 := hM j hj
      simp only [M, e] at h1 ⊢
      rw [le_div_iff₀ hs, one_mul] at h1
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (hsmall _ (scale_mono' hj') (scale_le_one (by omega)) h1)
        hs.le
    · rw [le_div_iff₀ hs]; exact hlarge _ (one_le_scale (by omega))
  · set N := (J - j1 + 1).toNat with hN
    have hgrow : ∀ k, k + 40 < n → 4 * M k ≤ M (k + 40) := fun k hk => by
      have e : scale (j1 + ((k + 40 : ℕ) : ℤ)) = (2 ^ 20) ^ 2 * scale (j1 + k) := by
        rw [Nat.cast_add, ← add_assoc, scale_add' (j1 + k) 40]; ring
      simp only [M]
      rw [e, mul_div_assoc']
      have := pow_mul_supG_le E hx (scale_pos' (j1 + k)).le 2
        (by rw [← e]; exact scale_le_one (by omega))
      refine div_le_div_of_nonneg_right ?_ hs.le
      norm_num at this ⊢; linarith
    have hmono : Monotone M := fun a b hab =>
      div_le_div_of_nonneg_right (supG_mono E x (scale_pos' _).le (scale_mono' (by omega))) hs.le
    have hsum := Wt.sum_beta_le (N := N) cG_pos (by norm_num : 0 < 40) hmono hgrow
    have hNn : N - n ≤ J.toNat := by omega
    calc ∑ j ∈ F, (if j1 ≤ j then Wt.beta M n cG (j - j1).toNat else 0)
        = ∑ j ∈ F, Wt.beta M n cG (j - j1).toNat :=
          sum_congr rfl fun j hj => by rw [ite_eq_left (hact j (hF j hj).2)]
      _ = ∑ k ∈ F.image fun j => (j - j1).toNat, Wt.beta M n cG k := by
          rw [sum_image]
          intro a ha b hb hab
          have := hact a (hF a ha).2
          have := hact b (hF b hb).2
          simp only at hab; omega
      _ ≤ ∑ k ∈ Finset.range N, Wt.beta M n cG k := by
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
            fun _ _ _ => Wt.beta_nonneg _ _ _ _
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
          have := hact j (hF j hj).2
          have := (hF j hj).1
          rw [Finset.mem_range]; omega
      _ ≤ _ := hsum
      _ ≤ _ := by
          have := cG_pos
          gcongr

/-- The Green function part `GreenC` holds. -/
theorem greenC : GreenC := by
  intro D J
  refine ⟨(2 * (40 : ℕ) + J.toNat) * (1 / √cG), fun E s hs hs2 _ => ?_⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_dist E hs
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hm (by norm_num : (1 / 2 : ℝ) < 1)
  set j1 : ℤ := -(q : ℤ) with hj1def
  have hj1 : j1 ≤ 0 := by omega
  have hsc : scale j1 < m := by
    rw [scale, hj1def, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]; exact hq
  have hr1 := scale_pos' j1
  obtain ⟨ε, hε, hεs, hnear⟩ := exists_level E (η := scale j1 / 2) (b := s / 8)
    (by positivity) (by positivity)
  obtain ⟨k, v, hk, hvL, hdom⟩ := exists_atoms E.compact.isClosed E.connected.nonempty
    (continuous_lev E hε) hr1 hnear
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨k, v, fun _ => 1 / k, hvL, fun _ => by positivity, ?_, fun x hx => ?_⟩
  · simp [hk0.ne']
  refine exists_beta E J hs hj1 hx (U := smooth v (fun _ => 1 / k) x) (fun r hr => ?_)
    (fun j ⟨θ, hθ⟩ => ?_) (fun r hr hr' hT => ?_) fun r hr => ?_
  · rw [smooth_eq]
    exact sum_nonneg fun i _ => mul_nonneg (by positivity) (kp_nonneg hr (norm_nonneg _))
  · by_contra h
    have := scale_mono' (not_le.1 h).le
    linarith [hmin θ, Ker.dist_le_norm E s θ hx]
  · have hr0 := hr1.trans_le hr
    have e : (2 ^ 20 : ℝ) ^ 3 * (r / (2 ^ 20) ^ 3) = r := by field_simp
    have h := supG_le_mass E hε hx (t := r / (2 ^ 20) ^ 3) (by positivity) (by rwa [e])
      (by rw [e]; linarith)
    rw [e] at h
    have h2 : mass E ε x r ≤ 64 * smooth v (fun _ => 1 / k) x r := hdom x r hr
    rw [cG]; linarith
  · rw [smooth_eq]
    have hr0 : 0 < r := by linarith
    calc cG * s ≤ 1 / 5 ^ 6 := by
          have : cG ≤ 1 / 5 ^ 6 := by unfold cG; norm_num
          nlinarith [cG_pos]
      _ = ∑ _i : Fin k, (1 / (k : ℝ)) * (1 / 5 ^ 6) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (le_kp hr (norm_nonneg _) (Ker.diam_le E (hvL i) hx)) (one_div_nonneg.2 hk0.le)

end
end WidomContinuum.Proof.Geom

end
