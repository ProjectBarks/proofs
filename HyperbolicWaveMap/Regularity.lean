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

public import HyperbolicWaveMap.Endpoints

/-!
# Smoothness of the profile

From the matched solution to a profile that is smooth through the center and across the cone.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## From the matched solution to a smooth solution in `s = z²` -/

open Set Filter Topology Metric Real
open scoped ContDiff
open WaveMapProof.Bwd (V3 hd1 hd2 hd3 hdmk)

namespace WaveMapProof.Frame


noncomputable section

/-- The regular right side on `(0, 1)`. -/
def rhsS (w s : ℝ) (v : V3 ℝ) : V3 ℝ :=
  (nA w v, nB w s v / (s * (1 - s)), nC w s v / (s * (1 - s)))

/-- The multiplied form of the system, valid at `s = 0` and `s = 1`. -/
def EqS (w s : ℝ) (v d : V3 ℝ) : Prop :=
  d.1 = nA w v ∧ s * (1 - s) * d.2.1 = nB w s v ∧ s * (1 - s) * d.2.2 = nC w s v

section
variable {w : ℝ} {G q p : ℝ → ℝ}

/-- `(A, B, C)` in the variable `t`. -/
def Vt (G q p : ℝ → ℝ) (t : ℝ) : V3 ℝ := (G t / exp t, q t / exp t ^ 2, p t / exp t ^ 2)

/-- `(A, B, C)` in the variable `s`. -/
def Vs (G q p : ℝ → ℝ) (s : ℝ) : V3 ℝ := Vt G q p (log s / 2)

theorem exp_half_log_sq {s : ℝ} (hs : 0 < s) : exp (log s / 2) ^ 2 = s := by
  rw [← exp_nat_mul]; push_cast; rw [show 2 * (log s / 2) = log s by ring, exp_log hs]

theorem half_log_neg {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : log s / 2 < 0 := by
  linarith [log_neg hs.1 hs.2]

theorem hd_Vt (hS : IsSol w G q p (Iio 0)) {t : ℝ} (ht : t < 0) :
    HasDerivAt (Vt G q p) ((2 * exp t ^ 2) • rhsS w (exp t ^ 2) (Vt G q p t)) t := by
  obtain ⟨d1, d2, d3⟩ := hS t ht
  have hz := (exp_pos t).ne'
  have h1s := (WaveMapProof.Bwd.lam_pos ht).ne'
  have a1 : HasDerivAt (fun t => G t / exp t) _ t := d1.div (hasDerivAt_exp t) hz
  have a2 : HasDerivAt (fun t => q t / exp t ^ 2) _ t :=
    d2.div ((hasDerivAt_exp t).fun_pow 2) (pow_ne_zero 2 hz)
  have a3 : HasDerivAt (fun t => p t / exp t ^ 2) _ t :=
    d3.div ((hasDerivAt_exp t).fun_pow 2) (pow_ne_zero 2 hz)
  refine (hdmk a1 a2 a3).congr_deriv ?_
  ext <;> simp only [Vt, rhsS, nA, nB, nC, rhsG, rhsQ, rhsP, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> push_cast <;> field_simp <;> ring

theorem hd_Vs (hS : IsSol w G q p (Iio 0)) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (Vs G q p) (rhsS w s (Vs G q p s)) s := by
  have hs0 := hs.1
  have ht : HasDerivAt (fun s => log s / 2) (s⁻¹ / 2) s := (hasDerivAt_log hs0.ne').div_const 2
  have := (hd_Vt hS (half_log_neg hs)).scomp s ht
  rw [smul_smul, exp_half_log_sq hs0, show s⁻¹ / 2 * (2 * s) = 1 by field_simp, one_smul] at this
  exact this

theorem ssol_cen {V : ℝ → V3 ℝ} {s : ℝ} (h : HasDerivAt V (rhsS w s (V s)) s)
    (hs : s ∈ Ioo (0:ℝ) 1) : SSol (Fc w) V s := by
  have := hs.1.ne'
  have : 1 - s ≠ 0 := by linarith [hs.2]
  refine h.congr_deriv ?_
  ext <;> simp [rhsS, Fc] <;> field_simp

theorem ssol_con {V : ℝ → V3 ℝ} {x : ℝ} (h : HasDerivAt V (rhsS w (1 - x) (V (1 - x))) (1 - x))
    (hx : x ∈ Ioo (0:ℝ) 1) : SSol (Fk w) (fun x => V (1 - x)) x := by
  have := hx.1.ne'
  have : 1 - x ≠ 0 := by linarith [hx.2]
  refine (HasDerivAt.scomp x h ((hasDerivAt_id' x).const_sub 1)).congr_deriv ?_
  ext <;> simp [rhsS, Fk] <;> field_simp

theorem rhs_of_cen {V : ℝ → V3 ℝ} {s : ℝ} (h : SSol (Fc w) V s) (hs : s ≠ 0) (hs' : 1 - s ≠ 0) :
    HasDerivAt V (rhsS w s (V s)) s := by
  refine h.congr_deriv ?_
  ext <;> simp [rhsS, Fc] <;> field_simp

theorem rhs_of_con {V : ℝ → V3 ℝ} {s : ℝ} (h : SSol (Fk w) V (1 - s)) (hs : s ≠ 0)
    (hs' : 1 - s ≠ 0) : HasDerivAt (fun s => V (1 - s)) (rhsS w s (V (1 - s))) s := by
  refine (HasDerivAt.scomp s h ((hasDerivAt_id' s).const_sub 1)).congr_deriv ?_
  ext <;> simp [rhsS, Fk] <;> field_simp

theorem eqS_of_rhs {s : ℝ} {v : V3 ℝ} (hs : s ≠ 0) (hs' : 1 - s ≠ 0) : EqS w s v (rhsS w s v) :=
  ⟨rfl, by simp only [rhsS]; field_simp, by simp only [rhsS]; field_simp⟩

/-! ### Limits -/

theorem tendsto_half_log : Tendsto (fun s => log s / 2) (𝓝[>] 0) atBot :=
  tendsto_log_nhdsGT_zero.atBot_div_const two_pos

theorem eq_zero_near {f L : ℝ → ℝ} {r l c : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (hd : ∀ x ∈ Ioc 0 r, HasDerivAt f (L x / ((1 - x) * x)) x)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 l)) (hL : Tendsto L (𝓝[>] 0) (𝓝 c)) : c = 0 := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have := eq_zero_of_log_deriv (L := c / (1 - 0)) hr hd hlim
    ((hL.div (tendsto_const_nhds.sub hid) (by norm_num)).congr' ?_)
  · simpa using this
  · filter_upwards [Ioc_mem_nhdsGT hr] with x hx
    have := hx.1.ne'
    have : 1 - x ≠ 0 := by linarith [hx.2]
    simp only [Pi.div_apply]; field_simp

/-- A convergent solution tends to an equilibrium. -/
theorem equil_near {F : ℝ → V3 ℝ → V3 ℝ} {V : ℝ → V3 ℝ} {V0 : V3 ℝ}
    (hF : Continuous fun p : ℝ × V3 ℝ => F p.1 p.2)
    (hV : ∀ x ∈ Ioc 0 (1 / 2), SSol F V x) (hlim : Tendsto V (𝓝[>] 0) (𝓝 V0)) :
    (F 0 V0).2.1 = 0 ∧ (F 0 V0).2.2 = 0 := by
  have hr : (0:ℝ) < 1 / 2 := by norm_num
  constructor
  · refine eq_zero_near (f := fun x => (V x).2.1) (L := fun x => (F x (V x)).2.1) hr
      le_rfl (fun x hx => (hd2 (hV x hx)).congr_deriv ?_) hlim.snd_nhds.fst_nhds
      (tendsto_comp3 hlim (g := fun x v => (F x v).2.1) hF.snd.fst)
    simp [div_eq_inv_mul]
  · refine eq_zero_near (f := fun x => (V x).2.2) (L := fun x => (F x (V x)).2.2) hr
      le_rfl (fun x hx => (hd3 (hV x hx)).congr_deriv ?_) hlim.snd_nhds.snd_nhds
      (tendsto_comp3 hlim (g := fun x v => (F x v).2.2) hF.snd.snd)
    simp [div_eq_inv_mul]

theorem cont_Fc (w : ℝ) : Continuous fun p : ℝ × V3 ℝ => Fc w p.1 p.2 := by
  unfold Fc nA nB nC; fun_prop

theorem cont_Fk (w : ℝ) : Continuous fun p : ℝ × V3 ℝ => Fk w p.1 p.2 := by
  unfold Fk nA nB nC; fun_prop

/-- An analytic solution through the center agreeing with the given one nearby. -/
theorem center_piece (hS : IsSol w G q p (Iio 0)) (hc : RegCenter G q p) :
    ∃ r V, 0 < r ∧ r ≤ 1 / 2 ∧ (∀ x ∈ Icc 0 r, AnalyticAt ℝ V x) ∧
      ∀ x ∈ Ioc 0 r, V x = Vs G q p x := by
  obtain ⟨a, b, c, ha, hb, hc⟩ := hc
  have hlim : Tendsto (Vs G q p) (𝓝[>] 0) (𝓝 (a, b, c)) :=
    (ha.prodMk_nhds (hb.prodMk_nhds hc)).comp tendsto_half_log
  have hsol : ∀ x ∈ Ioc (0:ℝ) (1 / 2), SSol (Fc w) (Vs G q p) x := fun x hx =>
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    ssol_cen (hd_Vs hS hx') hx'
  obtain ⟨e2, e3⟩ := equil_near (cont_Fc w) hsol hlim
  simp only [Fc, nB, nC] at e2 e3
  rw [show ((a, b, c) : V3 ℝ) = cenV w a by
    ext <;> simp [cenV] <;> linarith] at hlim
  obtain ⟨r1, K1, hr1, -, hr1', hK1, h1⟩ := cen_rate (by norm_num) hsol hlim
  obtain ⟨r2, V, hr2, hr2', hV0, hVa, hVs⟩ := exists_cen w a
  obtain ⟨K2, hK2, h2⟩ := rate_analytic (hVa 0 (by simpa using hr2))
  obtain ⟨r3, hr3, h3⟩ := exists_Ioc h2
  set r := min r1 (min r3 (r2 / 2))
  have hr : 0 < r := lt_min hr1 (lt_min hr3 (by positivity))
  have m1 : r ≤ r1 := min_le_left _ _
  have m3 : r ≤ r3 := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : r ≤ r2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have habs : ∀ x ∈ Icc 0 r, |x| < r2 := fun x hx => by
    rw [abs_of_nonneg hx.1]; linarith [hx.2]
  refine ⟨r, V, hr, m1.trans hr1', fun x hx => hVa x (habs x hx), ?_⟩
  refine cen_unique w a (K := K1 + K2) hr (m1.trans hr1') (by positivity) (fun x hx => ?_)
    (fun x hx => ?_)
  · have := h3 x ⟨hx.1, hx.2.trans m3⟩
    rw [hV0] at this
    exact ⟨hVs x (habs x ⟨hx.1.le, hx.2⟩) hx.1.ne', this.trans (by nlinarith [hx.1])⟩
  · exact ⟨hsol x ⟨hx.1, hx.2.trans (m1.trans hr1')⟩,
      (h1 x ⟨hx.1, hx.2.trans m1⟩).trans (by nlinarith [hx.1])⟩

/-- An analytic solution through the cone agreeing with the given one nearby. -/
theorem cone_piece (hS : IsSol w G q p (Iio 0)) (hc : RegCone w G q p) :
    ∃ r V, 0 < r ∧ r ≤ 1 / 2 ∧ (∀ x ∈ Icc (-r) r, AnalyticAt ℝ V x) ∧
      (∀ x ∈ Icc (-r) r, x ≠ 0 → SSol (Fk w) V x) ∧
      ∀ x ∈ Ioc 0 r, V x = Vs G q p (1 - x) := by
  obtain ⟨G1, c1, M, hG1, hM⟩ := hc
  set U : ℝ → V3 ℝ := fun x => Vs G q p (1 - x)
  have hsol : ∀ x ∈ Ioc (0:ℝ) (1 / 2), SSol (Fk w) U x := fun x hx =>
    ssol_con (hd_Vs hS ⟨by linarith [hx.2], by linarith [hx.1]⟩) ⟨hx.1, by linarith [hx.2]⟩
  -- rate
  set K1 := 4 * |M| + 2 * G1 + 2 * |(1 + w) / 2| + 2 * |c1| with hK1def
  have hK1 : 0 ≤ K1 := by positivity
  have hrate : ∀ x ∈ Ioc (0:ℝ) (1 / 2), ‖U x - conV w G1 c1‖ ≤ K1 * x := by
    intro x hx
    have hs : 1 - x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have he := exp_half_log_sq hs.1
    have hlog : -1 ≤ log (1 - x) / 2 := by
      rw [← exp_le_exp, ← sq_le_sq₀ (exp_pos _).le (exp_pos _).le, he]
      have : exp (-1) ^ 2 ≤ 1 / 2 := by
        rw [← exp_nat_mul]; push_cast
        have := add_one_le_exp (1:ℝ)
        rw [show (2:ℝ) * -1 = -2 by norm_num, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        have := add_one_le_exp (2:ℝ); norm_num; linarith
      linarith [hx.2]
    have hb := hM _ ⟨hlog, half_log_neg hs⟩
    simp only [U, Vs, Vt, conV, Prod.mk_sub_mk]
    generalize log (1 - x) / 2 = t at he hb ⊢
    rw [he]
    set z := exp t
    have hz0 : 0 < z := exp_pos t
    have hz1 : z < 1 := by nlinarith [hx.1]
    have hz2 : 1 / 2 ≤ z := by nlinarith [hx.2]
    have hM0 : 0 ≤ M := by
      by_contra hn; rw [not_le] at hn
      nlinarith [abs_nonneg (G t - G1), abs_nonneg (q t - (1 + w) / 2), abs_nonneg (p t - c1)]
    rw [abs_of_nonneg hM0] at *
    have hMx : M * (1 - z) ≤ M * x := mul_le_mul_of_nonneg_left (by nlinarith) hM0
    have gen : ∀ u u0 d : ℝ, 1 / 2 ≤ d → d ≤ 1 → 1 - d ≤ x → |u - u0| ≤ M * x →
        |u / d - u0| ≤ (2 * M + 2 * |u0|) * x := by
      intro u u0 d hd hd1 hdx hu
      have hd0 : 0 < d := by linarith
      rw [show u / d - u0 = ((u - u0) + u0 * (1 - d)) / d by field_simp; ring, abs_div,
        abs_of_pos hd0, div_le_iff₀ hd0]
      have k1 : |u0 * (1 - d)| ≤ |u0| * x := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hd1)]; gcongr
      have k2 : 0 ≤ (M + |u0|) * x := by have := hx.1; positivity
      nlinarith [abs_add_le (u - u0) (u0 * (1 - d))]
    have n1 := abs_nonneg (G t - G1)
    have n2 := abs_nonneg (q t - (1 + w) / 2)
    have n3 := abs_nonneg (p t - c1)
    have hx0 := hx.1
    have p1 := gen (G t) G1 z hz2 hz1.le (by nlinarith) (by linarith)
    have p2 := gen (q t) ((1 + w) / 2) (1 - x) (by linarith [hx.2]) (by linarith) (by linarith)
      (by linarith)
    have p3 := gen (p t) c1 (1 - x) (by linarith [hx.2]) (by linarith) (by linarith) (by linarith)
    rw [abs_of_pos hG1] at p1
    have o1 : 0 ≤ M * x := by positivity
    have o2 : 0 ≤ G1 * x := by positivity
    have o3 : 0 ≤ |(1 + w) / 2| * x := by positivity
    have o4 : 0 ≤ |c1| * x := by positivity
    exact norm3_le' (p1.trans (by rw [hK1def]; nlinarith)) (p2.trans (by rw [hK1def]; nlinarith))
      (p3.trans (by rw [hK1def]; nlinarith))
  have hlim : Tendsto U (𝓝[>] 0) (𝓝 (conV w G1 c1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have : Tendsto (fun x : ℝ => K1 * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds).const_mul K1
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ this
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num)] with x hx using hrate x hx
  obtain ⟨e2, -⟩ := equil_near (cont_Fk w) hsol hlim
  simp only [Fk, nB, conV] at e2
  have hw : w = G1 ^ 2 - 2 * G1 * c1 := by linarith
  obtain ⟨r2, V, hr2, hr2', hV0, hVa, hVs⟩ := exists_con hG1 hw
  obtain ⟨K2, hK2, h2⟩ := rate_analytic (hVa 0 (by simpa using hr2))
  obtain ⟨r3, hr3, h3⟩ := exists_Ioc h2
  set r := min r3 (r2 / 2)
  have hr : 0 < r := lt_min hr3 (by positivity)
  have m3 : r ≤ r3 := min_le_left _ _
  have m2 : r ≤ r2 / 2 := min_le_right _ _
  have hr' : r ≤ 1 / 2 := by linarith
  have habs : ∀ x ∈ Icc (-r) r, |x| < r2 := fun x hx =>
    (abs_le.2 hx).trans_lt (by linarith)
  refine ⟨r, V, hr, hr', fun x hx => hVa x (habs x hx), fun x hx => hVs x (habs x hx), ?_⟩
  refine con_unique hG1 hw (K := K1 + K2) hr hr' (by positivity) (fun x hx => ?_)
    (fun x hx => ?_)
  · have := h3 x ⟨hx.1, hx.2.trans m3⟩
    rw [hV0] at this
    exact ⟨hVs x (habs x ⟨by linarith [hx.1], hx.2⟩) hx.1.ne', this.trans (by nlinarith [hx.1])⟩
  · have hx' : x ∈ Ioc 0 (1 / 2) := ⟨hx.1, hx.2.trans hr'⟩
    exact ⟨hsol x hx', (hrate x hx').trans (by nlinarith [hx.1])⟩

end

end

end WaveMapProof.Frame
end

section
/-! ## Regularity of the profile -/

open Set Filter Topology Real
open scoped ContDiff
open WaveMapProof.Bwd (V3 hd1 hd2 hd3 hdmk)

namespace WaveMapProof.Frame


noncomputable section

theorem contDiffAt_rhsS (w : ℝ) {n : WithTop ℕ∞} {p : ℝ × V3 ℝ} (h : p.1 * (1 - p.1) ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × V3 ℝ => rhsS w p.1 p.2) p := by
  unfold rhsS nA nB nC; fun_prop (disch := assumption)

theorem smooth_Vs {w : ℝ} {G q p : ℝ → ℝ} (hS : IsSol w G q p (Iio 0)) :
    ContDiffOn ℝ ∞ (Vs G q p) (Ioo 0 1) := by
  have := TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := ⊤)
    (f := fun s => (s, Vs G q p s)) (v := fun z : ℝ × V3 ℝ => ((1:ℝ), rhsS w z.1 z.2))
    (s := Ioo 0 1) (u := {z | z.1 * (1 - z.1) ≠ 0}) isOpen_Ioo.uniqueDiffOn
    (fun z hz => (contDiffAt_const.prodMk (contDiffAt_rhsS w hz)).contDiffWithinAt)
    (fun s hs => mul_ne_zero hs.1.ne' (sub_ne_zero.2 hs.2.ne'))
    (fun s hs => ((hasDerivAt_id' s).prodMk (hd_Vs hS hs)).hasDerivWithinAt)
  exact (show ContDiffOn ℝ ∞ _ _ from this).snd

/-- A globally smooth curve solving the system on `[0, 1 + η]`. -/
theorem exists_curve (hM : Matched) : ∃ (w η : ℝ) (V : ℝ → V3 ℝ), 0 < w ∧ 0 < η ∧
    ContDiff ℝ ∞ V ∧ ∀ s ∈ Icc 0 (1 + η), EqS w s (V s) (deriv V s) := by
  obtain ⟨w, G, q, p, hw, hS, hc, hk⟩ := hM
  obtain ⟨r1, V1, hr1, hr1', hA1, hE1⟩ := center_piece hS hc
  obtain ⟨r2, V2, hr2, hr2', hA2, hS2, hE2⟩ := cone_piece hS hk
  set m1 := r1 / 2
  set m2 := 1 - r2 / 2
  let W : ℝ → V3 ℝ := fun s => if s < m1 then V1 s else if s ≤ m2 then Vs G q p s else V2 (1 - s)
  have loc1 : ∀ s < r1, W =ᶠ[𝓝 s] V1 := fun s hs => by
    filter_upwards [Iio_mem_nhds hs] with y hy
    have hy : y < r1 := hy
    simp only [W]
    split_ifs with h1 h2
    · rfl
    · exact (hE1 y ⟨by simp only [m1] at h1; linarith [not_lt.1 h1], hy.le⟩).symm
    · simp only [m2] at h2; linarith [not_le.1 h2]
  have loc2 : ∀ s, 1 - r2 < s → W =ᶠ[𝓝 s] fun s => V2 (1 - s) := fun s hs => by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    have hy : 1 - r2 < y := hy
    simp only [W]
    split_ifs with h1 h2
    · simp only [m1] at h1; linarith
    · have := hE2 (1 - y) ⟨by simp only [m2] at h2; linarith, by linarith⟩
      rw [this, sub_sub_cancel]
    · rfl
  have loc3 : ∀ s ∈ Ioo m1 m2, W =ᶠ[𝓝 s] Vs G q p := fun s hs => by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
    simp only [W, ite_eq_right (not_lt.2 hy.1.le), ite_eq_left hy.2.le]
  have hmem2 : ∀ s ∈ Icc 0 (1 + r2), 1 - r2 ≤ s → 1 - s ∈ Icc (-r2) r2 := fun s hs h =>
    ⟨by linarith [hs.2], by linarith⟩
  have hW : ContDiffOn ℝ ∞ W (Icc 0 (1 + r2)) := by
    intro s hs
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases h1 : s < r1
    · exact (hA1 s ⟨hs.1, h1.le⟩).contDiffAt.congr_of_eventuallyEq (loc1 s h1)
    by_cases h2 : 1 - r2 < s
    · have : ContDiffAt ℝ ∞ (fun s => V2 (1 - s)) s :=
        (hA2 _ (hmem2 s hs h2.le)).contDiffAt.comp s (contDiffAt_const.sub contDiffAt_id)
      exact this.congr_of_eventuallyEq (loc2 s h2)
    · have hin : s ∈ Ioo m1 m2 := ⟨by simp only [m1]; linarith [not_lt.1 h1],
        by simp only [m2]; linarith [not_lt.1 h2]⟩
      exact ((smooth_Vs hS).contDiffAt (isOpen_Ioo.mem_nhds
        ⟨by linarith [not_lt.1 h1], by linarith [not_lt.1 h2]⟩)).congr_of_eventuallyEq (loc3 s hin)
  have hWd : ∀ s ∈ Ioc 0 (1 + r2), s ≠ 1 → HasDerivAt W (rhsS w s (W s)) s := by
    intro s hs hs1
    by_cases h2 : 1 - r2 < s
    · have e := loc2 s h2
      rw [e.eq_of_nhds]
      exact (rhs_of_con (hS2 _ (hmem2 s ⟨hs.1.le, hs.2⟩ h2.le) (sub_ne_zero.2 hs1.symm))
        hs.1.ne' (sub_ne_zero.2 hs1.symm)).congr_of_eventuallyEq e
    · have hin : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, by linarith [not_lt.1 h2]⟩
      have e : W =ᶠ[𝓝 s] Vs G q p := by
        filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo 0 m2 from
          ⟨hs.1, by simp only [m2]; linarith [not_lt.1 h2]⟩)] with y hy
        simp only [W, ite_eq_left hy.2.le]
        split_ifs with h1
        · exact hE1 y ⟨hy.1, by simp only [m1] at h1; linarith⟩
        · rfl
      rw [e.eq_of_nhds]
      exact (hd_Vs hS hin).congr_of_eventuallyEq e
  obtain ⟨V, hV, hVW⟩ := TauCeti.exists_smooth_extension_Icc W hW
  obtain ⟨dV, hV'⟩ := contDiff_infty_iff_deriv.1 hV
  have hu : UniqueDiffOn ℝ (Icc 0 (1 + r2)) := uniqueDiffOn_Icc (by linarith)
  have hreg : ∀ s ∈ Ioc 0 (1 + r2), s ≠ 1 → EqS w s (V s) (deriv V s) := by
    intro s hs hs1
    have hs' : s ∈ Icc 0 (1 + r2) := ⟨hs.1.le, hs.2⟩
    rw [hVW hs', (hu s hs').eq_deriv _ (dV s).hasDerivAt.hasDerivWithinAt
      ((hWd s hs hs1).hasDerivWithinAt.congr hVW (hVW hs'))]
    exact eqS_of_rhs hs.1.ne' (sub_ne_zero.2 hs1.symm)
  refine ⟨w, r2, V, hw, hr2, hV, ?_⟩
  have c0 := hV.continuous
  have c1 := hV'.continuous
  have hcl : IsClosed {s | EqS w s (V s) (deriv V s)} := by
    unfold EqS nA nB nC
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  have hsub : Icc 0 (1 + r2) ⊆ closure (Ioo 0 1 ∪ Ioo 1 (1 + r2)) := by
    rw [closure_union, closure_Ioo zero_ne_one, closure_Ioo (by linarith)]
    intro s hs
    rcases le_total s 1 with h | h
    · exact Or.inl ⟨hs.1, h⟩
    · exact Or.inr ⟨h, hs.2⟩
  intro s hs
  refine closure_minimal ?_ hcl (hsub hs)
  rintro y (hy | hy)
  · exact hreg y ⟨hy.1, by linarith [hy.2]⟩ hy.2.ne
  · exact hreg y ⟨by linarith [hy.1], hy.2.le⟩ hy.1.ne'

/-! ### Reconstruction of the profile -/

def cx2 (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

@[simp] theorem cx2_re (a b : ℝ) : (cx2 a b).re = a := by simp [cx2]
@[simp] theorem cx2_im (a b : ℝ) : (cx2 a b).im = b := by simp [cx2]

theorem hd_cx2 {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => cx2 (f x) (g x)) (cx2 f' g') x :=
  hf.ofReal_comp.add (hg.ofReal_comp.mul_const _)

theorem sm_cx2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => cx2 (f x) (g x) :=
  (Complex.ofRealCLM.contDiff.comp hf).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

theorem ode_alg {w s y : ℝ} {v d : V3 ℝ} (hw : w ≠ 0) (hy : y ≠ 0) (h : EqS w s v d) :
    profileODE w s (cx2 (v.1 / w * y) y) (cx2 (v.2.2 / 2 * y) (v.2.1 / 2 * y))
      (cx2 (d.2.2 / 2 * y + v.2.2 / 2 * (v.2.1 / 2 * y))
        (d.2.1 / 2 * y + v.2.1 / 2 * (v.2.1 / 2 * y))) = 0 := by
  obtain ⟨-, h2, h3⟩ := h
  simp only [nB, nC] at h2 h3
  have h2' := congrArg (fun r : ℝ => (r : ℂ)) h2
  have h3' := congrArg (fun r : ℝ => (r : ℂ)) h3
  obtain ⟨k, hk⟩ : ∃ k : ℝ, w * k = v.1 := ⟨v.1 / w, by field_simp⟩
  rw [show v.1 / w = k by rw [← hk]; field_simp]
  have hk' := congrArg (fun r : ℝ => (r : ℂ)) hk
  unfold profileODE
  rw [cx2_im]
  have key : ∀ X : ℂ, Complex.I / (y : ℂ) * ((y : ℂ) ^ 2 * X) = Complex.I * y * X := fun X => by
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    field_simp
  rw [show ((4 * s : ℝ) : ℂ) * cx2 (v.2.2 / 2 * y) (v.2.1 / 2 * y) ^ 2 -
      ((w : ℂ) * cx2 (k * y) y - ((2 * s : ℝ) : ℂ) * cx2 (v.2.2 / 2 * y) (v.2.1 / 2 * y)) ^ 2 =
      (y : ℂ) ^ 2 * (((4 * s : ℝ) : ℂ) * cx2 (v.2.2 / 2) (v.2.1 / 2) ^ 2 -
      ((w : ℂ) * cx2 k 1 - ((2 * s : ℝ) : ℂ) * cx2 (v.2.2 / 2) (v.2.1 / 2)) ^ 2) by
        unfold cx2; push_cast; ring, key]
  unfold cx2
  push_cast at h2' h3' hk' ⊢
  have hI := Complex.I_sq
  linear_combination (2 * (y : ℂ)) * h3' + (2 * (y : ℂ) * Complex.I) * h2' +
    ((y : ℂ) * ((w : ℂ) - 1) + (y : ℂ) * (2 * ((w : ℂ) - s * v.2.1)) + (y : ℂ) * (2 - 2 * w) -
      (y : ℂ) * Complex.I * ((w : ℂ) * k + v.1 - 2 * s * v.2.2)) * hk' +
    ((y : ℂ) * (4 * s * 2 * (v.2.2 / 2) * (v.2.1 / 2) - 2 * ((w : ℂ) * k - s * v.2.2) * (w - s * v.2.1)) +
      (y : ℂ) * Complex.I * (4 * s * (v.2.1 / 2) ^ 2 - ((w : ℂ) - s * v.2.1) ^ 2)) * hI

/-- `exp (∫₀ˢ B/2)`. -/
def yv (V : ℝ → V3 ℝ) (s : ℝ) : ℝ := exp (∫ t in (0:ℝ)..s, (V t).2.1 / 2)

theorem regularity : Regularity := by
  intro hM
  obtain ⟨w, η, V, hw, hη, hV, hE⟩ := exists_curve hM
  obtain ⟨dV, -⟩ := contDiff_infty_iff_deriv.1 hV
  have hB : ContDiff ℝ ∞ fun t => (V t).2.1 / 2 := hV.snd.fst.div_const 2
  have hy : ContDiff ℝ ∞ (yv V) := by
    have := intervalIntegral.contDiff_parametric_primitive_of_contDiff (H := ℝ) (n := ⊤)
      (f := fun _ t => (V t).2.1 / 2) (hB.comp contDiff_snd) 0
    exact (this.comp (contDiff_const (c := (0:ℝ)).prodMk contDiff_id)).exp
  have dy : ∀ s, HasDerivAt (yv V) ((V s).2.1 / 2 * yv V s) s := fun s =>
    ((hB.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.exp).congr_deriv (mul_comm _ _)
  refine ⟨w, η, fun s => cx2 ((V s).1 / w * yv V s) (yv V s),
    fun s => cx2 ((V s).2.2 / 2 * yv V s) ((V s).2.1 / 2 * yv V s),
    fun s => cx2 ((deriv V s).2.2 / 2 * yv V s + (V s).2.2 / 2 * ((V s).2.1 / 2 * yv V s))
      ((deriv V s).2.1 / 2 * yv V s + (V s).2.1 / 2 * ((V s).2.1 / 2 * yv V s)),
    hw, hη, (sm_cx2 ((hV.fst.div_const w).mul hy) hy).contDiffOn, fun s hs => ?_,
    fun s _ => ?_, fun s _ => ?_, fun s hs => ode_alg hw.ne' (exp_pos _).ne' (hE s hs)⟩
  · refine (hd_cx2 (((hd1 (dV s).hasDerivAt).div_const w).mul (dy s)) (dy s)).hasDerivWithinAt.congr_deriv ?_
    rw [(hE s hs).1, nA]
    congr 1
    have := hw.ne'
    field_simp; ring
  · exact (hd_cx2 (((hd3 (dV s).hasDerivAt).div_const 2).mul (dy s))
      (((hd2 (dV s).hasDerivAt).div_const 2).mul (dy s))).hasDerivWithinAt
  · rw [cx2_im]; exact exp_pos _

end

end WaveMapProof.Frame
end

end
