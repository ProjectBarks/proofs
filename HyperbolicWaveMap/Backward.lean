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

public import HyperbolicWaveMap.Cone
public import HyperbolicWaveMap.Nondegeneracy

/-!
# Linear theory and backward shooting

The linear solution from the cone and the backward family, from the cone to the matching point.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section

/-! ## Linear theory (Sections 5 and 6) -/

open Set Filter Topology Real Metric

namespace WaveMapProof.Bwd

noncomputable section

lemma co_zero (t : ℝ) : co t 0 = 0 := by
  have := co_smul t 0 0
  simpa using this

lemma norm_dco_lin {K b : ℝ} (hK : ∀ (d : ℝ) (N V : ℝ → V3 ℝ) (t : ℝ),
    t ≤ b → ‖(dco d N V t).1‖ ≤ K * (exp t ^ 2 * (‖(co t (V t)).1‖ + |d|) + ‖(co t (N t)).1‖) ∧
      ‖dco d N V t‖ ≤ K * (sq t * (‖co t (V t)‖ + |d|) + ‖co t (N t)‖))
    (V : ℝ → V3 ℝ) {t : ℝ} (ht : t ≤ b) :
    ‖(dco 1 0 V t).1‖ ≤ K * (exp t ^ 2 * (‖(co t (V t)).1‖ + 1)) ∧
      ‖dco 1 0 V t‖ ≤ K * (sq t * (‖co t (V t)‖ + 1)) := by
  simpa [co_zero] using hK 1 0 V t ht

lemma VSol.lin {t : ℝ} {V : ℝ → V3 ℝ} (h : VSol 0 1 V t) : PSol 1 0 V t := by
  unfold PSol; unfold VSol rhsV at h; simpa using h

lemma continuousOn_co {V : ℝ → V3 ℝ} {I : Set ℝ} (h : ContinuousOn V I) :
    ContinuousOn (fun t => co t (V t)) I :=
  continuous_co.comp_continuousOn (f := fun t => (t, V t)) (continuousOn_id.prodMk h)

/-- Global backward continuation of the linear equation, with a uniform bound. -/
lemma exists_lin_global {b : ℝ} (hb : b < 0) (x : V3 ℝ) :
    ∃ (M : ℝ) (U : ℝ → V3 ℝ), 0 ≤ M ∧ U b = x ∧
      ∀ t ≤ b, VSol 0 1 U t ∧ ‖co t (U t)‖ ≤ M := by
  obtain ⟨K, hK, hKb⟩ := exists_dco_bound hb
  obtain ⟨M, hM⟩ : ∃ M, M = (‖co b x‖ + 1 + 2 * K * sq b) * exp (2 * K * sq b) :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by have := sq_pos b; rw [hM]; positivity
  let Bd : ℝ → ℝ := fun a => 3 * M / sq a + 1
  have hBd : ∀ a, 1 ≤ Bd a := fun a => by
    have := sq_pos a; simp only [Bd]; have : 0 ≤ 3 * M / sq a := by positivity
    linarith
  have hle : ∀ a t (v : V3 ℝ), a ≤ t → t ≤ b → ‖co t v‖ ≤ M → ‖v‖ ≤ Bd a := fun a t v h1 h2 h3 => by
    refine (norm_le_of_co (h2.trans hb.le) h3).trans ?_
    have := sq_pos a
    have : 3 * M / sq t ≤ 3 * M / sq a := by gcongr; exact sq_mono h1
    simp only [Bd]; linarith
  have piece : ∀ a, a ≤ b → ∃ X : ℝ → V3 ℝ, X b = x ∧
      (∀ t ∈ Icc a b, VSol 0 1 X t ∧ ‖co t (X t)‖ ≤ M) ∧
      ∀ (Y : ℝ → V3 ℝ) a', a ≤ a' → a' ≤ b → Y b = x →
        (∀ t ∈ Icc a' b, VSol 0 1 Y t ∧ ‖co t (Y t)‖ ≤ M) → ∀ t ∈ Icc a' b, Y t = X t := by
    intro a ha
    obtain ⟨W, -, hWc, hW0, hWd, hWu⟩ := exists_cont 0 (a := a) hb (zero_le_one.trans (hBd a))
    have hd : |(1:ℝ)| ≤ Bd a := by simpa using hBd a
    have hg := back_gronwall (f := fun t => co t (W 1 x t)) (f' := dco 1 0 (W 1 x)) (a := a)
      (b := b) (c0 := ‖co b x‖ + 1) hK hK le_rfl (continuousOn_co (hWc 1 x))
      (by simp [hW0]) (fun t ht hft => by
        have hft' : ‖co t (W 1 x t)‖ ≤ M := by rw [hM]; simpa using hft
        refine ⟨((hWd 1 x hd t ht (hle a t _ ht.1 ht.2 hft')).lin).dco (ht.2.trans_lt hb), ?_⟩
        have := (norm_dco_lin hKb (W 1 x) ht.2).2
        rw [zero_div]; linarith)
    have hg' : ∀ t ∈ Icc a b, ‖co t (W 1 x t)‖ ≤ M := fun t ht => by
      rw [hM]; simpa using (hg t ht).le
    refine ⟨W 1 x, hW0 1 x, fun t ht => ⟨hWd 1 x hd t ht (hle a t _ ht.1 ht.2 (hg' t ht)),
      hg' t ht⟩, fun Y a' h1 h2 hY hYs t ht => ?_⟩
    rw [← hY]
    exact hWu 1 Y a' hd h1 h2 (fun s hs => ⟨(hYs s hs).1,
      hle a s _ (h1.trans hs.1) hs.2 (hYs s hs).2⟩) t ht
  have hna : ∀ n : ℕ, b - n - 1 ≤ b := fun n => by linarith [n.cast_nonneg (α := ℝ)]
  choose X hX0 hX hXu using fun n : ℕ => piece (b - n - 1) (hna n)
  have agree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (b - m - 1) b, X m t = X n t := fun m n hmn =>
    hXu n (X m) _ (by gcongr) (hna m) (hX0 m) (hX m)
  have hceil : ∀ t, b - (⌈b - t⌉₊ : ℝ) ≤ t := fun t => by linarith [Nat.le_ceil (b - t)]
  let U : ℝ → V3 ℝ := fun t => if b ≤ t then X 0 t else X ⌈b - t⌉₊ t
  have hU : ∀ n : ℕ, ∀ t ∈ Icc (b - n - 1) b, U t = X n t := fun n t ht => by
    simp only [U]
    split_ifs with hbt
    · exact agree 0 n n.zero_le t ⟨(hna 0).trans hbt, ht.2⟩
    rcases le_total ⌈b - t⌉₊ n with h | h
    · exact agree _ _ h t ⟨by linarith [hceil t], ht.2⟩
    · exact (agree _ _ h t ht).symm
  refine ⟨M, U, hM0, by rw [hU 0 b ⟨hna 0, le_rfl⟩, hX0], fun t ht => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈b - t⌉₊ := ⟨_, rfl⟩
  have hlt : b - n - 1 < t := by rw [hn]; linarith [hceil t]
  obtain ⟨g1, g2⟩ := hX n t ⟨hlt.le, ht⟩
  unfold VSol
  rw [hU n t ⟨hlt.le, ht⟩]
  refine ⟨HasDerivAt.congr_of_eventuallyEq g1 ?_, g2⟩
  rcases ht.lt_or_eq with h | rfl
  · filter_upwards [Ioo_mem_nhds hlt h] with s hs using hU n s ⟨hs.1.le, hs.2.le⟩
  · have : n = 0 := by rw [hn]; simp
    subst this
    filter_upwards [Ioi_mem_nhds hlt] with s hs
    rcases le_total t s with h | h
    · simp only [U, h, ↓reduceIte]
    · exact hU 0 s ⟨le_of_lt hs, h⟩

/-- Limit at `-∞` of a curve with exponentially decaying derivative. -/
lemma exists_lim_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {b K c : ℝ} (hc : 0 < c) (hf : ∀ t ≤ b, HasDerivAt f (f' t) t)
    (h : ∀ t ≤ b, ‖f' t‖ ≤ K * exp (c * t)) :
    ∃ L, Tendsto f atBot (𝓝 L) ∧ ∀ t ≤ b, ‖f t - L‖ ≤ K / c * exp (c * t) := by
  obtain ⟨L, hL, hLb⟩ := WaveMapProof.Fwd.exists_tendsto_of_deriv_le_exp (f := fun u => f (-u))
    (f' := fun u => (-1 : ℝ) • f' (-u)) (a := -b) (K := K) hc
    (fun u hu => (hf (-u) (by linarith)).scomp u (hasDerivAt_neg' u))
    (fun u hu => by simpa using h (-u) (by linarith))
  refine ⟨L, ?_, fun t ht => by simpa using hLb (-t) (by linarith)⟩
  simpa [Function.comp_def] using hL.comp tendsto_neg_atBot_atTop

lemma tendsto_exp_mul_bot {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun t => C * exp (c * t)) atBot (𝓝 0) := by
  simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)).const_mul C

/-- If the amplitude tends to `0`, the solution tends to `0` at the center. -/
lemma kne_zero {b C K : ℝ} {U : ℝ → V3 ℝ} (hb : b < 0)
    (hU : ∀ t < 0, VSol 0 1 U t)
    (hcone : ∀ t, b ≤ t → t < 0 → ‖U t - (1/2, 1/2, 0)‖ ≤ C * (1 - exp t))
    (hrate : ∀ t ≤ b, ‖(co t (U t)).1‖ ≤ K * exp (2 * t)) : False := by
  have hz : ∀ z ∈ Ioo (0:ℝ) 1, log z < 0 := fun z hz => log_neg hz.1 hz.2
  have hF : IsForced (fun z => (U (log z)).1) (fun z => (U (log z)).2.1) := by
    constructor <;> intro z hz' <;> have h := hU _ (hz z hz') <;>
      have hL := (lam_pos (hz z hz')).ne' <;> have h0 := hz'.1.ne'
    · refine ((hd1 h).comp z (hasDerivAt_log h0)).congr_deriv ?_
      rw [exp_log hz'.1] at hL ⊢
      simp [rhsV, linV, frcV]; field_simp
    · refine ((hd2 h).comp z (hasDerivAt_log h0)).congr_deriv ?_
      rw [exp_log hz'.1] at hL ⊢
      simp [rhsV, linV, frcV]; field_simp; ring
  have hbot : ∀ i : V3 ℝ → ℝ, (∀ t, |sq t * i (U t)| ≤ 3 * ‖(co t (U t)).1‖) →
      Tendsto (fun z => i (U (log z))) (𝓝[>] 0) (𝓝 0) := fun i hi => by
    have : Tendsto (fun t => i (U t)) atBot (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_exp_mul_bot (c := 3/2) (by norm_num) (3 * K))
      filter_upwards [eventually_le_atBot b] with t ht
      have h1 := (hi t).trans (mul_le_mul_of_nonneg_left (hrate t ht) (by norm_num))
      have e : exp (2 * t) = sq t * exp (3/2 * t) := by rw [sq, ← exp_add]; congr 1; ring
      rw [abs_mul, abs_of_pos (sq_pos t), e] at h1
      rw [Real.norm_eq_abs]
      refine le_of_mul_le_mul_left ?_ (sq_pos t)
      linarith
    exact this.comp tendsto_log_nhdsGT_zero
  have htop : ∀ i : V3 ℝ → ℝ, (∀ v, |i v - 1/2| ≤ ‖v - (1/2, 1/2, 0)‖) →
      Tendsto (fun z => i (U (log z))) (𝓝[<] 1) (𝓝 (1/2)) := fun i hi => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun z : ℝ => C * (1 - z)) (𝓝[<] 1) (𝓝 0) := by
      have : Continuous fun z : ℝ => C * (1 - z) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [Ioo_mem_nhdsLT (exp_lt_one_iff.2 hb)] with z hz'
    have h0 := (exp_pos b).trans hz'.1
    have := hcone (log z) ((le_log_iff_exp_le h0).2 hz'.1.le) (hz z ⟨h0, hz'.2⟩)
    rw [exp_log h0] at this
    exact (hi _).trans this
  exact no_connecting_solution hF (hbot (·.1) fun t => (abs_wt_le t _).1)
    (hbot (·.2.1) fun t => (abs_wt_le t _).2)
    (htop (·.1) fun v => (abs_le_norm3 (v - (1/2, 1/2, 0))).1)
    (htop (·.2.1) fun v => (abs_le_norm3 (v - (1/2, 1/2, 0))).2.1)

/-- **Linear theory.** The linear solution regular at the cone exists on `(-∞, 0)`, its
coordinates converge at `-∞`, and the limiting amplitude is nonzero. -/
theorem exists_linear {tc C : ℝ} {U0 : ℝ → V3 ℝ} (htc : tc < 0)
    (hU0 : ∀ t, tc ≤ t → t < 0 → VSol 0 1 U0 t ∧ ‖U0 t - (1/2, 1/2, 0)‖ ≤ C * (1 - exp t)) :
    ∃ (U : ℝ → V3 ℝ) (M D : ℝ) (L : ℂ × ℝ), L.1 ≠ 0 ∧ 0 ≤ M ∧ 0 ≤ D ∧
      (∀ t, tc ≤ t → U t = U0 t) ∧ (∀ t < 0, VSol 0 1 U t) ∧
      ∀ t ≤ tc, ‖co t (U t)‖ ≤ M ∧ ‖co t (U t) - L‖ ≤ D * sq t := by
  obtain ⟨M, X, hM, hX0, hX⟩ := exists_lin_global htc (U0 tc)
  obtain ⟨K, hK, hKb⟩ := exists_dco_bound htc
  let U := glue tc X U0
  have hUX : ∀ t ≤ tc, U t = X t := fun t ht => ite_eq_left ht
  have hUU : ∀ t, tc ≤ t → U t = U0 t := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hUX _ le_rfl, hX0]
    · exact ite_eq_right (not_le.2 ht)
  have hsol : ∀ t < 0, VSol 0 1 U t := fun t ht =>
    vsol_glue hX0 (fun h => (hX t h).1) (fun h => (hU0 t h ht).1)
  have hbd : ∀ t ≤ tc, ‖co t (U t)‖ ≤ M := fun t ht => by rw [hUX t ht]; exact (hX t ht).2
  have hder : ∀ t ≤ tc, HasDerivAt (fun t => co t (U t)) (dco 1 0 U t) t := fun t ht =>
    (hsol t (ht.trans_lt htc)).lin.dco (ht.trans_lt htc)
  obtain ⟨L, -, hL⟩ := exists_lim_bot (c := 1/2) (K := K * (M + 1)) (by norm_num) hder
    (fun t ht => by
      have := sq_pos t
      refine (norm_dco_lin hKb U ht).2.trans ?_
      rw [show exp (1/2 * t) = sq t by unfold sq; congr 1; ring]
      have := hbd t ht
      calc K * (sq t * (‖co t (U t)‖ + 1)) ≤ K * (sq t * (M + 1)) := by gcongr
        _ = _ := by ring)
  obtain ⟨L1, -, hL1⟩ := exists_lim_bot (f := fun t => (co t (U t)).1) (c := 2)
    (K := K * (M + 1)) (by norm_num) (fun t ht => (hder t ht).fst) (fun t ht => by
      refine (norm_dco_lin hKb U ht).1.trans ?_
      rw [show exp (2 * t) = exp t ^ 2 by rw [← exp_nat_mul]; norm_num]
      have := (norm_fst_le (co t (U t))).trans (hbd t ht)
      calc K * (exp t ^ 2 * (‖(co t (U t)).1‖ + 1)) ≤ K * (exp t ^ 2 * (M + 1)) := by gcongr
        _ = _ := by ring)
  have hD : 0 ≤ K * (M + 1) / (1/2) := by positivity
  have hL' : ∀ t ≤ tc, ‖co t (U t) - L‖ ≤ K * (M + 1) / (1/2) * sq t := fun t ht => by
    have := hL t ht
    rwa [show exp (1/2 * t) = sq t by unfold sq; congr 1; ring] at this
  refine ⟨U, M, _, L, fun h0 => ?_, hM, hD, hUU, hsol, fun t ht => ⟨hbd t ht, hL' t ht⟩⟩
  -- identify the limits
  have hLL : L1 = 0 := by
    rw [← h0]
    have t1 : Tendsto (fun t => ‖(co t (U t)).1 - L1‖) atBot (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_le_atBot tc).mono hL1) (tendsto_exp_mul_bot (by norm_num) _)
    have t2 : Tendsto (fun t => ‖(co t (U t)).1 - L.1‖) atBot (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_le_atBot tc).mono fun t ht => (norm_fst_le (co t (U t) - L)).trans (hL t ht))
        (tendsto_exp_mul_bot (by norm_num) _)
    exact tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 t1)
      (tendsto_iff_norm_sub_tendsto_zero.2 t2)
  subst hLL
  exact kne_zero htc hsol (fun t h1 h2 => by rw [hUU t h1]; exact (hU0 t h1 h2).2)
    (fun t ht => by simpa using hL1 t ht)

end
end WaveMapProof.Bwd
end

section

/-! ## Backward shooting (Lemma 7.1) -/

open Set Filter Topology Real Metric

namespace WaveMapProof.Bwd

noncomputable section

lemma co_vLin (U : ℝ → V3 ℝ) (d c t : ℝ) : co t (vLin U d c t) = d • co t (U t) + (0, c) := by
  rw [vLin, co_add, co_smul]
  congr 1
  simp [co, WaveMapProof.Fwd.amp]

lemma norm_co_vLin {U : ℝ → V3 ℝ} {M d c t : ℝ} (hd : |d| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hU : ‖co t (U t)‖ ≤ M) : ‖co t (vLin U d c t)‖ ≤ M + 1 := by
  rw [co_vLin]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hU
  · simp [Prod.norm_def]; linarith

lemma psol_diff {U V : ℝ → V3 ℝ} {ρ d c t : ℝ} (hU : VSol 0 1 U t) (hV : VSol ρ d V t) :
    PSol 0 (fun t => ρ • qb (exp t) (V t) d (V t) d) (fun t => V t - vLin U d c t) t := by
  have h1 : HasDerivAt (vLin U d c) (d • ((1 - exp t ^ 2)⁻¹ • rhsV 0 1 (exp t) (U t))) t :=
    (HasDerivAt.fun_const_smul d hU).add_const _
  refine (HasDerivAt.fun_sub hV h1).congr_deriv ?_
  ext <;> simp [vLin, rhsV, linV, frcV] <;> ring

/-- **Lemma 7.1** in scaled variables. -/
lemma exists_shadow {tc C M : ℝ} {U : ℝ → V3 ℝ} (htc : tc < 0) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hU : ∀ t < 0, VSol 0 1 U t) (hUM : ∀ t ≤ tc, ‖co t (U t)‖ ≤ M) :
    ∃ G, 0 < G ∧ ∀ ρ a, 0 < ρ → a ≤ tc → G * ρ / sq a ≤ 1 →
      ∃ W : ℝ → V3 ℝ → ℝ → V3 ℝ, (∀ t, Continuous fun p : ℝ × V3 ℝ => W p.1 p.2 t) ∧
        (∀ d x, W d x tc = x) ∧
        ∀ d c x, |d| ≤ 1/2 → |c| ≤ 1/2 → ‖x - vLin U d c tc‖ ≤ C * ρ →
          ∀ t ∈ Icc a tc, VSol ρ d (W d x) t ∧
            ‖co t (W d x t - vLin U d c t)‖ ≤ G * ρ / sq a := by
  obtain ⟨K, hK, hKb⟩ := exists_dco_bound htc
  obtain ⟨Cq, hCq, hq⟩ := exists_q_bound (M + 2)
  obtain ⟨E, hE⟩ : ∃ E, E = exp (2 * K * sq tc) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ exp_pos _
  refine ⟨(3 * C + 1 + 2 * (K * Cq)) * E, by positivity, fun ρ a hρ ha hG => ?_⟩
  have hsa := sq_pos a
  have hsa1 := sq_le_one (ha.trans htc.le)
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * (M + 2) / sq a + 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 3 * (M + 2) / sq a := by positivity
    linarith
  obtain ⟨W, hWc, hWt, hW0, hWd, -⟩ := exists_cont ρ (a := a) htc (zero_le_one.trans hB1)
  refine ⟨W, hWc, hW0, fun d c x hd hc hx => ?_⟩
  have hdB : |d| ≤ B := by linarith
  let R := fun t => W d x t - vLin U d c t
  have hRc : ContinuousOn R (Icc a tc) := (hWt d x).sub fun t ht =>
    ((HasDerivAt.fun_const_smul d (hU t (ht.2.trans_lt htc))).add_const
      ((0, 0, c) : V3 ℝ)).continuousAt.continuousWithinAt
  have hbound : ((3 * C + 1) * ρ + 2 * 0 * sq tc + 2 * (K * (ρ * Cq)) / sq a) *
      exp (2 * K * sq tc) ≤ (3 * C + 1 + 2 * (K * Cq)) * E * ρ / sq a := by
    rw [← hE]
    have : (3 * C + 1) * ρ ≤ (3 * C + 1) * ρ / sq a :=
      le_div_iff₀ hsa |>.2 (mul_le_of_le_one_right (by positivity) hsa1)
    calc _ ≤ ((3 * C + 1) * ρ / sq a + 2 * (K * (ρ * Cq)) / sq a) * E := by gcongr; linarith
      _ = _ := by ring
  have hV : ∀ t ∈ Icc a tc, ‖co t (R t)‖ ≤ 1 → ‖co t (W d x t)‖ ≤ M + 2 := fun t ht h => by
    have := norm_co_vLin hd hc (hUM t ht.2)
    have h2 : ‖co t (W d x t)‖ ≤ ‖co t (R t)‖ + ‖co t (vLin U d c t)‖ := by
      simp only [R, co_sub]; exact norm_le_norm_sub_add _ _
    linarith
  have hsol : ∀ t ∈ Icc a tc, ‖co t (R t)‖ ≤ 1 → VSol ρ d (W d x) t := fun t ht h => by
    refine hWd d x hdB t ht ((norm_le_of_co (ht.2.trans htc.le) (hV t ht h)).trans ?_)
    have : 3 * (M + 2) / sq t ≤ 3 * (M + 2) / sq a := by gcongr; exact sq_mono ht.1
    linarith
  have hg := back_gronwall (f := fun t => co t (R t))
    (f' := dco 0 (fun t => ρ • qb (exp t) (W d x t) d (W d x t) d) R) (a := a) (b := tc)
    (c0 := (3 * C + 1) * ρ) (m2 := K * (ρ * Cq)) hK le_rfl (by positivity) (continuousOn_co hRc)
    (by
      simp only [R, hW0]
      have := norm_co_le_of_norm htc.le hx
      nlinarith)
    (fun t ht hft => by
      have hft1 := hft.trans (hbound.trans hG)
      have ht0 := ht.2.trans_lt htc
      refine ⟨(psol_diff (c := c) (hU t ht0) (hsol t ht hft1)).dco ht0,
        (hKb _ _ _ t ht.2).2.trans ?_⟩
      rw [co_smul, norm_smul, Real.norm_of_nonneg hρ.le, abs_zero, add_zero]
      have := hq t d _ ht0.le (by linarith) (hV t ht hft1)
      calc _ ≤ K * (sq t * ‖co t (R t)‖ + ρ * (Cq / sq t)) := by gcongr
        _ = _ := by ring)
  intro t ht
  have := (hg t ht).le.trans hbound
  exact ⟨hsol t ht (this.trans hG), this⟩

/-! ### Scaling back -/

lemma VSol.scale {ρ d t : ℝ} {V : ℝ → V3 ℝ} (h : VSol ρ d V t) :
    VSol 1 (ρ * d) (fun t => ρ • V t) t := by
  refine (HasDerivAt.fun_const_smul ρ h).congr_deriv ?_
  ext <;> simp [rhsV, linV, frcV, qb] <;> ring

lemma regCone_scale {ρ d c C tc M : ℝ} {V : ℝ → V3 ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2)
    (hd : |d| ≤ 1/2) (hc : |c| ≤ 1/2) (hC : 0 ≤ C) (hM : 0 ≤ M) (htc : tc < 0)
    (h1 : ∀ t, tc ≤ t → t < 0 → ‖V t - eqV (par ρ d c)‖ ≤ C * (1 - exp t))
    (h2 : ∀ t ∈ Icc (-1) tc, ‖V t‖ ≤ M) :
    WaveMapProof.Frame.RegCone (1 + ρ * d) (toG fun t => ρ • V t) (toQ fun t => ρ • V t)
      (toP fun t => ρ • V t) := by
  have hpn := par_norm hρ hρ1 hd hc
  obtain ⟨p1, -, p3⟩ := abs_le_norm3 (par ρ d c)
  set e := eqV (par ρ d c) with he
  have he2 : e.2.1 = d / 2 := rfl
  have hen : ‖e‖ ≤ 1 := norm3_le (p1.trans hpn) (by rw [he2, Real.norm_eq_abs, abs_div]; norm_num; linarith)
    (p3.trans hpn)
  obtain ⟨e1, e2, e3⟩ := abs_le_norm3 e
  have hl0 : 0 < 1 - exp tc := by linarith [exp_lt_one_iff.2 htc]
  -- deviation in scaled variables
  obtain ⟨D, hD⟩ : ∃ D, D = C + (M + 1) / (1 - exp tc) := ⟨_, rfl⟩
  have hD0 : 0 ≤ (M + 1) / (1 - exp tc) := by positivity
  have hdev : ∀ t ∈ Ico (-1:ℝ) 0, ‖V t - e‖ ≤ D * (1 - exp t) := fun t ht => by
    have hl : 0 < 1 - exp t := by linarith [exp_lt_one_iff.2 ht.2]
    rw [hD]
    rcases le_total tc t with h | h
    · exact (h1 t h ht.2).trans (by gcongr; linarith)
    · have : 1 - exp tc ≤ 1 - exp t := by gcongr
      calc ‖V t - e‖ ≤ M + 1 := norm_sub_le_of_le (h2 t ⟨ht.1, h⟩) hen
        _ = (M + 1) / (1 - exp tc) * (1 - exp tc) := by field_simp
        _ ≤ _ := by gcongr; linarith
  have hDn : 0 ≤ D := by rw [hD]; positivity
  simp only [Real.norm_eq_abs] at e1 e2 e3
  refine ⟨1 + ρ * e.1 + ρ * e.2.2, ρ * e.2.2, ρ * (4 * D + 1), ?_, fun t ht => ?_⟩
  · have a1 := (abs_le.1 (e1.trans hen)).1
    have a3 : -1/2 ≤ e.2.2 := by have := (abs_le.1 hc).1; change _ ≤ c; linarith
    nlinarith
  · obtain ⟨f1, f2, f3⟩ := abs_le_norm3 (V t - e)
    have hf := hdev t ht
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at f1 f2 f3
    have hz := exp_pos t
    have hz1 := exp_lt_one_iff.2 ht.2
    have g1 : |toG (fun t => ρ • V t) t - (1 + ρ * e.1 + ρ * e.2.2)| ≤
        ρ * (2 * (D * (1 - exp t)) + (1 - exp t)) := by
      have : toG (fun t => ρ • V t) t - (1 + ρ * e.1 + ρ * e.2.2) =
          ρ * (((V t).1 - e.1) + exp t * ((V t).2.2 - e.2.2) - (1 - exp t) * e.2.2) := by
        simp [toG]; ring
      rw [this, abs_mul, abs_of_pos hρ]
      gcongr
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (sub_pos.2 hz1)]
      have k1 := abs_add_le ((V t).1 - e.1) (exp t * ((V t).2.2 - e.2.2))
      rw [abs_mul, abs_of_pos hz] at k1
      have k2 : exp t * |(V t).2.2 - e.2.2| ≤ |(V t).2.2 - e.2.2| :=
        mul_le_of_le_one_left (abs_nonneg _) hz1.le
      have k3 : (1 - exp t) * |e.2.2| ≤ 1 - exp t :=
        mul_le_of_le_one_right (by linarith) (e3.trans hen)
      linarith
    have g2 : |toQ (fun t => ρ • V t) t - (1 + (1 + ρ * d)) / 2| ≤ ρ * (D * (1 - exp t)) := by
      have : toQ (fun t => ρ • V t) t - (1 + (1 + ρ * d)) / 2 = ρ * ((V t).2.1 - e.2.1) := by
        rw [he2]; simp [toQ]; ring
      rw [this, abs_mul, abs_of_pos hρ]; gcongr; exact f2.trans hf
    have g3 : |toP (fun t => ρ • V t) t - ρ * e.2.2| ≤ ρ * (D * (1 - exp t)) := by
      have : toP (fun t => ρ • V t) t - ρ * e.2.2 = ρ * ((V t).2.2 - e.2.2) := by
        simp [toP]; ring
      rw [this, abs_mul, abs_of_pos hρ]; gcongr; exact f3.trans hf
    linarith

lemma amp_scale (ρ : ℝ) (V : ℝ → V3 ℝ) (t : ℝ) :
    WaveMapProof.Frame.amp (toG fun t => ρ • V t) (toQ fun t => ρ • V t) (toP fun t => ρ • V t) t =
      ρ * (co t (V t)).1 := by
  rw [amp_to]
  change (co t (ρ • V t)).1 = _
  rw [co_smul]; rfl

lemma err_bound {U V : ℝ → V3 ℝ} {L : ℂ × ℝ} {D E d c t : ℝ} (hd : |d| ≤ 1/2)
    (h1 : ‖co t (V t - vLin U d c t)‖ ≤ E) (h2 : ‖co t (U t) - L‖ ≤ D) :
    ‖(co t (V t)).1 - L.1 * d‖ ≤ E + D ∧ |(V t).2.2 - (c + L.2 * d)| ≤ E + D := by
  have h3 : ‖co t (V t) - (d • L + (0, c))‖ ≤ E + D := by
    rw [co_sub, co_vLin] at h1
    have : ‖d • co t (U t) + (0, c) - (d • L + (0, c))‖ ≤ D := by
      rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h2
    have := norm_add_le_of_le h1 this
    rwa [sub_add_sub_cancel] at this
  constructor
  · have := (norm_fst_le _).trans h3
    simpa [mul_comm] using this
  · have := (norm_snd_le _).trans h3
    rw [Real.norm_eq_abs] at this
    convert this using 2
    simp [co]; ring

lemma box_scale {C0 ρ : ℝ} (hρ : 0 < ρ) {τ0 : ℝ} (h : ρ = 2 * C0 * WaveMapProof.Frame.sc τ0)
    {q : ℝ × ℝ} (hq : q ∈ WaveMapProof.Frame.bwdBox C0 τ0) : |q.1 / ρ| ≤ 1/2 ∧ |q.2 / ρ| ≤ 1/2 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hq
  rw [abs_div, abs_div, abs_of_pos hρ, div_le_iff₀ hρ, div_le_iff₀ hρ, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Choice of large `τ0`. -/
lemma exists_T {tc ρ0 G D C0 η : ℝ} (hC0 : 0 < C0) (hη : 0 < η) (hρ0 : 0 < ρ0) :
    ∃ T, ∀ τ0, T ≤ τ0 → -τ0 / 2 ≤ min tc (-1) ∧ 2 * C0 * WaveMapProof.Frame.sc τ0 ≤ ρ0 ∧
      G * (2 * C0 * WaveMapProof.Frame.sc τ0) / sq (-τ0 / 2) ≤ min 1 (η / (4 * C0)) ∧
      D * sq (-τ0 / 2) ≤ η / (4 * C0) := by
  have e1 : ∀ τ0, sq (-τ0 / 2) = exp (-(1/4) * τ0) := fun τ0 => by unfold sq; congr 1; ring
  have e2 : ∀ τ0, WaveMapProof.Frame.sc τ0 = exp (-(1/4) * τ0) * exp (-(1/4) * τ0) := fun τ0 => by
    rw [WaveMapProof.Frame.sc, ← exp_add]; congr 1; ring
  have t0 : Tendsto (fun τ0 : ℝ => exp (-(1/4) * τ0)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have t1 := ((t0.mul t0).const_mul (2 * C0))
  have t2 := (t0.const_mul (2 * C0)).const_mul G
  have t3 := t0.const_mul D
  simp only [mul_zero] at t1 t2 t3
  have hε : 0 < η / (4 * C0) := by positivity
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop (-2 * min tc (-1)), t1.eventually (gt_mem_nhds hρ0),
    t2.eventually (gt_mem_nhds (lt_min one_pos hε)), t3.eventually (gt_mem_nhds hε)]
    with τ0 a1 a2 a3 a4
  rw [e1, e2]
  refine ⟨by linarith, a2.le, le_trans (le_of_eq ?_) a3.le, a4.le⟩
  field_simp

/-- **Backward shooting.** -/
theorem backward : WaveMapProof.Frame.Backward := by
  obtain ⟨tc, C, ρ0, U0, htc, hC, hρ0, hρ01, hU0, hfam⟩ := exists_cone
  obtain ⟨U, M, D, L, hL0, hM, hD, hUU, hU, hUM⟩ := exists_linear htc hU0
  obtain ⟨G, hG, hsh⟩ := exists_shadow htc hC hM hU fun t ht => (hUM t ht).1
  refine ⟨L.1, L.2, hL0, fun C0 η hC0 hη => ?_⟩
  obtain ⟨T, hT⟩ := exists_T (tc := tc) (G := G) (D := D) hC0 hη hρ0
  refine ⟨T, fun τ0 hτ0 => ?_⟩
  obtain ⟨ha, hρle, hGa, hDa⟩ := hT τ0 hτ0
  have hsc : 0 < WaveMapProof.Frame.sc τ0 := exp_pos _
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 * C0 * WaveMapProof.Frame.sc τ0 := ⟨_, rfl⟩
  rw [← hρ] at hρle hGa
  have hρp : 0 < ρ := by rw [hρ]; positivity
  have hac : -τ0 / 2 ≤ tc := ha.trans (min_le_left _ _)
  have ha1 : -τ0 / 2 ≤ -1 := ha.trans (min_le_right _ _)
  obtain ⟨V, hV, hVc⟩ := hfam ρ hρp hρle
  obtain ⟨W, hWc, hW0, hW⟩ := hsh ρ _ hρp hac (hGa.trans (min_le_left _ _))
  let S : ℝ × ℝ → ℝ → V3 ℝ := fun q =>
    glue tc (W (q.1 / ρ) (V (q.1 / ρ, q.2 / ρ) tc)) (V (q.1 / ρ, q.2 / ρ))
  have hS1 : ∀ q t, t ≤ tc → S q t = W (q.1 / ρ) (V (q.1 / ρ, q.2 / ρ) tc) t :=
    fun q t ht => ite_eq_left ht
  have hS2 : ∀ q t, tc ≤ t → S q t = V (q.1 / ρ, q.2 / ρ) t := fun q t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hS1 q _ le_rfl, hW0]
    · exact ite_eq_right (not_le.2 ht)
  have hvl : ∀ d c, vLin U d c tc = vLin U0 d c tc := fun d c => by
    simp only [vLin, hUU tc le_rfl]
  refine ⟨fun q => toG fun t => ρ • S q t, fun q => toQ fun t => ρ • S q t,
    fun q => toP fun t => ρ • S q t, ?_, fun q hq => ?_⟩
  · have c1 : ContinuousOn (fun q : ℝ × ℝ => V (q.1 / ρ, q.2 / ρ) tc) (WaveMapProof.Frame.bwdBox C0 τ0) :=
      hVc.comp (f := fun q : ℝ × ℝ => (q.1 / ρ, q.2 / ρ)) (by fun_prop)
        fun q hq => box_scale hρp hρ hq
    have c2 : ContinuousOn (fun q : ℝ × ℝ => ρ • S q (-τ0 / 2)) (WaveMapProof.Frame.bwdBox C0 τ0) := by
      simp only [hS1 _ _ hac]
      exact ((hWc _).comp_continuousOn (f := fun q : ℝ × ℝ =>
        (q.1 / ρ, V (q.1 / ρ, q.2 / ρ) tc)) ((by fun_prop : Continuous fun q : ℝ × ℝ =>
          q.1 / ρ).continuousOn.prodMk c1)).fun_const_smul ρ
    have c3 : Continuous fun v : V3 ℝ => ((1 + v.1 + exp (-τ0 / 2) * v.2.2, 1 + v.2.1, v.2.2) :
        ℝ × ℝ × ℝ) := by fun_prop
    exact c3.comp_continuousOn c2
  · obtain ⟨hd, hc⟩ := box_scale hρp hρ hq
    have hVq := hV (q.1 / ρ, q.2 / ρ) hd hc
    have hWq := hW _ _ _ hd hc (by rw [hvl]; exact (hVq tc le_rfl htc).2.2)
    have hsol : ∀ t ∈ Ico (-τ0 / 2) 0, VSol ρ (q.1 / ρ) (S q) t := fun t ht =>
      vsol_glue (hW0 _ _) (fun h => (hWq t ⟨ht.1, h⟩).1) (fun h => (hVq t h ht.2).1)
    have hqd : ρ * (q.1 / ρ) = q.1 := mul_div_cancel₀ _ hρp.ne'
    have herr := err_bound (V := S q) (c := q.2 / ρ) (E := G * ρ / sq (-τ0 / 2)) hd (by rw [hS1 q _ hac]; exact (hWq _ ⟨le_rfl, hac⟩).2)
      (hUM _ hac).2
    have htot : ρ * (G * ρ / sq (-τ0 / 2) + D * sq (-τ0 / 2)) ≤ η * WaveMapProof.Frame.sc τ0 := by
      have := hGa.trans (min_le_right _ _)
      calc _ ≤ ρ * (η / (4 * C0) + η / (4 * C0)) := by gcongr
        _ = _ := by rw [hρ]; field_simp; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := VSol.isSol (I := Ico (-τ0 / 2) 0) (fun t ht => ht.2) fun t ht => (hsol t ht).scale
      rwa [hqd] at this
    · have := regCone_scale (V := S q) (M := 3 * (M + 2) / sq (-1)) hρp (hρle.trans hρ01) hd hc
        hC (by have := sq_pos (-1); positivity) htc
        (fun t h1 h2 => by rw [hS2 q t h1]; exact (hVq t h1 h2).2.1)
        (fun t ht => by
          rw [hS1 q t ht.2]
          have k1 := ((hWq t ⟨ha1.trans ht.1, ht.2⟩).2.trans hGa).trans (min_le_left _ _)
          have k2 := norm_co_vLin hd hc (hUM t ht.2).1
          rw [co_sub] at k1
          have k3 := (norm_le_norm_sub_add _ _).trans (add_le_add k1 k2)
          have := sq_pos (-1)
          exact (norm_le_of_co (M := M + 2) (ht.2.trans htc.le) (k3.trans (by linarith))).trans
            (by gcongr; exact sq_mono ht.1))
      rwa [hqd] at this
    · rw [amp_scale]
      have : (ρ : ℂ) * (co (-τ0 / 2) (S q (-τ0 / 2))).1 - L.1 * q.1 =
          ρ * ((co (-τ0 / 2) (S q (-τ0 / 2))).1 - L.1 * (q.1 / ρ : ℝ)) := by
        conv_lhs => rw [← hqd]
        push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρp.le]
      exact (mul_le_mul_of_nonneg_left herr.1 hρp.le).trans htot
    · have : toP (fun t => ρ • S q t) (-τ0 / 2) - (q.2 + L.2 * q.1) =
          ρ * ((S q (-τ0 / 2)).2.2 - (q.2 / ρ + L.2 * (q.1 / ρ))) := by
        simp only [toP, Prod.smul_snd, smul_eq_mul]; field_simp
      rw [this, abs_mul, abs_of_pos hρp]
      exact (mul_le_mul_of_nonneg_left herr.2 hρp.le).trans htot

end
end WaveMapProof.Bwd
end

end
