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

public import HyperbolicWaveMap.Calculus
public import HyperbolicWaveMap.Uniqueness

/-!
# Assembly of the blowup solution

Gluing the self-similar and exterior fields and verifying the conclusions of the main theorem.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## Assembly of the blowup solution from the profile and the radial exterior -/

open Set Filter Topology Complex
open scoped ContDiff
open HyperbolicWaveMap

namespace WaveMapProof.Frame

noncomputable section

/-- A globally smooth extension of the profile with the same first two derivatives. -/
theorem IsProfile.extend {w η : ℝ} {g g1 g2 : ℝ → ℂ} (P : IsProfile w η g g1 g2) :
    ∃ G : ℝ → ℂ, ContDiff ℝ ∞ G ∧ ∀ φ ∈ Icc 0 (1 + η),
      G φ = g φ ∧ deriv G φ = g1 φ ∧ deriv (deriv G) φ = g2 φ := by
  obtain ⟨G, hG, he⟩ := TauCeti.exists_smooth_extension_Icc g P.smooth
  have hu : UniqueDiffOn ℝ (Icc (0:ℝ) (1 + η)) := uniqueDiffOn_Icc (by linarith [P.pos_η])
  obtain ⟨d1, hG1⟩ := contDiff_infty_iff_deriv.1 hG
  have d2 := (contDiff_infty_iff_deriv.1 hG1).1
  have e1 : ∀ φ ∈ Icc 0 (1 + η), deriv G φ = g1 φ := fun φ hφ =>
    (hu φ hφ).eq_deriv _ (((d1 φ).hasDerivAt.hasDerivWithinAt).congr (fun y hy => (he hy).symm)
      (he hφ).symm) (P.d1 φ hφ)
  refine ⟨G, hG, fun φ hφ => ⟨he hφ, e1 φ hφ, ?_⟩⟩
  exact (hu φ hφ).eq_deriv _ (((d2 φ).hasDerivAt.hasDerivWithinAt).congr
    (fun y hy => (e1 y hy).symm) (e1 φ hφ).symm) (P.d2 φ hφ)

/-- No smooth wave map beyond `0` extends a field whose speed at the origin is `g₀/(-t)`. -/
theorem no_extension {Z : Field} {g₀ T : ℝ} (hg : 0 < g₀) (hT : 0 < T)
    (hrate : ∀ t ∈ Ico (-1 : ℝ) 0, hNorm (Z (t, 0)) (dt Z (t, 0)) = g₀ / (-t)) :
    ¬ ∃ W : Field, IsWaveMap T W ∧ ∀ p : ℝ × E3, -1 ≤ p.1 → p.1 < 0 → W p = Z p := by
  rintro ⟨W, ⟨hW, hWe⟩, heq⟩
  let O : Set (ℝ × E3) := Ioo (-1) T ×ˢ univ
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hWO : ContDiffOn ℝ ∞ W O := hW.mono (prod_mono Ioo_subset_Ico_self subset_rfl)
  have h0 : ((0:ℝ), (0:E3)) ∈ O := ⟨⟨by norm_num, hT⟩, trivial⟩
  have hdt : ∀ t ∈ Ioo (-1) T, dt W (t, 0) = fderiv ℝ W (t, 0) (1, 0) := by
    intro t ht
    have hd : DifferentiableAt ℝ W (t, 0) :=
      (hWO.contDiffAt (hO.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)
    exact dt_eq ht.1.le (hd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:E3))))
  let F : ℝ → ℝ := fun t => ‖fderiv ℝ W (t, 0) (1, 0)‖ / (W (t, 0)).im
  have c1 : ContinuousAt (fun t : ℝ => ((t, 0) : ℝ × E3)) 0 := by fun_prop
  have cW : ContinuousAt W (0, 0) := (hWO.contDiffAt (hO.mem_nhds h0)).continuousAt
  have cD : ContinuousAt (fderiv ℝ W) (0, 0) :=
    (hWO.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds h0)
  have hy : 0 < (W (0, 0)).im := (hWe (0, 0) (by norm_num) hT).1
  have cF : ContinuousAt F 0 := by
    have a : ContinuousAt (fun t : ℝ => ‖fderiv ℝ W (t, 0) (1, 0)‖) 0 :=
      ((cD.comp (f := fun t : ℝ => ((t, 0) : ℝ × E3)) c1).clm_apply continuousAt_const).norm
    have b : ContinuousAt (fun t : ℝ => (W (t, 0)).im) 0 :=
      continuous_im.continuousAt.comp (cW.comp (f := fun t : ℝ => ((t, 0) : ℝ × E3)) c1)
    exact a.div b hy.ne'
  have hev : ∀ᶠ t in 𝓝[<] (0:ℝ), F t < F 0 + 1 :=
    nhdsWithin_le_nhds (cF.eventually_lt continuousAt_const (by linarith))
  set M := max (F 0 + 1) 1 with hM
  have hM0 : 0 < M := lt_max_of_lt_right one_pos
  have hlo : max (-1) (-(g₀ / M)) < 0 := max_lt (by norm_num) (neg_neg_of_pos (by positivity))
  obtain ⟨t, htF, ht⟩ := (hev.and (Ioo_mem_nhdsLT hlo)).exists
  have ht1 : -1 < t := (le_max_left _ _).trans_lt ht.1
  have ht2 : -(g₀ / M) < t := (le_max_right _ _).trans_lt ht.1
  have hsame : dt W (t, 0) = dt Z (t, 0) := by
    unfold dt
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht1), derivWithin_of_mem_nhds (Ici_mem_nhds ht1)]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds ht1 ht.2] with s hs
    exact heq (s, 0) hs.1.le hs.2
  have hr := hrate t ⟨ht1.le, ht.2⟩
  have hF : F t = g₀ / (-t) := by
    rw [← hr, ← hsame, hdt t ⟨ht1, ht.2.trans hT⟩, ← heq (t, 0) ht1.le ht.2]; rfl
  have hpos : 0 < -t := by linarith [ht.2]
  have : M < g₀ / (-t) := by
    rw [lt_div_iff₀ hpos]
    have := (lt_div_iff₀ hM0).1 (show -t < g₀ / M by linarith)
    linarith
  have : F 0 + 1 ≤ M := le_max_left _ _
  linarith

theorem contDiffAt_inner {w : ℝ} {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {p : ℝ × E3}
    (hp : p.1 < 0) : ContDiffAt ℝ ∞ (lift (iV w G)) p := by
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => q.1) p := contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => ‖q.2‖ ^ 2) p :=
    (contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_snd
  have hm : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => mm w q.1) p :=
    ofRealCLM.contDiff.contDiffAt.comp p
      (ht.neg.rpow_const_of_ne (p := w) (by linarith))
  exact hm.mul (hG.contDiffAt.comp p (hs.div (ht.pow 2) (pow_ne_zero 2 hp.ne)))

theorem contDiffAt_outer {U : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℂ} (hU : IsOpen U)
    (hW : ContDiffOn ℝ ∞ W U) {p : ℝ × E3} (hp : (p.1, ‖p.2‖) ∈ U) (hx : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E3 => W (q.1, ‖q.2‖)) p :=
  (hW.contDiffAt (hU.mem_nhds hp)).comp p
    (contDiffAt_fst.prodMk (contDiffAt_snd.norm ℝ hx))

/-- Time derivative through `fderiv`. -/
theorem dt_eq_fderiv {Z : Field} {p : ℝ × E3} (h1 : -1 ≤ p.1) (h : DifferentiableAt ℝ Z p) :
    dt Z p = fderiv ℝ Z p (1, 0) :=
  dt_eq h1 (h.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)))

theorem isOpen_cone (t0 k : ℝ) : IsOpen {q : ℝ × ℝ | t0 < q.1 ∧ q.1 < 0 ∧ q.2 < k ^ 2 * q.1 ^ 2} := by
  have a : IsOpen {p : ℝ × ℝ | t0 < p.1} := isOpen_lt continuous_const continuous_fst
  have b : IsOpen {p : ℝ × ℝ | p.1 < 0} := isOpen_lt continuous_fst continuous_const
  have c : IsOpen {p : ℝ × ℝ | p.2 < k ^ 2 * p.1 ^ 2} := isOpen_lt continuous_snd (by fun_prop)
  exact a.inter (b.inter c)

theorem sq_lt_cone {r k t : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (ht : t < 0) :
    r ^ 2 < k ^ 2 * t ^ 2 ↔ r < k * (-t) := by
  rw [show k ^ 2 * t ^ 2 = (k * (-t)) ^ 2 by ring]
  exact sq_lt_sq₀ hr (mul_pos hk (by linarith)).le

theorem assembly : Assembly := by
  classical
  intro hE w η g g1 g2 P
  obtain ⟨t0, k0, k1, R, c, W, E⟩ := hE w η g g1 g2 P
  obtain ⟨G, hG, hGe⟩ := P.extend
  obtain ⟨d1, hG1⟩ := contDiff_infty_iff_deriv.1 hG
  have d2 := (contDiff_infty_iff_deriv.1 hG1).1
  have hk0 : 0 < k0 := by linarith [E.one_le]
  have hk1 : 0 < k1 := hk0.trans E.lt
  have hUo := isOpen_extDom t0 k0
  set k := (k0 + k1) / 2 with hkdef
  have hk : k0 < k ∧ k < k1 := ⟨by rw [hkdef]; linarith [E.lt], by rw [hkdef]; linarith [E.lt]⟩
  -- profile facts
  have hmem : ∀ t r : ℝ, t < 0 → 0 ≤ r → r < k1 * (-t) → r ^ 2 / t ^ 2 ∈ Icc 0 (1 + η) := by
    intro t r ht hr hlt
    have ht2 : 0 < t ^ 2 := by have := ht.ne; positivity
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ ht2]
    have := (sq_lt_cone hr hk1 ht).2 hlt
    nlinarith [E.le]
  -- domains
  let Ui : Set (ℝ × ℝ) := {q | t0 < q.1 ∧ q.1 < 0 ∧ q.2 < k1 ^ 2 * q.1 ^ 2}
  let Uo : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ sq2r q ∈ extDom t0 k0}
  have hUi : IsOpen Ui := isOpen_cone t0 k1
  have hcs : Continuous sq2r := by unfold sq2r; fun_prop
  have hUo' : IsOpen Uo :=
    IsOpen.inter (isOpen_lt continuous_const continuous_snd : IsOpen {q : ℝ × ℝ | 0 < q.2})
      (hUo.preimage hcs)
  have mi : ∀ p : ℝ × E3, proj p ∈ Ui ↔ t0 < p.1 ∧ p.1 < 0 ∧ ‖p.2‖ < k1 * (-p.1) := by
    intro p
    exact and_congr_right fun _ => and_congr_right fun ht => sq_lt_cone (norm_nonneg _) hk1 ht
  have mo : ∀ p : ℝ × E3, proj p ∈ Uo ↔ (p.1, ‖p.2‖) ∈ extDom t0 k0 := by
    intro p
    simp only [Uo, proj, sq2r, mem_ofPred_eq, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have : 0 < ‖p.2‖ := lt_trans (mul_pos hk0 (neg_pos.2 h.2.1)) h.2.2
    positivity
  -- the glued field
  let Z : Field := fun p => if ‖p.2‖ < k * (-p.1) then lift (iV w G) p else W (p.1, ‖p.2‖)
  have hss : ∀ p : ℝ × E3, p.1 < 0 → ‖p.2‖ < k1 * (-p.1) →
      lift (iV w G) p = selfSim w g (p.1, ‖p.2‖) := by
    intro p ht hlt
    simp only [lift, iV, mm, selfSim, (hGe _ (hmem _ _ ht (norm_nonneg _) hlt)).1]
  have Zi : EqOn Z (lift (iV w G)) (proj ⁻¹' Ui) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (mi p).1 hp
    simp only [Z]
    split_ifs with h
    · rfl
    · rw [hss p h2 h3]
      refine E.agree _ ⟨h1, h2, ?_⟩ h3
      have : k0 * (-p.1) < k * (-p.1) := mul_lt_mul_of_pos_right hk.1 (by linarith)
      exact this.trans_le (not_lt.1 h)
  have Zo : EqOn Z (lift (oV W)) (proj ⁻¹' Uo) := by
    intro p hp
    have hp' := (mo p).1 hp
    have eo : lift (oV W) p = W (p.1, ‖p.2‖) := by simp [lift, oV, Real.sqrt_sq (norm_nonneg _)]
    rw [eo]
    simp only [Z]
    split_ifs with h
    · have h3 : ‖p.2‖ < k1 * (-p.1) :=
        h.trans (mul_lt_mul_of_pos_right hk.2 (neg_pos.2 hp'.2.1))
      rw [hss p hp'.2.1 h3, E.agree _ hp' h3]
    · rfl
  have cover : ∀ p : ℝ × E3, t0 < p.1 → p.1 < 0 → proj p ∈ Ui ∨ proj p ∈ Uo := by
    intro p h1 h2
    by_cases h : ‖p.2‖ < k1 * (-p.1)
    · exact Or.inl ((mi p).2 ⟨h1, h2, h⟩)
    · refine Or.inr ((mo p).2 ⟨h1, h2, ?_⟩)
      exact (mul_lt_mul_of_pos_right E.lt (neg_pos.2 h2)).trans_le (not_lt.1 h)
  have hOi : IsOpen (proj ⁻¹' Ui) := hUi.preimage proj_cont
  have hOo : IsOpen (proj ⁻¹' Uo) := hUo'.preimage proj_cont
  have hsm : ∀ p : ℝ × E3, t0 < p.1 → p.1 < 0 → ContDiffAt ℝ ∞ Z p := by
    intro p h1 h2
    rcases cover p h1 h2 with h | h
    · exact (contDiffAt_inner hG h2).congr_of_eventuallyEq
        (eventually_of_mem (hOi.mem_nhds h) Zi)
    · have h' := (mo p).1 h
      have hx : p.2 ≠ 0 := norm_pos_iff.1 (lt_trans (mul_pos hk0 (neg_pos.2 h2)) h'.2.2)
      refine (contDiffAt_outer hUo E.smooth h' hx).congr_of_eventuallyEq
        (eventually_of_mem (hOo.mem_nhds h) fun q hq => ?_)
      rw [Zo hq]; simp [lift, oV, Real.sqrt_sq (norm_nonneg _)]
  -- the equation
  have Ji := inner_jet (w := w) (U := Ui) (fun q hq => hq.2.1) (fun φ => (d1 φ).hasDerivAt)
    (fun φ => (d2 φ).hasDerivAt)
  have Jo := outer_jet hUo E.smooth
  have inner : ∀ p : ℝ × E3, -1 ≤ p.1 → proj p ∈ Ui →
      Z p ∈ H2 ∧ dt Z p = iVt w G (deriv G) p.1 (‖p.2‖ ^ 2) ∧
        box Z p = -I * HyperbolicWaveMap.dot Z p / ((Z p).im : ℂ) := by
    intro p h1 hp
    obtain ⟨_, h2, h3⟩ := (mi p).1 hp
    have hm := hmem _ _ h2 (norm_nonneg _) h3
    obtain ⟨e0, e1, e2⟩ := hGe _ hm
    have hy : 0 < (G (‖p.2‖ ^ 2 / p.1 ^ 2)).im := e0 ▸ P.upper _ hm
    have ho := P.ode _ hm
    rw [← e0, ← e1, ← e2] at ho
    refine ⟨?_, Ji.eqn hUi Zi hp h1 (inner_eqn h2 hy ho)⟩
    rw [Zi hp]
    show 0 < (mm w p.1 * G _).im
    rw [mm_im]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) w) hy
  have outer : ∀ p : ℝ × E3, -1 ≤ p.1 → proj p ∈ Uo →
      Z p ∈ H2 ∧ dt Z p = dT W (p.1, ‖p.2‖) ∧
        box Z p = -I * HyperbolicWaveMap.dot Z p / ((Z p).im : ℂ) := by
    intro p h1 hp
    have h' := (mo p).1 hp
    have := Jo.eqn hUo' Zo hp h1 (outer_eqn hp.1 (E.eqn _ hp.2))
    simp only [oVt, Real.sqrt_sq (norm_nonneg _)] at this
    refine ⟨?_, this⟩
    rw [Zo hp]; simpa [H2, lift, oV, Real.sqrt_sq (norm_nonneg _)] using E.upper _ h'
  have ht0 : t0 < -1 := E.t0_lt
  have all : ∀ p : ℝ × E3, -1 ≤ p.1 → p.1 < 0 →
      Z p ∈ H2 ∧ box Z p = -I * HyperbolicWaveMap.dot Z p / ((Z p).im : ℂ) := by
    intro p h1 h2
    rcases cover p (ht0.trans_le h1) h2 with h | h
    · exact ⟨(inner p h1 h).1, (inner p h1 h).2.2⟩
    · exact ⟨(outer p h1 h).1, (outer p h1 h).2.2⟩
  -- rate at the origin
  have h0m : (0:ℝ) ∈ Icc 0 (1 + η) := ⟨le_rfl, by linarith [P.pos_η]⟩
  have hy0 : 0 < (G 0).im := (hGe 0 h0m).1 ▸ P.upper 0 h0m
  have hn0 : 0 < ‖G 0‖ := norm_pos_iff.2 fun h => by simp [h] at hy0
  have hrate : ∀ t ∈ Ico (-1 : ℝ) 0,
      hNorm (Z (t, 0)) (dt Z (t, 0)) = w * ‖G 0‖ / (G 0).im / (-t) := by
    rintro t ⟨h1, h2⟩
    have hp : proj (t, 0) ∈ Ui := (mi _).2 ⟨ht0.trans_le h1, h2, by
      simpa using mul_pos hk1 (neg_pos.2 h2)⟩
    rw [(inner _ h1 hp).2.1, Zi hp]
    have hm : 0 < (-t) ^ w := Real.rpow_pos_of_pos (by linarith) w
    simp only [hNorm, lift, iVt, iA, iV, norm_zero]
    rw [mm_im]
    simp only [mm, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hm]
    simp [abs_of_pos P.pos_w, abs_of_neg h2]
    have := h2.ne
    field_simp
  -- data
  have hrad : ∀ (x y : E3), ‖x‖ = ‖y‖ → Z (-1, x) = Z (-1, y) ∧ dt Z (-1, x) = dt Z (-1, y) := by
    intro x y hxy
    have hpr : proj (-1, x) = proj (-1, y) := by simp [proj, hxy]
    rcases cover (-1, x) ht0 (by norm_num) with h | h
    · have h' : proj (-1, y) ∈ Ui := hpr ▸ h
      rw [(inner _ le_rfl h).2.1, (inner _ le_rfl h').2.1, Zi h, Zi h']
      simp [lift, hxy]
    · have h' : proj (-1, y) ∈ Uo := hpr ▸ h
      rw [(outer _ le_rfl h).2.1, (outer _ le_rfl h').2.1, Zo h, Zo h']
      simp [lift, hxy]
  have hsm1 : ∀ x : E3, ContDiffAt ℝ ∞ Z (-1, x) := fun x => hsm _ ht0 (by norm_num)
  have hZ : IsWaveMap 0 Z :=
    ⟨fun p hp => (hsm p (ht0.trans_le hp.1.1) hp.1.2).contDiffWithinAt, all⟩
  refine ⟨fun x => Z (-1, x), fun x => dt Z (-1, x), w * ‖G 0‖ / (G 0).im, Z, w,
    fun z => g (z ^ 2), ?_, ?_, fun x => (all _ le_rfl (by norm_num)).1,
    fun x y h => (hrad x y h).1, fun x y h => (hrad x y h).2, ⟨max R k1, c, ?_⟩,
    by have := P.pos_w; positivity, hZ,
    fun x => ⟨rfl, rfl⟩, hrate, WaveUniq.agree hZ fun x => ⟨rfl, rfl⟩,
    fun T hT => WaveUniq.no_wave_map_beyond hZ (fun x => ⟨rfl, rfl⟩) hT
      (no_extension (by have := P.pos_w; positivity) hT hrate),
    fun T hT => no_extension (by have := P.pos_w; positivity) hT hrate,
    P.pos_w, ?_, ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun x =>
      (hsm1 x).comp x (contDiffAt_const.prodMk contDiffAt_id)
  · have : (fun x => dt Z (-1, x)) = fun x => fderiv ℝ Z (-1, x) (1, 0) :=
      funext fun x => dt_eq_fderiv le_rfl ((hsm1 x).differentiableAt (by simp))
    rw [this]
    exact contDiff_iff_contDiffAt.2 fun x =>
      (((hsm1 x).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
  · intro x hx
    have hxR : R < ‖x‖ := (le_max_left _ _).trans_lt hx
    have hxk : k1 < ‖x‖ := (le_max_right _ _).trans_lt hx
    have hd : ((-1:ℝ), ‖x‖) ∈ extDom t0 k0 := ⟨ht0, by norm_num, by
      show k0 * -(-1) < ‖x‖; linarith [E.lt]⟩
    have hp := (mo (-1, x)).2 hd
    refine ⟨?_, ?_⟩
    · show Z (-1, x) = c
      rw [Zo hp]; simpa [lift, oV, Real.sqrt_sq (norm_nonneg _)] using
        E.const _ hd (show R < ‖x‖ - -1 by linarith)
    · show dt Z (-1, x) = 0
      rw [(outer _ le_rfl hp).2.1]
      have hev : (fun t => W (t, ‖x‖)) =ᶠ[𝓝 (-1:ℝ)] fun _ => c := by
        have a1 : ∀ᶠ t in 𝓝 (-1:ℝ), ((t, ‖x‖) : ℝ × ℝ) ∈ extDom t0 k0 :=
          (by fun_prop : Continuous fun t : ℝ => ((t, ‖x‖) : ℝ × ℝ)).continuousAt.eventually_mem
            (hUo.mem_nhds hd)
        have a2 : ∀ᶠ t in 𝓝 (-1:ℝ), R < ‖x‖ - t :=
          continuousAt_const.eventually_lt (by fun_prop) (by linarith)
        filter_upwards [a1, a2] with t ht ht' using E.const _ ht ht'
      show deriv (fun t => W (t, ‖x‖)) (-1) = 0
      rw [hev.deriv_eq, deriv_const]
  · intro z hz
    exact P.upper _ ⟨sq_nonneg z, by nlinarith [hz.1, hz.2, P.pos_η]⟩
  · rintro t ⟨h1, h2⟩ x hx
    have hlt : ‖x‖ < k1 * (-t) :=
      hx.trans_lt (lt_mul_of_one_lt_left (by linarith) (E.one_le.trans_lt E.lt))
    rw [Zi ((mi (t, x)).2 ⟨ht0.trans_le h1, h2, hlt⟩), hss (t, x) h2 hlt]
    simp [selfSim, div_pow]

end

end WaveMapProof.Frame
end

end
