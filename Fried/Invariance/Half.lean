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

public import Fried.Invariance.Cap

/-! More criteria for degree one, and transitions between half-plane charts. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar continuous_polar norm_polar exists_polar)
open Fried.Thurston (cplx continuous_cplx continuous_ofC Wind LoopHom Emb Deg IsLoop tau)

noncomputable section

lemma wind_cmul {γ : ℝ → ℂ} {n : ℤ} (h : Wind γ n) {c : ℂ} (hc : c ≠ 0) :
    Wind (fun t => c * γ t) n := by
  obtain ⟨ℓ, h1, h2, h3⟩ := h
  exact ⟨fun t => Complex.log c + ℓ t, continuous_const.add h1,
    fun t ht => by simp only [Complex.exp_add, Complex.exp_log hc, h2 t ht], by simp only [h3]; ring⟩

/-- A map whose displacements are closer to `c • v` than `‖c v‖` has degree one. -/
lemma CEmb.deg_of_close {g : ℂ → ℂ} {U : Set ℂ} {p c : ℂ} (E : CEmb g U) (hp : p ∈ U)
    (hc : c ≠ 0) (h : ∀ᶠ v in 𝓝 (0 : ℂ), v ≠ 0 → ‖g (p + v) - g p - c * v‖ < ‖c * v‖) :
    CDeg g U p 1 := by
  have : Tendsto (fun z => z - p) (𝓝 p) (𝓝 0) := by
    simpa using (continuous_sub_right p).tendsto p
  obtain ⟨a, ha, F⟩ := E.exists_disc hp (this.eventually h)
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖Thurston.circ a 1 t‖ ≤ Real.exp a :=
    fun t _ => (Thurston.norm_circ a 1 t).le
  have L : IsLoop fun t => c * Thurston.circ a 1 t :=
    ⟨(continuous_const.mul (Thurston.continuous_circ a 1)).continuousOn,
      fun t _ => mul_ne_zero hc (Thurston.circ_ne a 1 t), by simp [Thurston.circ_closed]⟩
  refine of_deg (ha.trans inter_subset_left) (wind_of_seg (wind_cmul (Thurston.wind_circ a 1) hc)
    L (F.isLoop (Thurston.isLoop_circ a 1) hb) fun t ht s hs e => ?_)
  have h1 := (ha (Thurston.circ_mem p a 1 t)).2
  simp only [mem_setOf_eq, add_sub_cancel_left] at h1
  have h2 := h1 (Thurston.circ_ne a 1 t)
  have h3 : ‖c * Thurston.circ a 1 t‖ =
      s * ‖g (p + Thurston.circ a 1 t) - g p - c * Thurston.circ a 1 t‖ := by
    conv_lhs => rw [eq_neg_of_add_eq_zero_left e]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  rw [h3] at h2
  exact absurd (mul_le_of_le_one_left (norm_nonneg _) hs.2) (not_le.2 h2)

lemma CEmb.deg_of_affine {g : ℂ → ℂ} {U : Set ℂ} {p c : ℂ} (E : CEmb g U) (hp : p ∈ U)
    (hc : c ≠ 0) (h : ∀ᶠ v in 𝓝 (0 : ℂ), g (p + v) - g p = c * v) : CDeg g U p 1 :=
  E.deg_of_close hp hc (h.mono fun v hv h0 => by
    rw [hv, sub_self, norm_zero]; exact norm_pos_iff.2 (mul_ne_zero hc h0))

lemma CEmb.deg_exp_mul {g : ℂ → ℂ} {U : Set ℂ} {p c : ℂ} (E : CEmb g U) (hp : p ∈ U)
    (hc : c ≠ 0) (h : ∀ z, g z = Complex.exp (c * z)) : CDeg g U p 1 := by
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine E.deg_of_close hp (mul_ne_zero (Complex.exp_ne_zero (c * p)) hc) ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) (one_div_pos.2 hc')] with v hv h0
  rw [mem_ball_zero_iff, lt_div_iff₀ hc', mul_comm, ← norm_mul] at hv
  have hv' : 0 < ‖c * v‖ := norm_pos_iff.2 (mul_ne_zero hc h0)
  rw [h, h, show Complex.exp (c * (p + v)) - Complex.exp (c * p) - Complex.exp (c * p) * c * v =
    Complex.exp (c * p) * (Complex.exp (c * v) - 1 - c * v) by
      rw [mul_add, Complex.exp_add]; ring, mul_assoc, norm_mul, norm_mul (Complex.exp (c * p))]
  refine mul_lt_mul_of_pos_left ((Complex.norm_exp_sub_one_sub_id_le hv.le).trans_lt ?_)
    (norm_pos_iff.2 (Complex.exp_ne_zero _))
  nlinarith

/-! ### Transitions between half-plane charts -/

lemma tendsto_upAt_add (x t : ℝ) : Tendsto (fun z : ℂ => z + t) (upAt x) (upAt (x + t)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_add_const (t : ℂ)).tendsto (x : ℂ))
    rw [← Complex.ofReal_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [upper] using hz

lemma tendsto_upAt_sub (x t : ℝ) : Tendsto (fun z : ℂ => z - t) (upAt (x + t)) (upAt x) := by
  have := tendsto_upAt_add (x + t) (-t)
  simpa [sub_eq_add_neg] using this

/-- Two embeddings of half-plane neighborhoods inducing the same filters along the axis
differ by a map of degree one. -/
lemma exists_trans_deg {f k : ℂ → ℂ} {U V : Set ℂ} (F : CEmb f U) (K : CEmb k V) {t ε : ℝ}
    (hε : 0 < ε) (hU : rect (t - ε) (t + ε) 0 ε ⊆ U) (hV : rect (t - ε) (t + ε) 0 ε ⊆ V)
    (hside : ∀ x ∈ Ioo (t - ε) (t + ε), map k (upAt x) = map f (upAt x)) :
    ∃ z ∈ V, k z ∈ f '' U ∧
      CDeg (fun w => cinv f U (k w)) (V ∩ k ⁻¹' (f '' U)) z 1 := by
  set B := rect (t - ε) (t + ε) 0 ε
  have FB : CEmb f B := F.mono (isOpen_rect _ _ _ _) hU
  have memB : ∀ x ∈ Ioo (t - ε) (t + ε), B ∈ upAt x := fun x hx => rect_mem_upAt hx hε
  have tmem : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have h1 : ∀ᶠ w in upAt t, k w ∈ f '' B := by
    have : f '' B ∈ map k (upAt t) := by
      rw [hside t tmem]; exact image_mem_map (memB t tmem)
    exact this
  obtain ⟨δ, hδ, hsub⟩ := exists_rect_of_mem_upAt (inter_mem h1 (memB t tmem))
  set r := min δ ε / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min hδ hε)
  have hrδ : r < δ := by linarith [min_le_left δ ε]
  have hrε : r < ε := by linarith [min_le_right δ ε]
  have inR : ∀ z : ℂ, ‖z‖ ≤ r → (-r ≤ z.re ∧ z.re ≤ r) ∧ (-r ≤ z.im ∧ z.im ≤ r) := fun z hz =>
    ⟨abs_le.1 ((Complex.abs_re_le_norm z).trans hz), abs_le.1 ((Complex.abs_im_le_norm z).trans hz)⟩
  have hbox : ∀ z : ℂ, ‖z‖ ≤ r → 0 < z.im → k (z + t) ∈ f '' B ∧ z + t ∈ B := fun z hz hu => by
    obtain ⟨a1, a2⟩ := inR z hz
    refine hsub ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have hx : ∀ z : ℂ, ‖z‖ ≤ r → z.re + t ∈ Ioo (t - ε) (t + ε) := fun z hz => by
    obtain ⟨a1, -⟩ := inR z hz
    exact ⟨by linarith, by linarith⟩
  let φ : ℂ → ℂ := fun z => if 0 < z.im then cinv f B (k (z + t)) - t else z
  have φhi : ∀ z : ℂ, 0 < z.im → φ z = cinv f B (k (z + t)) - t := fun z h => if_pos h
  have φlo : ∀ z : ℂ, z.im ≤ 0 → φ z = z := fun z h => if_neg (not_lt.2 h)
  have φup : ∀ z : ℂ, ‖z‖ ≤ r → 0 < z.im → 0 < (φ z).im := fun z hz h => by
    rw [φhi z h]; simpa using (CEmb.cinv_mem (hbox z hz h).1).2.2.1
  have cadd : Continuous fun z : ℂ => z + t := continuous_add_const _
  have csub : Continuous fun z : ℂ => z - t := continuous_sub_right _
  have H : HalfEmb φ r := by
    refine ⟨hr0, fun z hz => ?_, fun z hz w hw e => ?_, fun z _ h => φlo z h.le, φup⟩
    · rcases hz.2.eq_or_lt with h0 | h0
      · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [← h0]
        rw [ContinuousWithinAt, φlo z h0.ge]
        intro W hW
        obtain ⟨O, hOW, hO, hzO⟩ := _root_.mem_nhds_iff.1 hW
        have h2 : ∀ᶠ w in upAt (z.re + t), k w ∈ f '' ((fun w => w - t) ⁻¹' O ∩ B) := by
          have : f '' ((fun w => w - t) ⁻¹' O ∩ B) ∈ map k (upAt (z.re + t)) := by
            rw [hside _ (hx z hz.1)]
            refine image_mem_map (inter_mem ?_ (memB _ (hx z hz.1)))
            have : O ∈ 𝓝 (((z.re + t : ℝ) : ℂ) - t) := by
              rw [Complex.ofReal_add, add_sub_cancel_right, ← hz']; exact hO.mem_nhds hzO
            exact nhdsWithin_le_nhds (csub.continuousAt.preimage_mem_nhds this)
          exact this
        obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
          ((tendsto_upAt_add z.re t).eventually h2)
        rw [← hz'] at hN
        rw [mem_map]
        filter_upwards [nhdsWithin_le_nhds hN, nhdsWithin_le_nhds (hO.mem_nhds hzO)] with w hwN hwO
        by_cases hw : 0 < w.im
        · obtain ⟨u, hu, e⟩ := hNs ⟨hwN, hw⟩
          change φ w ∈ W
          rw [φhi w hw, ← e, FB.cinv_apply hu.2]; exact hOW hu.1
        · change φ w ∈ W
          rw [φlo w (not_lt.1 hw)]; exact hOW hwO
      · refine ContinuousAt.continuousWithinAt ?_
        obtain ⟨b1, b2⟩ := hbox z hz.1 h0
        have c1 : ContinuousAt (fun w : ℂ => k (w + t)) z :=
          ContinuousAt.comp (g := k) (K.cont.continuousAt (K.isOpen.mem_nhds (hV b2)))
            cadd.continuousAt
        have c2 : ContinuousAt (fun w : ℂ => cinv f B (k (w + t)) - t) z :=
          (ContinuousAt.comp (g := cinv f B) (f := fun w : ℂ => k (w + t))
            (FB.inv.cont.continuousAt (FB.isOpen_image.mem_nhds b1)) c1).sub continuousAt_const
        exact c2.congr (mem_of_superset (isOpen_upper.mem_nhds h0) fun w hw => (φhi w hw).symm)
    · rcases hz.2.eq_or_lt with h0 | h0 <;> rcases hw.2.eq_or_lt with h0' | h0'
      · rwa [φlo z h0.ge, φlo w h0'.ge] at e
      · have := φup w hw.1 h0'; rw [← e, φlo z h0.ge] at this; linarith
      · have := φup z hz.1 h0; rw [e, φlo w h0'.ge] at this; linarith
      · rw [φhi z h0, φhi w h0'] at e
        exact add_right_cancel (K.inj (hV (hbox z hz.1 h0).2) (hV (hbox w hw.1 h0').2)
          (FB.inv.inj (hbox z hz.1 h0).1 (hbox w hw.1 h0').1 (sub_left_injective e)))
  obtain ⟨p, hp, hd⟩ := H.cdeg
  have hpr : ‖p‖ ≤ r := (mem_ball_zero_iff.1 hp.1).le
  obtain ⟨b1, b2⟩ := hbox p hpr hp.2
  set D := ball (0 : ℂ) r ∩ upper
  have hD : IsOpen D := isOpen_ball.inter isOpen_upper
  have hDn := hD.mem_nhds hp
  -- `φ = (· - t) ∘ tr ∘ (· + t)`
  let tr : ℂ → ℂ := fun w => cinv f U (k w)
  let D' : Set ℂ := (fun w : ℂ => w - t) ⁻¹' D
  have hD' : IsOpen D' := hD.preimage csub
  have hD'b : ∀ w ∈ D', k w ∈ f '' B ∧ w ∈ B := fun w hw => by
    simpa using hbox (w - t) (mem_ball_zero_iff.1 hw.1).le hw.2
  have T : CEmb tr D' := ⟨hD', F.inv.cont.comp (K.cont.mono fun w hw => hV (hD'b w hw).2)
    fun w hw => image_mono hU (hD'b w hw).1, fun w hw w' hw' e =>
      K.inj (hV (hD'b w hw).2) (hV (hD'b w' hw').2)
        (F.inv.inj (image_mono hU (hD'b w hw).1) (image_mono hU (hD'b w' hw').1) e)⟩
  have A : CEmb (fun w : ℂ => w + t) D := ⟨hD, cadd.continuousOn, (add_left_injective _).injOn⟩
  have Sb : CEmb (fun w : ℂ => w - t) univ :=
    ⟨isOpen_univ, csub.continuousOn, (sub_left_injective).injOn⟩
  have hDs : D ⊆ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} :=
    fun w hw => ⟨(mem_ball_zero_iff.1 hw.1).le, le_of_lt hw.2⟩
  have Φ : CEmb φ D := ⟨hD, H.cont.mono hDs, H.inj.mono hDs⟩
  have dA : CDeg (fun w : ℂ => w + t) D p 1 :=
    A.deg_of_affine hp one_ne_zero (.of_forall fun v => by ring)
  have dS : CDeg (fun w : ℂ => w - t) univ (tr (p + t)) 1 :=
    Sb.deg_of_affine trivial one_ne_zero (.of_forall fun v => by ring)
  have hpD' : p + t ∈ D' := by simpa [D'] using hp
  have TS : CEmb (fun w => tr w - t) D' := T.comp Sb fun _ _ => trivial
  have dTS : CDeg (fun w => tr w - t) D' (p + t) 1 := by
    refine A.deg_of_comp TS hp hpD' dA Φ hd (mem_of_superset hDn fun w hw => ?_)
    have hw' : 0 < w.im := hw.2
    have := CEmb.cinv_mem (hbox w (mem_ball_zero_iff.1 hw.1).le hw').1
    change φ w = cinv f U (k (w + t)) - t
    rw [φhi w hw']
    congr 1
    conv_rhs => rw [← CEmb.apply_cinv (hbox w (mem_ball_zero_iff.1 hw.1).le hw').1]
    rw [F.cinv_apply (hU this)]
  have := T.deg_of_comp' Sb hpD' dS TS dTS .rfl
  exact ⟨p + t, hV b2, image_mono hU b1, T.move this .rfl (mem_of_superset
    (hD'.mem_nhds hpD') fun w hw => ⟨hV (hD'b w hw).2, image_mono hU (hD'b w hw).1⟩)⟩

end
end Fried.Invariance
