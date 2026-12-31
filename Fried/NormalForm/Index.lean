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

public import Fried.NormalForm.Turns
public import Fried.Invariance.Orient

/-! The transition from the coordinates of a tile to those of an annulus preserves orientation. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth Fried.Growth.Tile
open Fried.Invariance (Cov Deck pr pr_smul exists_smul above pr_above smul_inj lift_unique
  finite_smul_inter)

noncomputable section
open Classical

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

open Fried.Thurston (Wind cplx continuous_cplx continuous_ofC tau)
open Fried.Invariance (SEmb SPos SPosAt sinv rect isOpen_rect isPreconnected_rect Covered CEmb PEmb)

/-! ### The boundary of the square winds once around interior points -/

lemma nz_br (j : ℤ) {γ : ℝ → ℂ} (hc : Continuous γ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t * Complex.exp (-qt j)).re) : NZ γ :=
  ⟨hc.continuousOn, fun t ht => ne_of_re (h t ht)⟩

lemma wind_bl_one {p : Plane} (hp : p ∈ openSq) : Wind (fun t => cplx (bl t) - cplx p) 1 := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
  let f : Plane → ℂ := fun q => cplx q - cplx p
  have cf : Continuous f := continuous_cplx.sub continuous_const
  have r0 : ∀ u, 0 < (f (u, 0) * Complex.exp (-qt (-1))).re := fun u => by
    rw [re_qm1]; simpa [f, cplx] using b1
  have r1 : ∀ u, 0 < (f (1, u) * Complex.exp (-qt 0)).re := fun u => by
    rw [re_q0]; simpa [f, cplx] using a2
  have r2 : ∀ u, 0 < (f (u, 1) * Complex.exp (-qt 1)).re := fun u => by
    rw [re_q1]; simpa [f, cplx] using b2
  have r3 : ∀ u, 0 < (f (0, u) * Complex.exp (-qt 2)).re := fun u => by
    rw [exp_neg_qt 2 2 (-1) rfl, exp_qt_two]; simpa [f, cplx] using a1
  have c0 : Continuous fun u => f (u, 0) := by fun_prop
  have c1 : Continuous fun u => f (1, u) := by fun_prop
  have c2 : Continuous fun u => f (1 - u, 1) := by fun_prop
  have c3 : Continuous fun u => f (0, 1 - u) := by fun_prop
  refine wind_bl (f := f) (nz_br _ c0 fun u _ => r0 u) (nz_br _ c1 fun u _ => r1 u)
    (nz_br _ c2 fun u _ => r2 _) (nz_br _ c3 fun u _ => r3 _) ?_
  rw [dlog_br _ c0.continuousOn fun u _ => r0 u, dlog_br _ c1.continuousOn fun u _ => r1 u,
    dlog_br _ c2.continuousOn fun u _ => r2 _, dlog_br _ c3.continuousOn fun u _ => r3 _]
  simp only [sub_zero, sub_self]
  have e := br_add (-1) 1 (f (0, 0))
  rw [show (-1 : ℤ) + 4 * 1 = 3 from rfl] at e
  have r4 : 0 < (f (0, 0) * Complex.exp (-qt 3)).re := by
    rw [exp_neg_qt 3 1 (-1) rfl, exp_qt_one]; simpa [f, cplx] using b1
  rw [br_eq (i := -1) (j := 0) (by norm_num) (r0 1) (r1 0),
    br_eq (i := 0) (j := 1) (by norm_num) (r1 1) (r2 1),
    br_eq (i := 1) (j := 2) (by norm_num) (r2 0) (r3 1),
    br_eq (i := 2) (j := 3) (by norm_num) (r3 0) r4, e]
  ring

lemma cplx_mix (r : ℝ) (p q : Plane) : cplx (mix r p q) = cplx p + r * (cplx q - cplx p) := by
  apply Complex.ext <;> simp [mix, lerp, cplx]

/-- A map of degree one near `p` sends small shrunken copies of the boundary to loops winding
once. -/
lemma exists_wind_shrink {g : ℂ → ℂ} {U : Set ℂ} {p : Plane} (hp : p ∈ openSq) (E : CEmb g U)
    (hd : Invariance.CDeg g U (cplx p) 1) {W : Set Plane} (hW : W ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, mix r p (bl t) ∈ W) ∧
      Wind (fun t => g (cplx (mix r p (bl t))) - g (cplx p)) 1 := by
  obtain ⟨a, ha, Ea, hda⟩ := E.shrink hd (Thurston.pre_ofC_nhds hW)
  set r := min 1 (Real.exp a / 2) with hr
  have hr0 : 0 < r := lt_min one_pos (half_pos (Real.exp_pos a))
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖(r : ℂ) * (cplx (bl t) - cplx p)‖ ≤ Real.exp a := fun t ht => by
    obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, -⟩ := bl_mem ht
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
    have : ‖cplx (bl t) - cplx p‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have x : |(cplx (bl t) - cplx p).re| ≤ 1 := abs_le.2 ⟨by simp [cplx]; linarith, by simp [cplx]; linarith⟩
      have y : |(cplx (bl t) - cplx p).im| ≤ 1 := abs_le.2 ⟨by simp [cplx]; linarith, by simp [cplx]; linarith⟩
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have := min_le_right 1 (Real.exp a / 2)
    nlinarith
  have hw : Wind (fun t => (r : ℂ) * (cplx (bl t) - cplx p)) 1 := by
    obtain ⟨ℓ, c, h1, h2⟩ := wind_bl_one hp
    refine ⟨fun t => Real.log r + ℓ t, by fun_prop, fun t ht => ?_, by simp only; rw [h2]; ring⟩
    rw [Complex.exp_add, h1 t ht, ← Complex.ofReal_exp, Real.exp_log hr0]
  refine ⟨r, hr0, min_le_left _ _, fun t ht => ?_, ?_⟩
  · have := (ha (Thurston.mem_disc.2 (hb t ht))).2
    rwa [mem_preimage, ← cplx_mix] at this
  · have := Ea.wind_map hda hw hb
    rw [one_mul] at this
    exact this.congr fun t _ => by rw [cplx_mix]

/-! ### Oriented charts of cells and annuli -/

lemma spos_cell (q : Q) : SPos (fun z => R.cell q (ofC z)) (rect 0 1 0 1) := by
  have P := param_cell R q
  have hm : ∀ z ∈ rect 0 1 0 1, ofC z ∈ openSq := fun z hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
  have E : SEmb (fun z => R.cell q (ofC z)) (rect 0 1 0 1) :=
    ⟨isOpen_rect _ _ _ _, P.cont.comp continuous_ofC.continuousOn hm,
      fun z hz w hw e => congrArg cplx (P.inj (hm z hz) (hm w hw) e)⟩
  have hp : cplx (1 / 2, 1 / 2) ∈ rect 0 1 0 1 := by norm_num [rect, cplx]
  obtain ⟨e, he, hs, ho⟩ := R.oriented q
  refine SPos.of_one E (isPreconnected_rect _ _ _ _) (p := cplx (1 / 2, 1 / 2)) ⟨e, he, hs, ?_⟩
  exact (deg_move (P.locEmb e) (Thurston.locDeg_of_orient ho) .rfl
    ((E.param.isOpen_seen e).mem_nhds ⟨hp, hs⟩)).orient

/-- The annulus in `ℂ` coordinates. -/
def annC (N : Annulus S) (z : ℂ) : S := Ann.P N z.re z.im

lemma semb_ann (N : Annulus S) {a b : ℝ} (hab : b - a ≤ 1) : SEmb (annC N) (rect a b 0 1) := by
  refine ⟨isOpen_rect _ _ _ _, (by unfold annC; fun_prop : Continuous (annC N)).continuousOn,
    fun z hz w hw e => ?_⟩
  obtain ⟨e1, e2⟩ := Ann.P_inj N hz.2.2 hw.2.2 e
  obtain ⟨n, hn⟩ := coe_eq_coe.1 e2
  have hn0 : n = 0 := by
    obtain ⟨z1, z2, -⟩ := hz; obtain ⟨w1, w2, -⟩ := hw
    have h1 : (n : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  exact Complex.ext (by rw [hn, hn0]; simp) e1




/-- The point at which the annulus is known to be positive, read in a window. -/
lemma spos_ann0 (N : Annulus S) : ∃ p ∈ openStrip,
    SPos (annC N) (rect (p.1 - 1 / 2) (p.1 + 1 / 2) 0 1) := by
  obtain ⟨p, hp, e, he, hs, r, hr, hU, hw⟩ := N.oriented
  have hr2 : r < 1 / 2 := by
    have h1 : (p + (0, r)).2 ∈ Ioo (0 : ℝ) 1 := (hU (0, r) (by simp)).1
    have h2 : (p + (0, -r)).2 ∈ Ioo (0 : ℝ) 1 := (hU (0, -r) (by simp)).1
    simp only [Prod.snd_add] at h1 h2
    linarith [h1.2, h2.1]
  let W := rect (p.1 - 1 / 2) (p.1 + 1 / 2) 0 1
  have E : SEmb (annC N) W := semb_ann N (by linarith)
  have hP : ∀ z : ℂ, z.im ∈ Ioo (0 : ℝ) 1 → annC N z = N.param (ofC z) := fun z hz =>
    Ann.P_eq N _ (Ioo_subset_Icc_self hz)
  have hpW : cplx p ∈ W := ⟨by simp [cplx], by simp [cplx], hp⟩
  have hsub : ∀ z ∈ Metric.closedBall (cplx p) (Real.exp (Real.log r)),
      z ∈ W ∧ ofC z ∈ seen e N.param openStrip := fun z hz => by
    have h1 := (Thurston.disc_iff hr).1 hz
    have h2 : ‖z - cplx p‖ ≤ r := by rwa [Real.exp_log hr, Metric.mem_closedBall, dist_eq_norm] at hz
    have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans h2)
    have h4 := hU _ h1
    rw [Thurston.ofC_sub, Thurston.ofC_cplx, add_sub_cancel] at h4
    simp only [Complex.sub_re, cplx] at h3
    exact ⟨⟨by linarith, by linarith, h4.1⟩, h4⟩
  have C := E.cemb e
  have hdisc : Metric.closedBall (cplx p) (Real.exp (Real.log r)) ⊆ Invariance.seenC e (annC N) W :=
    fun z hz => ⟨(hsub z hz).1, by rw [mem_preimage, hP z (hsub z hz).1.2.2]; exact (hsub z hz).2.2⟩
  have hd : Thurston.Deg (Invariance.inChart e (annC N)) (cplx p) (Real.log r) 1 :=
    (Thurston.wind_of_windsOnce hw).congr fun t _ => by
      have m := hdisc (Thurston.circ_mem (cplx p) (Real.log r) 1 t)
      simp only [Invariance.inChart]
      rw [hP _ m.1.2.2, hP _ hpW.2.2, Thurston.circ_eq r t hr]
      rfl
  exact ⟨p, hp, SPos.of_one E (isPreconnected_rect _ _ _ _)
    (SEmb.pos_of_deg (p := cplx p) he (by rw [hP _ hpW.2.2]; exact hs) (CEmb.of_deg hdisc hd))⟩

/-- Near every `θ` there is a positively oriented window of the annulus. -/
lemma exists_spos_ann (N : Annulus S) (θ : ℝ) :
    ∃ a b : ℝ, a < θ ∧ θ < b ∧ SPos (annC N) (rect a b 0 1) := by
  obtain ⟨p, hp, G⟩ := spos_ann0 N

  obtain ⟨n, hn⟩ : ∃ n : ℤ, |θ - p.1 - n| ≤ 1 / 2 := ⟨_, abs_sub_round _⟩
  obtain ⟨q1, q2⟩ := abs_le.1 hn
  obtain ⟨c, hc⟩ : ∃ c, c = (θ + (p.1 + n)) / 2 := ⟨_, rfl⟩
  have E := semb_ann N (a := c - 2 / 5) (b := c + 2 / 5) (by linarith)
  have A : PEmb (fun z => 1 * z + ((-n : ℤ) : ℂ)) (rect (p.1 + n - 1 / 10) (p.1 + n + 1 / 10) 0 1) :=
    PEmb.affine (isOpen_rect _ _ _ _) _ one_ne_zero
  have H : SPos (fun z => annC N (1 * z + ((-n : ℤ) : ℂ)))
      (rect (p.1 + n - 1 / 10) (p.1 + n + 1 / 10) 0 1) := G.comp A fun z hz => by
    obtain ⟨h1, h2, h3, h4⟩ := hz
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have H' : SPos (annC N) (rect (p.1 + n - 1 / 10) (p.1 + n + 1 / 10) 0 1) := H.congr fun z _ => by
    simp only [annC, one_mul, Complex.add_re, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, add_zero, Ann.P_add_int]
  have h0 : cplx (p.1 + n, p.2) ∈ rect (p.1 + n - 1 / 10) (p.1 + n + 1 / 10) 0 1 :=
    ⟨by simp [cplx], by simp [cplx], hp⟩
  refine ⟨c - 2 / 5, c + 2 / 5, by linarith, by linarith,
    SPos.of_comp E (isPreconnected_rect _ _ _ _)
      ⟨CEmb.ident H'.isOpen, fun z hz => (CEmb.ident H'.isOpen).deg_id hz .rfl⟩
      (fun z hz => ⟨by simp only [id]; linarith [hz.1], by simp only [id]; linarith [hz.2.1], hz.2.2⟩)
      H' h0⟩


/-- **Index one.** Let `f` be a field on an unturned tile with a single zero at the interior
point `p`. If near `p` the field is, up to a nonzero complex factor, the displacement in the
coordinates of an annulus, then `f` winds once around the tile. -/
lemma wind_index (N : Annulus S) {T : Tile R} (hT : T.x.2 = false) {p : Plane} (hp : p ∈ openSq)
    {f : Plane → ℂ} (hc : Continuous f) (hne : ∀ q ∈ unitSq, q ≠ p → f q ≠ 0)
    {θ t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hpt : pr (T.f p) = Ann.P N θ t)
    {σ : ℂ} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 < ε) {W : Set Plane} (hWp : W ∈ 𝓝 p)
    (hf : ∀ q ∈ openSq, q ∈ W → ∀ w : ℂ, w.im ∈ Ioo (0 : ℝ) 1 → |w.re - θ| < ε →
      pr (T.f q) = annC N w → f q = σ * (w - cplx (θ, t))) :
    Wind (fun s => f (bl s)) 1 := by
  have hcell : ∀ q ∈ unitSq, pr (T.f q) = R.cell T.x.1 q := fun q hq => by
    rw [T.proj' hq, HalfRealization.pt, HalfGluing.unturn, hT]; rfl
  obtain ⟨a, b, ha, hb, G⟩ := exists_spos_ann N θ
  have H := spos_cell (R := R) T.x.1
  have A := G.trans H
  let g : ℂ → ℂ := fun z => sinv (annC N) (rect a b 0 1) (R.cell T.x.1 (ofC z))
  have hθ : cplx (θ, t) ∈ rect a b 0 1 := ⟨ha, hb, ht⟩
  have e0 : R.cell T.x.1 p = annC N (cplx (θ, t)) := (hcell p (sq_sub hp)).symm.trans hpt
  have hpV : cplx p ∈ rect 0 1 0 1 ∩ (fun z => R.cell T.x.1 (ofC z)) ⁻¹' (annC N '' rect a b 0 1) :=
    ⟨⟨hp.1.1, hp.1.2, hp.2⟩, _, hθ, e0.symm⟩
  have g0 : g (cplx p) = cplx (θ, t) := by
    change sinv _ _ (R.cell T.x.1 p) = _; rw [e0]; exact G.sinv_apply hθ
  let O : Set ℂ := (rect 0 1 0 1 ∩ (fun z => R.cell T.x.1 (ofC z)) ⁻¹'
    (annC N '' rect a b 0 1)) ∩ {z | |(g z).re - θ| < ε}
  have hO : O ∈ 𝓝 (cplx p) := by
    refine inter_mem (A.isOpen.mem_nhds hpV) ?_
    have : ContinuousAt g (cplx p) := A.cont.continuousAt (A.isOpen.mem_nhds hpV)
    refine this.eventually (p := fun w => |w.re - θ| < ε) ?_
    refine (isOpen_lt (f := fun w : ℂ => |w.re - θ|) (by fun_prop) continuous_const).mem_nhds ?_
    rw [g0]; simpa [cplx] using hε
  obtain ⟨r, hr, hr1, hW, hw⟩ := exists_wind_shrink hp A.toCEmb (A.deg _ hpV)
    (W := cplx ⁻¹' O ∩ W) (inter_mem (continuous_cplx.continuousAt.preimage_mem_nhds hO) hWp)
  refine wind_bl_shrink hc hp hne hr hr1 ?_
  have hw' : Wind (fun s => σ * (g (cplx (mix r p (bl s))) - g (cplx p))) 1 := by
    obtain ⟨ℓ, c, h1, h2⟩ := hw
    refine ⟨fun s => Complex.log σ + ℓ s, by fun_prop, fun s hs => ?_, by simp only; rw [h2]; ring⟩
    rw [Complex.exp_add, h1 s hs, Complex.exp_log hσ]
  refine hw'.congr fun s hs => ?_
  obtain ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ := hW s hs
  have hq : mix r p (bl s) ∈ openSq := ⟨⟨m1.1, m1.2.1⟩, m1.2.2⟩
  rw [g0]
  exact hf _ hq m4 _ (SEmb.sinv_mem m2).2.2 m3 ((hcell _ (sq_sub hq)).trans (SEmb.apply_sinv m2).symm)

end
end Fried.NormalForm
