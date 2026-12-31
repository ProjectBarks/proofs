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

import all TauCeti.Topology.FilledHull

public import Fried.Invariance.Flank

/-! The region cut off from the unit disc by a crosscut, with a two-sided chart along it. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar continuous_polar norm_polar exists_polar)
open Fried.Thurston (cplx continuous_cplx continuous_ofC tau)
open Fried.Growth (cl cl_mem cl_eq cat cat_apply exists_int_add mem01 mem11)
open TauCeti (filledHull IsJordanCurve)

noncomputable section

/-! ### Schoenflies as a homeomorphism of the plane -/

lemma exists_homeo_fill {γ : ℝ → ℂ} (hc : Continuous γ) (hp : Periodic γ 1)
    (hi : ∀ s t, γ s = γ t → circ s = circ t) :
    ∃ e : ℂ ≃ₜ ℂ, DiscFill γ (filledHull (range γ)) e := by
  obtain ⟨e, he, -, hK⟩ := (isJordanCurve_range hc hp hi).exists_homeomorph_image_sphere
  let f : Circ → Circ := fun u => ⟨e.symm (onCirc γ u), by
    have : onCirc γ u ∈ e '' sphere 0 1 := by rw [he]; exact ⟨_, rfl⟩
    obtain ⟨z, hz, h⟩ := this
    rwa [← h, e.symm_apply_apply]⟩
  have fc : Continuous f := (e.symm.continuous.comp (continuous_onCirc hc hp)).subtype_mk _
  have fi : Injective f := fun u v h => by
    obtain ⟨s, rfl⟩ := circ_surj u
    obtain ⟨t, rfl⟩ := circ_surj v
    have := e.symm.injective (congrArg Subtype.val h)
    rw [onCirc_circ hp, onCirc_circ hp] at this
    exact hi s t this
  have fs : Surjective f := fun w => by
    obtain ⟨t, ht⟩ : e w ∈ range γ := he ▸ mem_image_of_mem e w.2
    exact ⟨circ t, Subtype.ext (by simp [f, onCirc_circ hp, ht])⟩
  let σ : Circ ≃ₜ Circ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fi, fs⟩) fc
  refine ⟨σ.sphereCone.trans e, e.continuous.comp σ.sphereCone.continuous |>.continuousOn,
    fun t => ?_, ?_⟩
  · change e (σ.sphereCone (circ t)) = _
    rw [Homeomorph.sphereCone_apply_coe]
    change e (e.symm (onCirc γ (circ t))) = _
    rw [e.apply_symm_apply, onCirc_circ hp]
  · rw [← hK]; exact e.injective.bijOn_image.comp (σ.bijOn_sphereCone_closedBall 1)

/-! ### Affine reparametrizations -/

/-- The affine map `z ↦ k z + c` with real coefficients. -/
def aff (k c : ℝ) (z : ℂ) : ℂ := (k : ℂ) * z + c

@[simp] lemma aff_re (k c : ℝ) (z : ℂ) : (aff k c z).re = k * z.re + c := by simp [aff]
@[simp] lemma aff_im (k c : ℝ) (z : ℂ) : (aff k c z).im = k * z.im := by simp [aff]
lemma aff_real (k c t : ℝ) : aff k c t = ((k * t + c : ℝ) : ℂ) := by simp [aff]
lemma continuous_aff (k c : ℝ) : Continuous (aff k c) := by unfold aff; fun_prop

lemma pemb_aff {k : ℝ} (hk : k ≠ 0) (c : ℝ) {U : Set ℂ} (hU : IsOpen U) : PEmb (aff k c) U :=
  PEmb.affine hU c (by exact_mod_cast hk)

lemma map_aff {k : ℝ} (hk : 0 < k) (c t : ℝ) : map (aff k c) (upAt t) = upAt (k * t + c) := by
  rw [← map_add_upAt, ← map_mul_upAt hk, Filter.map_map]; rfl

lemma map_comp_aff {X : Type} (f : ℂ → X) {k : ℝ} (hk : 0 < k) (c t : ℝ) :
    map (fun z => f (aff k c z)) (upAt t) = map f (upAt (k * t + c)) := by
  rw [← map_aff hk, Filter.map_map]; rfl

lemma aff_mapsTo {k c a b a' b' : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (h1 : a' ≤ k * a + c)
    (h2 : k * b + c ≤ b') : MapsTo (aff k c) (crect a b 0 1) (crect a' b' 0 1) := fun z hz => by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aff_re, aff_im]
  · nlinarith [hz.1]
  · nlinarith [hz.2.1]
  · exact mul_nonneg hk.le hz.2.2.1
  · nlinarith [hz.2.2.2]

lemma aff_mapsTo' {k c a b a' b' : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (h1 : a' ≤ k * a + c)
    (h2 : k * b + c ≤ b') : MapsTo (aff k c) (rect a b 0 1) (rect a' b' 0 1) := fun z hz => by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aff_re, aff_im]
  · nlinarith [hz.1]
  · nlinarith [hz.2.1]
  · exact mul_pos hk hz.2.2.1
  · nlinarith [hz.2.2.2]

lemma aff_inj {k : ℝ} (hk : k ≠ 0) (c : ℝ) : Injective (aff k c) := fun z w e =>
  (pemb_aff hk c isOpen_univ).inj trivial trivial e

/-- Reparametrize a flank by an increasing affine map. -/
lemma Flank.aff {X : Type} [TopologicalSpace X] {γ γ' : ℝ → X} {a b a' b' k c : ℝ} {f : ℂ → X}
    (F : Flank γ a' b' f) (hab : a < b) (hk : 0 < k) (hk1 : k ≤ 1) (h1 : a' ≤ k * a + c)
    (h2 : k * b + c ≤ b') (hγ : ∀ t ∈ Icc a b, γ (k * t + c) = γ' t) :
    Flank γ' a b fun z => f (aff k c z) :=
  ⟨hab, F.cont.comp (continuous_aff k c).continuousOn (aff_mapsTo hk hk1 h1 h2),
    F.inj.comp (aff_inj hk.ne' c).injOn (aff_mapsTo hk hk1 h1 h2), fun t ht => by
      rw [aff_real, ← hγ t ht]
      exact F.base _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩

lemma PFlank.aff {γ γ' : ℝ → ℂ} {a b a' b' k c : ℝ} {f : ℂ → ℂ}
    (F : PFlank γ a' b' f) (hab : a < b) (hk : 0 < k) (hk1 : k ≤ 1) (h1 : a' ≤ k * a + c)
    (h2 : k * b + c ≤ b') (hγ : ∀ t ∈ Icc a b, γ (k * t + c) = γ' t) :
    PFlank γ' a b fun z => f (aff k c z) :=
  ⟨F.toFlank.aff hab hk hk1 h1 h2 hγ,
    (pemb_aff hk.ne' c (isOpen_rect _ _ _ _)).comp F.pos (aff_mapsTo' hk hk1 h1 h2)⟩

lemma pemb_kap {a b c d : ℝ} (h : b - a ≤ 1) : PEmb kap (rect a b c d) :=
  ⟨cemb_kap h, fun p hp => (cemb_kap h).deg_exp_mul hp Thurston.tau_ne fun _ => rfl⟩

lemma cemb_homeo (e : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) : CEmb e U :=
  ⟨hU, e.continuous.continuousOn, e.injective.injOn⟩

lemma norm_kap_le {z : ℂ} : ‖kap z‖ ≤ 1 ↔ 0 ≤ z.im := by
  rw [norm_kap, Real.exp_le_one_iff]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

lemma kap_inj {z w : ℂ} (h : |z.re - w.re| < 1) (e : kap z = kap w) : z = w := by
  have hn := congrArg norm e
  rw [norm_kap, norm_kap] at hn
  have him : z.im = w.im := mul_left_cancel₀ (by simp [Real.pi_ne_zero]) (Real.exp_injective hn)
  rw [kap_eq, kap_eq] at e
  have := congrArg dirC e
  rw [dirC_smul (Real.exp_pos _), dirC_smul (Real.exp_pos _)] at this
  exact Complex.ext (circ_inj h this) him

lemma box_of_norm_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    (-r ≤ z.re ∧ z.re ≤ r) ∧ (-r ≤ z.im ∧ z.im ≤ r) :=
  ⟨abs_le.1 ((Complex.abs_re_le_norm z).trans hz), abs_le.1 ((Complex.abs_im_le_norm z).trans hz)⟩

lemma eq_real {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]

/-- A homeomorphism of the plane carrying the disc into the disc and running counterclockwise
along an arc of the circle preserves orientation. -/
lemma pemb_of_arc (e : ℂ ≃ₜ ℂ) (hin : ∀ z : ℂ, ‖z‖ < 1 → ‖e z‖ < 1) {s m k ε : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (harc : ∀ u ∈ Ioo (-ε) ε, e (kap ((s + k * u : ℝ) : ℂ)) =
      kap ((m + u : ℝ) : ℂ)) : PEmb e univ := by
  set V := rect (m - 1 / 4) (m + 1 / 4) (-1) 1
  have K : PEmb kap V := pemb_kap (by linarith)
  have hmV : ∀ u ∈ Ioo (-(1 / 4) : ℝ) (1 / 4), ((m + u : ℝ) : ℂ) ∈ V := fun u hu =>
    ⟨by simp; linarith [hu.1], by simp; linarith [hu.2], by simp, by simp⟩
  let A : ℂ → ℂ := fun w => kap (aff k s w)
  have cA : Continuous A := continuous_kap.comp (continuous_aff k s)
  have A0 : e (A 0) = kap ((m + 0 : ℝ) : ℂ) := by
    have := harc 0 ⟨by linarith, hε⟩
    simpa [A, aff] using this
  have hN : (fun w => e (A w)) ⁻¹' (kap '' V) ∈ 𝓝 (0 : ℂ) :=
    (show Continuous fun w => e (A w) from e.continuous.comp cA).continuousAt.preimage_mem_nhds
      (K.isOpen_image.mem_nhds (by rw [A0]; exact ⟨_, hmV 0 ⟨by norm_num, by norm_num⟩, rfl⟩))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨r, hr, r1, r2, r3, r4⟩ : ∃ r, 0 < r ∧ r < δ ∧ r < ε ∧ r < 1 / 4 ∧ k * r < 1 / 4 := by
    have h4 : 0 < 1 / 4 / k := by positivity
    obtain ⟨q, hq, q1, q2, q3, q4⟩ : ∃ q, 0 < q ∧ q ≤ δ ∧ q ≤ ε ∧ q ≤ 1 / 4 ∧ q ≤ 1 / 4 / k :=
      ⟨_, lt_min (lt_min hδ hε) (lt_min (by norm_num) h4),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    refine ⟨q / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
    have := (le_div_iff₀ hk).1 q4
    nlinarith
  have hV : ∀ w : ℂ, ‖w‖ ≤ r → e (A w) ∈ kap '' V := fun w hw =>
    hsub (mem_ball_zero_iff.2 (hw.trans_lt r1))
  have hu : ∀ w : ℂ, ‖w‖ ≤ r → w.re ∈ Ioo (-ε) ε ∧ w.re ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) :=
    fun w hw => by
      have := (box_of_norm_le hw).1
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  let φ : ℂ → ℂ := fun w => cinv kap V (e (A w)) - m
  have hA : ∀ w : ℂ, ‖w‖ ≤ r → w.im = 0 → e (A w) = kap ((m + w.re : ℝ) : ℂ) := fun w hw h => by
    rw [← harc _ (hu w hw).1]
    simp only [A]
    rw [show aff k s w = ((s + k * w.re : ℝ) : ℂ) by apply Complex.ext <;> simp [h]; ring]
  have H : HalfEmb φ r := by
    refine ⟨hr, ?_, fun z hz w hw h => ?_, fun z hz h => ?_, fun z hz h => ?_⟩
    · have : ContinuousOn (fun w => cinv kap V (e (A w))) {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} :=
        K.toCEmb.inv.cont.comp (e.continuous.comp cA).continuousOn fun w hw => hV w hw.1
      exact this.sub continuousOn_const
    · have h' := kap_inj (z := aff k s z) (w := aff k s w) (by
        have b1 := (box_of_norm_le hz.1).1; have b2 := (box_of_norm_le hw.1).1
        simp only [aff_re]; rw [abs_lt]; constructor <;> nlinarith)
        (e.injective (K.toCEmb.inv.inj (hV z hz.1) (hV w hw.1) (sub_left_injective h)))
      exact aff_inj hk.ne' s h'
    · simp only [φ]
      rw [hA z hz h, K.cinv_apply (hmV _ (hu z hz).2)]
      apply Complex.ext <;> simp [h]
    · have := norm_kap_lt.1 (show ‖kap (cinv kap V (e (A z)))‖ < 1 by
        rw [CEmb.apply_cinv (hV z hz)]
        exact hin _ (norm_kap_lt.2 (by simpa using mul_pos hk h)))
      simpa [φ] using this
  obtain ⟨p, hp, hd⟩ := H.cdeg
  have hDs : ball (0 : ℂ) r ∩ upper ⊆ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} :=
    fun w hw => ⟨(mem_ball_zero_iff.1 hw.1).le, le_of_lt hw.2⟩
  have hDo : IsOpen (ball (0 : ℂ) r ∩ upper) := isOpen_ball.inter isOpen_upper
  have PA : PEmb A (ball 0 r ∩ upper) :=
    (pemb_aff hk.ne' s hDo).comp (pemb_kap (a := s - 1 / 4) (b := s + 1 / 4) (c := 0) (d := 1)
      (by linarith)) fun w hw => by
        have b := box_of_norm_le (hDs hw).1
        have hw2 : 0 < w.im := hw.2
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aff_re, aff_im]
        · nlinarith
        · nlinarith
        · exact mul_pos hk hw2
        · nlinarith
  have PB : PEmb (fun z : ℂ => cinv kap V z - m) (kap '' V) :=
    K.inv.comp ((pemb_aff one_ne_zero (-m) isOpen_univ).congr (h := fun z => z - m) fun z _ => by
      simp [aff, sub_eq_add_neg]) (mapsTo_univ _ _)
  have E := cemb_homeo e isOpen_univ
  have E' := cemb_homeo e (K.isOpen_image.preimage e.continuous)
  have EB := E'.comp PB.toCEmb fun _ h => h
  have Φ : CEmb φ (ball 0 r ∩ upper) := ⟨hDo, H.cont.mono hDs, H.inj.mono hDs⟩
  have d1 := PA.toCEmb.deg_of_comp EB hp (hV p (hDs hp).1) (PA.deg p hp) Φ hd .rfl
  have d2 := E'.deg_of_comp' PB.toCEmb (hV p (hDs hp).1) (PB.deg _ (hV p (hDs hp).1)) EB d1 .rfl
  exact PEmb.of_one E isPreconnected_univ trivial (E'.move d2 .rfl univ_mem)

/-! ### Crosscuts of the unit disc -/

/-- An arc `w` across the unit disc from angle `β` to angle `α`, and the arc of the circle
from `α` to `β` closing it. -/
structure Cut (w : ℝ → ℂ) (a b α β : ℝ) : Prop where
  lt : a < b
  lt' : α < β
  short : β < α + 1
  cont : ContinuousOn w (Icc a b)
  inj : InjOn w (Icc a b)
  src : w a = circ β
  tgt : w b = circ α
  inner : ∀ t ∈ Ioo a b, ‖w t‖ < 1

/-- One period of `cutLoop`. -/
def cutSeg (w : ℝ → ℂ) (a b α β s : ℝ) : ℂ :=
  if s ≤ 1 / 2 then w (a + 2 * (b - a) * s) else circ (α + (β - α) * (2 * s - 1))

/-- The loop closing the crosscut `w` by the arc of the circle from `α` to `β`. -/
def cutLoop (w : ℝ → ℂ) (a b α β : ℝ) : ℝ → ℂ := cat fun _ => cutSeg w a b α β

/-- The interior of the region bounded by `cutLoop`. -/
def wedge (w : ℝ → ℂ) (a b α β : ℝ) : Set ℂ :=
  filledHull (range (cutLoop w a b α β)) \ range (cutLoop w a b α β)

lemma circ_inj_Ico {α s t : ℝ} (hs : s ∈ Ico α (α + 1)) (ht : t ∈ Ico α (α + 1))
    (e : (circ s : ℂ) = circ t) : s = t :=
  circ_inj (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩) (Subtype.ext e)

/-- A point of the unit circle off a set inside the closed disc is outside its hull. -/
lemma notMem_hull_of_sphere {K : Set ℂ} (hK : K ⊆ closedBall 0 1) {x : ℂ} (hx : ‖x‖ = 1)
    (hxK : x ∉ K) : x ∉ filledHull K := by
  intro h
  let R : Set ℂ := (fun r : ℝ => (r : ℂ) * x) '' Ici 1
  have hR : IsPreconnected R := isPreconnected_Ici.image _ (by fun_prop)
  have nR : ∀ r : ℝ, 1 ≤ r → ‖(r : ℂ) * x‖ = r := fun r hr => by
    rw [norm_mul, hx, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have dR : Disjoint R K := disjoint_left.2 (by
    rintro _ ⟨r, hr, rfl⟩ hk
    rcases (mem_Ici.1 hr).eq_or_lt with rfl | hr
    · exact hxK (by simpa using hk)
    · have := mem_closedBall_zero_iff.1 (hK hk)
      rw [nR r hr.le] at this; linarith)
  have := (TauCeti.isBounded_filledHull.2 (isBounded_closedBall.subset hK)).subset
    (hR.subset_filledHull dR ⟨x, ⟨1, mem_Ici.2 le_rfl, by simp⟩, h⟩)
  obtain ⟨M, hM⟩ := this.exists_norm_le
  have := hM _ ⟨max M 1 + 1, mem_Ici.2 (by linarith [le_max_right M 1]), rfl⟩
  rw [nR _ (by linarith [le_max_right M 1])] at this
  linarith [le_max_left M 1]

namespace Cut
variable {w : ℝ → ℂ} {a b α β : ℝ} (C : Cut w a b α β)
include C

lemma join (k : ℤ) : cutSeg w a b α β 1 = cutSeg w a b α β 0 := by
  norm_num [cutSeg, C.src]

lemma loop_eq {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : cutLoop w a b α β s = cutSeg w a b α β s := by
  have := cat_apply (seg := fun _ => cutSeg w a b α β) C.join 0 ⟨h0, h1⟩
  rwa [Int.cast_zero, zero_add] at this

lemma loop_lo {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) :
    cutLoop w a b α β s = w (a + 2 * (b - a) * s) := by
  rw [C.loop_eq h0 (by linarith), cutSeg, if_pos h1]

lemma loop_hi {s : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s ≤ 1) :
    cutLoop w a b α β s = circ (α + (β - α) * (2 * s - 1)) := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [C.loop_lo (by norm_num) le_rfl, show a + 2 * (b - a) * (1 / 2) = b by ring, C.tgt]
    norm_num
  rw [C.loop_eq (by linarith) h1, cutSeg, if_neg (not_le.2 h0)]

lemma per : Periodic (cutLoop w a b α β) 1 := fun t => by
  simp only [cutLoop, cat, Int.floor_add_one]; congr 1; push_cast; ring

lemma cont_loop : Continuous (cutLoop w a b α β) := by
  refine Growth.continuous_cat' (seg := fun _ => cutSeg w a b α β) (fun _ => ?_) C.join
  have c1 : Continuous fun s => w (a + 2 * (b - a) * min (cl s) (1 / 2)) :=
    C.cont.comp_continuous (by fun_prop) fun s => by
      have h0 : 0 ≤ min (cl s) (1 / 2) := le_min (cl_mem s).1 (by norm_num)
      have h1 := min_le_right (cl s) (1 / 2)
      have := C.lt
      constructor <;> nlinarith
  have := Continuous.if_le (f' := fun s => w (a + 2 * (b - a) * min (cl s) (1 / 2)))
    (g' := fun s => (circ (α + (β - α) * (2 * cl s - 1)) : ℂ)) c1 (by fun_prop)
    Growth.continuous_cl (continuous_const (y := (1 / 2 : ℝ))) fun s h => by
      rw [h, min_self, show a + 2 * (b - a) * (1 / 2) = b by ring, C.tgt]; norm_num
  refine this.congr fun s => ?_
  simp only [cutSeg]
  split_ifs with h
  · rw [min_eq_left h]
  · rfl

lemma par_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : a + 2 * (b - a) * s ∈ Icc a b := by
  have := C.lt; constructor <;> nlinarith

lemma ang_mem {s : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s ≤ 1) : α + (β - α) * (2 * s - 1) ∈ Icc α β := by
  have := C.lt'; constructor <;> nlinarith

lemma ang_Ico {u : ℝ} (hu : u ∈ Icc α β) : u ∈ Ico α (α + 1) := ⟨hu.1, hu.2.trans_lt C.short⟩

/-- The points of the crosscut on the circle. -/
lemma eq_circ {t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Ico α (α + 1)) (e : w t = circ u) :
    (t = a ∧ u = β) ∨ (t = b ∧ u = α) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact .inl ⟨rfl, circ_inj_Ico hu (C.ang_Ico ⟨C.lt'.le, le_rfl⟩) (e.symm.trans C.src)⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · exact .inr ⟨rfl, circ_inj_Ico hu (C.ang_Ico ⟨le_rfl, C.lt'.le⟩) (e.symm.trans C.tgt)⟩
  have := C.inner t ⟨h0, h1⟩
  rw [e, norm_eq_of_mem_sphere] at this; exact absurd this (lt_irrefl _)

lemma norm_le {t : ℝ} (ht : t ∈ Icc a b) : ‖w t‖ ≤ 1 := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [C.src, norm_eq_of_mem_sphere]
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [C.tgt, norm_eq_of_mem_sphere]
  exact (C.inner t ⟨h0, h1⟩).le

lemma loop_inj (s t : ℝ) (e : cutLoop w a b α β s = cutLoop w a b α β t) : circ s = circ t := by
  have red : ∀ s : ℝ, ∃ u ∈ Ico (0 : ℝ) 1, circ u = circ s ∧
      cutLoop w a b α β u = cutLoop w a b α β s := fun s => by
    obtain ⟨u, hu, h⟩ := exists_circ (circ s) 0
    obtain ⟨m, rfl⟩ := circ_eq_iff.1 h.symm
    exact ⟨u, by simpa using hu, h, by simpa using (C.per.int_mul m u).symm⟩
  obtain ⟨s, hs, es, fs⟩ := red s
  obtain ⟨t, ht, et, ft⟩ := red t
  rw [← es, ← et]; congr 1
  rw [← fs, ← ft] at e
  have l1 := C.lt; have l2 := C.lt'
  have mix : ∀ {s t : ℝ}, s ∈ Ico (0 : ℝ) (1 / 2) → t ∈ Ico (1 / 2 : ℝ) 1 →
      cutLoop w a b α β s = cutLoop w a b α β t → False := fun {s t} hs ht e => by
    rw [C.loop_lo hs.1 hs.2.le, C.loop_hi ht.1 ht.2.le] at e
    rcases C.eq_circ (C.par_mem hs.1 hs.2.le) (C.ang_Ico (C.ang_mem ht.1 ht.2.le)) e with
      ⟨-, h⟩ | ⟨h, -⟩ <;> nlinarith [hs.2, ht.2]
  rcases lt_or_ge s (1 / 2) with h1 | h1 <;> rcases lt_or_ge t (1 / 2) with h2 | h2
  · rw [C.loop_lo hs.1 h1.le, C.loop_lo ht.1 h2.le] at e
    have := C.inj (C.par_mem hs.1 h1.le) (C.par_mem ht.1 h2.le) e
    exact mul_left_cancel₀ (by linarith : 2 * (b - a) ≠ 0) (add_left_cancel this)
  · exact (mix ⟨hs.1, h1⟩ ⟨h2, ht.2⟩ e).elim
  · exact (mix ⟨ht.1, h2⟩ ⟨h1, hs.2⟩ e.symm).elim
  · rw [C.loop_hi h1 hs.2.le, C.loop_hi h2 ht.2.le] at e
    have := circ_inj_Ico (C.ang_Ico (C.ang_mem h1 hs.2.le)) (C.ang_Ico (C.ang_mem h2 ht.2.le)) e
    have := mul_left_cancel₀ (by linarith : β - α ≠ 0) (add_left_cancel this)
    linarith

lemma range_loop : range (cutLoop w a b α β) = w '' Icc a b ∪ (fun u => (circ u : ℂ)) '' Icc α β := by
  have l1 : 0 < b - a := sub_pos.2 C.lt
  have l2 : 0 < β - α := sub_pos.2 C.lt'
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨k, u, hu, rfl⟩ := exists_int_add s
    rw [add_comm, show cutLoop w a b α β (u + k) = cutLoop w a b α β u by
      simpa using C.per.int_mul k u]
    rcases le_total u (1 / 2) with h | h
    · rw [C.loop_lo hu.1 h]; exact .inl ⟨_, C.par_mem hu.1 h, rfl⟩
    · rw [C.loop_hi h hu.2]; exact .inr ⟨_, C.ang_mem h hu.2, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩)
    · have h0 : 0 ≤ (t - a) / (2 * (b - a)) := div_nonneg (by linarith [ht.1]) (by linarith)
      have h1 : (t - a) / (2 * (b - a)) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith [ht.2])
      refine ⟨_, (C.loop_lo h0 h1).trans (congrArg w ?_)⟩
      field_simp; ring
    · have h0 : 1 / 2 ≤ (u - α) / (2 * (β - α)) + 1 / 2 := by
        have := div_nonneg (sub_nonneg.2 hu.1) (by linarith : 0 ≤ 2 * (β - α)); linarith
      have h1 : (u - α) / (2 * (β - α)) + 1 / 2 ≤ 1 := by
        have : (u - α) / (2 * (β - α)) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith [hu.2])
        linarith
      refine ⟨_, (C.loop_hi h0 h1).trans (congrArg (fun u => (circ u : ℂ)) ?_)⟩
      field_simp; ring

lemma jordan : IsJordanCurve (range (cutLoop w a b α β)) :=
  isJordanCurve_range C.cont_loop C.per C.loop_inj

lemma loop_sub : range (cutLoop w a b α β) ⊆ closedBall 0 1 := by
  rw [C.range_loop]
  rintro _ (⟨t, ht, rfl⟩ | ⟨u, -, rfl⟩)
  · exact mem_closedBall_zero_iff.2 (C.norm_le ht)
  · exact sphere_subset_closedBall (circ u).2

lemma hull_sub : filledHull (range (cutLoop w a b α β)) ⊆ closedBall 0 1 := by
  rw [← TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
  intro x hx
  rw [TauCeti.mem_filledHull_iff] at hx ⊢
  by_contra h
  have h' : x ∉ filledHull (sphere (0 : ℂ) 1) := h
  rw [TauCeti.filledHull_sphere _ zero_le_one] at h'
  have hb := TauCeti.isBounded_filledHull.2 (isBounded_closedBall.subset C.loop_sub)
  have hx1 : 1 < ‖x‖ := by simpa using h'
  have hx0 : 0 < ‖x‖ := one_pos.trans hx1
  -- `x` lies on a ray from the circle
  let R : Set ℂ := (fun r : ℝ => (r : ℂ) * x) '' Ici 1
  have nR : ∀ r : ℝ, 1 ≤ r → ‖(r : ℂ) * x‖ = r * ‖x‖ := fun r hr => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have dR : Disjoint R (range (cutLoop w a b α β)) := disjoint_left.2 (by
    rintro _ ⟨r, hr, rfl⟩ hk
    have := mem_closedBall_zero_iff.1 (C.loop_sub hk)
    rw [nR r hr] at this; nlinarith [mem_Ici.1 hr])
  have hR : IsPreconnected R := isPreconnected_Ici.image _ (by fun_prop)
  obtain ⟨M, hM⟩ := (hb.subset (hR.subset_filledHull dR
    ⟨x, ⟨1, mem_Ici.2 le_rfl, by simp⟩, hx⟩)).exists_norm_le
  have h2 : 1 ≤ max M 1 + 1 := by linarith [le_max_right M 1]
  have := hM _ ⟨max M 1 + 1, h2, rfl⟩
  rw [nR _ h2] at this
  nlinarith [le_max_left M 1]

lemma wedge_sub : wedge w a b α β ⊆ ball 0 1 := by
  rw [wedge, ← C.jordan.interior_filledHull, ← interior_closedBall (0 : ℂ) one_ne_zero]
  exact interior_mono C.hull_sub

lemma isOpen_wedge : IsOpen (wedge w a b α β) := by
  rw [wedge, ← C.jordan.interior_filledHull]; exact isOpen_interior

lemma isConnected_wedge : IsConnected (wedge w a b α β) := C.jordan.isConnected_filledHull_sdiff

lemma closure_wedge : closure (wedge w a b α β) = filledHull (range (cutLoop w a b α β)) :=
  C.jordan.closure_filledHull_sdiff

lemma notMem_wedge {t : ℝ} (ht : t ∈ Icc a b) : w t ∉ wedge w a b α β := fun h =>
  h.2 (by rw [C.range_loop]; exact .inl ⟨t, ht, rfl⟩)

lemma mem_closure_wedge {t : ℝ} (ht : t ∈ Icc a b) : w t ∈ closure (wedge w a b α β) := by
  rw [C.closure_wedge, C.range_loop]; exact TauCeti.subset_filledHull (.inl ⟨t, ht, rfl⟩)

lemma notMem_hull {u : ℝ} (hu : u ∈ Ioo β (α + 1)) :
    (circ u : ℂ) ∉ filledHull (range (cutLoop w a b α β)) := by
  have hu' : u ∈ Ico α (α + 1) := ⟨(C.lt'.trans hu.1).le, hu.2⟩
  refine notMem_hull_of_sphere C.loop_sub (norm_eq_of_mem_sphere _) ?_
  rw [C.range_loop]
  rintro (⟨t, ht, e⟩ | ⟨v, hv, e⟩)
  · rcases C.eq_circ ht hu' e with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith [hu.1, C.lt']
  · obtain rfl := circ_inj_Ico (C.ang_Ico hv) hu' e
    linarith [hu.1, hv.2]

lemma circ_mem_closure {u : ℝ} (hu : u ∈ Ico α (α + 1))
    (h : (circ u : ℂ) ∈ closure (wedge w a b α β)) : u ∈ Icc α β := by
  rw [C.closure_wedge] at h
  by_contra hn
  exact C.notMem_hull ⟨not_le.1 fun h' => hn ⟨hu.1, h'⟩, hu.2⟩ h

/-- A preconnected set missing the crosscut inside the disc and reaching a point of the circle
off the closing arc misses the wedge. -/
lemma disjoint_wedge {R : Set ℂ} (hR : IsPreconnected R) (hb : R ⊆ ball 0 1)
    (hd : Disjoint R (w '' Icc a b)) {u : ℝ} (hu : u ∈ Ioo β (α + 1))
    (hc : (circ u : ℂ) ∈ closure R) : Disjoint R (wedge w a b α β) := by
  refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun ⟨x, hx, hx'⟩ => ?_)
  have dR : Disjoint R (range (cutLoop w a b α β)) := by
    rw [C.range_loop]
    refine disjoint_union_right.2 ⟨hd, disjoint_left.2 ?_⟩
    rintro _ h ⟨v, -, rfl⟩
    have := mem_ball_zero_iff.1 (hb h)
    rw [norm_eq_of_mem_sphere] at this; exact lt_irrefl _ this
  have := hR.subset_filledHull dR ⟨x, hx, hx'.1⟩
  rw [← C.closure_wedge] at this
  exact C.notMem_hull hu (C.closure_wedge ▸ closure_minimal this isClosed_closure hc)

end Cut

/-- A two-sided chart along the arc `w` on `(a, b)` whose upper side is `W`. -/
structure SideChart (w : ℝ → ℂ) (a b : ℝ) (W : Set ℂ) (σ : ℂ → ℂ) : Prop where
  lt : a < b
  pos : PEmb σ (rect a b (-1) 1)
  base : ∀ t ∈ Icc a b, σ t = w t
  cont : ContinuousOn σ (crect a b 0 1)
  inj : InjOn σ (crect a b 0 1)
  upper : ∀ z ∈ crect a b 0 1, 0 < z.im → σ z ∈ W
  lower : ∀ z ∈ rect a b (-1) 0, σ z ∉ W
  side : ∀ t ∈ Ioo a b, map σ (upAt t) = 𝓝[W] (w t)

namespace Cut
variable {w : ℝ → ℂ} {a b α β : ℝ} (C : Cut w a b α β)
include C

lemma exists_chart : ∃ σ, SideChart w a b (wedge w a b α β) σ := by
  obtain ⟨e, F⟩ := exists_homeo_fill C.cont_loop C.per C.loop_inj
  have hW : e '' ball 0 1 = wedge w a b α β := F.image_ball
  have hin : ∀ z : ℂ, ‖z‖ < 1 → e z ∈ wedge w a b α β := fun z hz =>
    hW ▸ mem_image_of_mem e (mem_ball_zero_iff.2 hz)
  have l1 : 0 < b - a := sub_pos.2 C.lt
  have l2 : 0 < β - α := sub_pos.2 C.lt'
  have E : PEmb e univ := pemb_of_arc e (fun z hz => mem_ball_zero_iff.1 (C.wedge_sub (hin z hz)))
    (s := 3 / 4) (m := (α + β) / 2) (k := 1 / (2 * (β - α))) (ε := (β - α) / 2)
    (by positivity) (by positivity) fun u hu => by
      rw [kap_real, kap_real, coe_circ, F.bdry]
      have q1 : -(1 / 4) < 1 / (2 * (β - α)) * u := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]; linarith [hu.1]
      have q2 : 1 / (2 * (β - α)) * u < 1 / 4 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith [hu.2]
      rw [C.loop_hi (by linarith) (by linarith)]
      congr 2; field_simp; ring
  set μ := 1 / (2 * (b - a)) with hμd
  have hμ : 0 < μ := by positivity
  have μb : μ * b + -(μ * a) = 1 / 2 := by rw [hμd]; field_simp; ring
  have μa : μ * a + -(μ * a) = 0 := by ring
  let σ : ℂ → ℂ := fun z => e (kap (aff μ (-(μ * a)) z))
  have hre : ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      0 ≤ (aff μ (-(μ * a)) z).re ∧ (aff μ (-(μ * a)) z).re ≤ 1 / 2 := fun z h1 h2 => by
    simp only [aff_re]; constructor <;> nlinarith
  have hpos : PEmb σ (rect a b (-1) 1) :=
    ((pemb_aff hμ.ne' _ (isOpen_rect _ _ _ _)).comp (pemb_kap (a := 0) (b := 1 / 2) (c := -μ)
      (d := μ) (by norm_num)) fun z hz => by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aff_re, aff_im]
        · nlinarith [hz.1]
        · nlinarith [hz.2.1]
        · nlinarith [hz.2.2.1]
        · nlinarith [hz.2.2.2]).comp E (mapsTo_univ _ _)
  have hbase : ∀ t ∈ Icc a b, σ t = w t := fun t ht => by
    obtain ⟨h0, h1⟩ := hre t ht.1 ht.2
    simp only [aff_re, Complex.ofReal_re] at h0 h1
    simp only [σ, aff_real, kap_real, coe_circ, F.bdry, C.loop_lo h0 h1]
    congr 1; rw [hμd]; field_simp; ring
  have hup : ∀ z : ℂ, 0 < z.im → σ z ∈ wedge w a b α β := fun z hz =>
    hin _ (norm_kap_lt.2 (by simpa using mul_pos hμ hz))
  refine ⟨σ, C.lt, hpos, hbase, (e.continuous.comp (continuous_kap.comp
    (continuous_aff _ _))).continuousOn, fun z hz v hv h => aff_inj hμ.ne' _ (kap_inj ?_
      (e.injective h)), fun z _ => hup z, fun z hz h => ?_, fun t ht => ?_⟩
  · have := hre z hz.1 hz.2.1; have := hre v hv.1 hv.2.1
    rw [abs_lt]; constructor <;> linarith
  · rw [← hW] at h
    obtain ⟨v, hv, ev⟩ := h
    rw [e.injective ev, mem_ball_zero_iff, norm_kap_lt, aff_im] at hv
    nlinarith [hz.2.2.2]
  · rw [← hbase t (Ioo_subset_Icc_self ht), ← hW]
    change map (e ∘ kap ∘ aff μ (-(μ * a))) _ = 𝓝[e '' ball 0 1] (e (kap (aff μ (-(μ * a)) t)))
    rw [← e.isEmbedding.map_nhdsWithin_eq, ← Filter.map_map, ← Filter.map_map, map_aff hμ,
      map_kap, inAt, aff_real, kap_real]

end Cut

namespace SideChart
variable {w : ℝ → ℂ} {a b : ℝ} {W : Set ℂ} {σ : ℂ → ℂ} (C : SideChart w a b W σ)
include C

lemma flank : PFlank w a b σ :=
  ⟨⟨C.lt, C.cont, C.inj, C.base⟩, C.pos.mono (isOpen_rect _ _ _ _) fun z hz =>
    ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩⟩

lemma mem_rect {t : ℝ} (ht : t ∈ Ioo a b) : (t : ℂ) ∈ rect a b (-1) 1 :=
  ⟨ht.1, ht.2, by simp, by simp⟩

lemma mem_wedge {t : ℝ} (ht : t ∈ Ioo a b) : W ∈ map σ (upAt t) :=
  mem_map.2 (mem_of_superset (rect_mem_upAt ht one_pos) fun z hz => C.upper z (rect_sub_crect _ _ _ _ hz) hz.2.2.1)

/-- A positive flank along a piece of the arc induces the filter of the upper side. -/
lemma map_eq {γ : ℝ → ℂ} {a' b' : ℝ} {f : ℂ → ℂ} (F : PFlank γ a' b' f) {t : ℝ}
    (ht : t ∈ Ioo a' b') (ht' : t ∈ Ioo a b) (hγ : ∀ s ∈ Icc a' b', γ s = w s)
    (hoff : ∀ᶠ z in upAt t, ∀ s ∈ Ioo a b, f z ≠ w s) : map f (upAt t) = 𝓝[W] (w t) := by
  rw [← C.side t ht']
  exact PFlank.map_eq (γ := w) C.pos (fun s hs => C.base s (Ioo_subset_Icc_self hs))
    ⟨⟨F.lt, F.cont, F.inj, fun s hs => (F.base s hs).trans (hγ s hs)⟩, F.pos⟩ ht ht' hoff

/-- A positive flank along the reversed arc whose interior misses `W` induces the filter of
the complement of the arc and `W`. -/
lemma map_eq_rev {γ : ℝ → ℂ} {a' b' : ℝ} {f : ℂ → ℂ} (F : PFlank γ a' b' f) {t : ℝ}
    (ht : -t ∈ Ioo a' b') (ht' : t ∈ Ioo a b) (hγ : ∀ s ∈ Icc a' b', γ s = w (-s))
    (hoff : ∀ᶠ z in upAt (-t), f z ∉ W ∧ ∀ s ∈ Ioo a b, f z ≠ w s) :
    map f (upAt (-t)) = map (fun z => σ (-z)) (upAt (-t)) := by
  have hsub : ∀ z ∈ rect (-b) (-a) (-1) 1, -z ∈ rect a b (-1) 1 := fun z hz =>
    ⟨by simp; linarith [hz.2.1], by simp; linarith [hz.1], by simp; linarith [hz.2.2.2],
      by simp; linarith [hz.2.2.1]⟩
  have E : PEmb (fun z => σ (-z)) (rect (-b) (-a) (-1) 1) :=
    ((pemb_aff (k := -1) (by norm_num) 0 (isOpen_rect _ _ _ _)).congr (h := fun z => -z)
      fun z _ => by simp [aff]).comp C.pos hsub
  exact PFlank.map_eq (γ := fun s => w (-s)) E
    (fun s hs => by
      rw [← Complex.ofReal_neg]; exact C.base _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    ⟨⟨F.lt, F.cont, F.inj, fun s hs => (F.base s hs).trans (hγ s hs)⟩, F.pos⟩ ht
    ⟨neg_lt_neg ht'.2, neg_lt_neg ht'.1⟩ (hoff.mono fun z hz s hs =>
      hz.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- The two sides and the arc fill a neighborhood. -/
lemma mem_nhds {t : ℝ} (ht : t ∈ Ioo a b) {K : Set ℂ} (h1 : K ∈ map σ (upAt t))
    (h2 : K ∈ map (fun z => σ (-z)) (upAt (-t))) (h3 : ∀ s ∈ Ioo a b, w s ∈ K) :
    K ∈ 𝓝 (w t) := by
  obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 h1)
  obtain ⟨M, hM, hMs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 h2)
  have hM' : (fun z : ℂ => -z) ⁻¹' M ∈ 𝓝 (t : ℂ) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hM)
  rw [← C.base t (Ioo_subset_Icc_self ht)]
  refine mem_of_superset (C.pos.toCEmb.image_mem (C.mem_rect ht)
    (inter_mem hN (inter_mem hM' ((isOpen_rect _ _ _ _).mem_nhds (C.mem_rect ht))))) ?_
  rintro _ ⟨z, ⟨hzN, hzM, hz⟩, rfl⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · have : σ (- -z) ∈ K := hMs ⟨hzM, show 0 < (-z).im by simpa using h⟩
    rwa [neg_neg] at this
  · rw [eq_real h, C.base _ ⟨hz.1.le, hz.2.1.le⟩]; exact h3 _ ⟨hz.1, hz.2.1⟩
  · exact hNs ⟨hzN, h⟩

end SideChart

end
end Fried.Invariance
