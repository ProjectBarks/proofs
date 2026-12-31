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

public import Fried.Invariance.Star

/-! Oriented parametrizations of pieces of a surface by plane domains. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Thurston (cplx continuous_cplx continuous_ofC)
open Fried.NormalForm (Param seen)
open scoped ComplexConjugate

noncomputable section

variable {S : Surface}

/-- `g` parametrizes a piece of `S` by the open plane domain `U`. -/
structure SEmb (g : ℂ → S) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  cont : ContinuousOn g U
  inj : InjOn g U

/-- `g` is positively oriented at `p`. -/
def SPosAt (g : ℂ → S) (U : Set ℂ) (p : ℂ) : Prop :=
  S.PositiveAt (fun q => g (cplx q)) (cplx ⁻¹' U) (ofC p)

/-- The inverse of `g` on `U`. -/
def sinv (g : ℂ → S) (U : Set ℂ) : S → ℂ := invFunOn g U

lemma isPreconnected_pre_cplx {U : Set ℂ} (hU : IsPreconnected U) :
    IsPreconnected (cplx ⁻¹' U) := by
  have := hU.image ofC continuous_ofC.continuousOn
  convert this using 1
  ext x; exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact hz⟩

/-- `g` read in the chart `e`. -/
def inChart (e : Chart S) (g : ℂ → S) (z : ℂ) : ℂ := cplx (e (g z))

/-- The part of `U` seen by the chart `e`. -/
def seenC (e : Chart S) (g : ℂ → S) (U : Set ℂ) : Set ℂ := U ∩ g ⁻¹' e.source

namespace SEmb
variable {g h : ℂ → S} {U V : Set ℂ} {p : ℂ}

lemma param (G : SEmb g U) : Param (fun q => g (cplx q)) (cplx ⁻¹' U) :=
  ⟨G.isOpen.preimage continuous_cplx, G.cont.comp continuous_cplx.continuousOn fun _ h => h,
    fun _ hx _ hy e => congrArg ofC (G.inj hx hy e)⟩

lemma mono (G : SEmb g U) (hV : IsOpen V) (hs : V ⊆ U) : SEmb g V :=
  ⟨hV, G.cont.mono hs, G.inj.mono hs⟩

lemma cemb (G : SEmb g U) (e : Chart S) : CEmb (inChart e g) (seenC e g U) :=
  ⟨G.cont.isOpen_inter_preimage G.isOpen e.open_source,
    continuous_cplx.comp_continuousOn (e.continuousOn.comp (G.cont.mono inter_subset_left)
      fun _ h => h.2),
    fun _ hx _ hy h => G.inj hx.1 hy.1 (e.injOn hx.2 hy.2 (congrArg ofC h))⟩

lemma isOpen_image (G : SEmb g U) : IsOpen (g '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨e, he⟩ := S.locallyEuclidean (g p)
  have hO := (G.cemb e).isOpen_image.preimage continuous_cplx
  refine mem_of_superset ((e.isOpen_inter_preimage hO).mem_nhds ⟨he, p, ⟨hp, he⟩, rfl⟩) ?_
  rintro x ⟨hx, q, hq, h⟩
  exact ⟨q, hq.1, e.injOn hq.2 hx (congrArg ofC h)⟩

lemma image_mem (G : SEmb g U) (hp : p ∈ U) {W : Set ℂ} (hW : W ∈ 𝓝 p) : g '' W ∈ 𝓝 (g p) := by
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.mem_nhds_iff.1 (inter_mem hW (G.isOpen.mem_nhds hp))
  exact mem_of_superset (((G.mono hOo (hO.trans inter_subset_right)).isOpen_image).mem_nhds
    (mem_image_of_mem g hpO)) (image_mono (hO.trans inter_subset_left))

lemma map_nhds (G : SEmb g U) (hp : p ∈ U) : map g (𝓝 p) = 𝓝 (g p) :=
  le_antisymm (G.cont.continuousAt (G.isOpen.mem_nhds hp)) fun _ hW =>
    mem_of_superset (G.image_mem hp (mem_map.1 hW)) (image_preimage_subset _ _)

lemma sinv_apply (G : SEmb g U) (hp : p ∈ U) : sinv g U (g p) = p := G.inj.leftInvOn_invFunOn hp
lemma sinv_mem {x : S} (hx : x ∈ g '' U) : sinv g U x ∈ U := invFunOn_mem hx
lemma apply_sinv {x : S} (hx : x ∈ g '' U) : g (sinv g U x) = x := invFunOn_eq hx

lemma continuousOn_sinv (G : SEmb g U) : ContinuousOn (sinv g U) (g '' U) := by
  rintro _ ⟨p, hp, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, ← G.map_nhds hp, G.sinv_apply hp, tendsto_map'_iff]
  exact tendsto_id.congr' (mem_of_superset (G.isOpen.mem_nhds hp) fun q hq =>
    (G.sinv_apply hq).symm)

lemma map_nhdsWithin (G : SEmb g U) (hp : p ∈ U) {W : Set ℂ} (hW : W ⊆ U) :
    map g (𝓝[W] p) = 𝓝[g '' W] (g p) := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨(G.cont.continuousAt
    (G.isOpen.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds,
    mem_of_superset self_mem_nhdsWithin fun z hz => mem_image_of_mem g hz⟩) fun M hM => ?_
  obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hM)
  refine mem_of_superset (inter_mem_nhdsWithin _ (G.image_mem hp
    (inter_mem hN (G.isOpen.mem_nhds hp)))) ?_
  rintro _ ⟨⟨w, hw, rfl⟩, z, hz, e⟩
  obtain rfl := G.inj hz.2 (hW hw) e
  exact hNs ⟨hz.1, hw⟩

lemma comp {a : ℂ → ℂ} (G : SEmb g U) (A : CEmb a V) (hm : MapsTo a V U) :
    SEmb (fun z => g (a z)) V := ⟨A.isOpen, G.cont.comp A.cont hm, G.inj.comp A.inj hm⟩

/-- The transition from `h` to `g`. -/
lemma trans (G : SEmb g U) (H : SEmb h V) :
    CEmb (fun z => sinv g U (h z)) (V ∩ h ⁻¹' (g '' U)) := by
  have hO := H.cont.isOpen_inter_preimage H.isOpen G.isOpen_image
  exact ⟨hO, G.continuousOn_sinv.comp (H.cont.mono inter_subset_left) fun _ h => h.2,
    fun x hx y hy e => H.inj hx.1 hy.1 (by rw [← apply_sinv hx.2, ← apply_sinv hy.2]; exact congrArg g e)⟩

lemma exists_covered (G : SEmb g U) (hp : p ∈ U) : ∃ q ∈ U, Covered S (g q) :=
  let ⟨q, hq, hc⟩ := Fried.Invariance.exists_covered G.param (p := ofC p) hp; ⟨cplx q, hq, hc⟩

lemma mem_of_pos (h : SPosAt g U p) : p ∈ U := NormalForm.mem_of_positive h

lemma deg_of_pos (G : SEmb g U) (h : SPosAt g U p) {e : Chart S} (he : e ∈ S.atlas)
    (hs : g p ∈ e.source) : CDeg (Fried.Invariance.inChart e g) (seenC e g U) p 1 :=
  G.param.deg_of_pos h he hs

lemma pos_of_deg {e : Chart S} (he : e ∈ S.atlas) (hs : g p ∈ e.source)
    (hd : CDeg (Fried.Invariance.inChart e g) (seenC e g U) p 1) : SPosAt g U p :=
  NormalForm.pos_of_deg he hs hd

lemma pos_comp {a : ℂ → ℂ} (G : SEmb g U) (A : CEmb a V) (hp : p ∈ V) (hd : CDeg a V p 1)
    (hpos : SPosAt g U (a p)) {W : Set ℂ} (hh : h =ᶠ[𝓝 p] fun z => g (a z)) (H : SEmb h W)
    (hpW : p ∈ W) : SPosAt h W p :=
  G.param.pos_comp A.locEmb (A.nhds hp) hd hpos
    ((continuous_cplx.continuousAt (x := ofC p)).eventually hh) H.param hpW

lemma propagate (G : SEmb g U) (hU : IsPreconnected U) (hpos : SPosAt g U p) {q : ℂ}
    (hq : q ∈ U) (hc : Covered S (g q)) : SPosAt g U q :=
  propagate_all G.param (isPreconnected_pre_cplx hU) hpos (q := ofC q) hq hc

/-- If `g ∘ a = h` near a covered point where both are positive, then `a` has degree one. -/
lemma deg_of_pos_pos {a : ℂ → ℂ} {W : Set ℂ} (G : SEmb g U) (H : SEmb h W) (A : CEmb a V)
    (hp : p ∈ V) (h1 : SPosAt g U (a p)) (h2 : SPosAt h W p)
    (hh : h =ᶠ[𝓝 p] fun z => g (a z)) : CDeg a V p 1 := by
  obtain ⟨e, he, hs⟩ := covered_of_pos h1
  have e0 : h p = g (a p) := hh.self_of_nhds
  have hs' : h p ∈ e.source := e0 ▸ hs
  exact A.deg_of_comp' (G.cemb e) hp (G.deg_of_pos h1 he hs) (H.cemb e)
    (H.deg_of_pos h2 he hs') (hh.mono fun z hz => congrArg (fun x => cplx (e x)) hz)

lemma deg_of_pos_pos' {a : ℂ → ℂ} {W : Set ℂ} (G : SEmb g U) (H : SEmb h W) (A : CEmb a V)
    (hp : p ∈ V) (h1 : SPosAt g U (a p)) (h2 : SPosAt h W p)
    (hh : h =ᶠ[𝓝 p] fun z => g (a z)) {d : ℤ} (hd : CDeg a V p d) : d = 1 :=
  A.unique hd (G.deg_of_pos_pos H A hp h1 h2 hh)

/-- If `g ∘ a = h` with `a` of degree one and `h` positive, then `g` is positive. -/
lemma pos_of_comp {a : ℂ → ℂ} {W : Set ℂ} (G : SEmb g U) (H : SEmb h W) (A : CEmb a V)
    (hp : p ∈ V) (ha : a p ∈ U) (hd : CDeg a V p 1) (h2 : SPosAt h W p)
    (hh : h =ᶠ[𝓝 p] fun z => g (a z)) : SPosAt g U (a p) := by
  obtain ⟨e, he, hs⟩ := covered_of_pos h2
  have e0 : h p = g (a p) := hh.self_of_nhds
  have hs' : g (a p) ∈ e.source := e0 ▸ hs
  exact pos_of_deg he hs' (A.deg_of_comp (G.cemb e) hp ⟨ha, hs'⟩ hd (H.cemb e)
    (H.deg_of_pos h2 he hs) (hh.mono fun z hz => congrArg (fun x => cplx (e x)) hz))

end SEmb

/-- A parametrization positively oriented at every covered point. -/
structure SPos (g : ℂ → S) (U : Set ℂ) : Prop extends SEmb g U where
  pos : ∀ p ∈ U, Covered S (g p) → SPosAt g U p

namespace SPos
variable {g h : ℂ → S} {U V : Set ℂ} {p : ℂ}

lemma of_one (G : SEmb g U) (hU : IsPreconnected U) (hpos : SPosAt g U p) : SPos g U :=
  ⟨G, fun _ hq hc => G.propagate hU hpos hq hc⟩

lemma mono (G : SPos g U) (hV : IsOpen V) (hs : V ⊆ U) : SPos g V :=
  ⟨G.toSEmb.mono hV hs, fun p hp hc => G.toSEmb.pos_comp (CEmb.ident hV) hp
    ((CEmb.ident hV).deg_id hp .rfl) (G.pos p (hs hp) hc) .rfl (G.toSEmb.mono hV hs) hp⟩

lemma comp {a : ℂ → ℂ} (G : SPos g U) (A : PEmb a V) (hm : MapsTo a V U) :
    SPos (fun z => g (a z)) V :=
  ⟨G.toSEmb.comp A.toCEmb hm, fun p hp hc => G.toSEmb.pos_comp A.toCEmb hp (A.deg p hp)
    (G.pos _ (hm hp) hc) .rfl (G.toSEmb.comp A.toCEmb hm) hp⟩

lemma congr (G : SPos g U) (e : EqOn h g U) : SPos h U :=
  have H : SEmb h U := ⟨G.isOpen, G.cont.congr e, G.inj.congr e.symm⟩
  ⟨H, fun p hp hc => G.toSEmb.pos_comp (CEmb.ident G.isOpen) hp
    ((CEmb.ident G.isOpen).deg_id hp .rfl) (G.pos p hp (e hp ▸ hc))
    (e.eventuallyEq_of_mem (G.isOpen.mem_nhds hp)) H hp⟩

lemma exists_pos (G : SPos g U) (hp : p ∈ U) : ∃ q ∈ U, SPosAt g U q :=
  let ⟨q, hq, hc⟩ := G.exists_covered hp; ⟨q, hq, G.pos q hq hc⟩

/-- Transitions between positive parametrizations have degree one. -/
lemma deg_trans {a : ℂ → ℂ} {W : Set ℂ} (G : SPos g U) (H : SPos h W) (A : CEmb a V)
    (hp : p ∈ V) (hm : MapsTo a V U) (hh : EqOn h (fun z => g (a z)) V) (hVW : V ⊆ W) :
    CDeg a V p 1 := by
  obtain ⟨d, hd⟩ := A.exists_deg hp
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (A.isOpen.mem_nhds hp)
  obtain ⟨q, hq, hc⟩ := (H.toSEmb.mono isOpen_ball (hsub.trans hVW)).exists_covered
    (mem_ball_self hr)
  have hq' := hsub hq
  have B := A.mono isOpen_ball hsub
  have hdq := B.move (V := V) (B.propagate (convex_ball p r).isPreconnected (mem_ball_self hr)
    (A.move hd .rfl (ball_mem_nhds p hr)) q hq) .rfl (A.isOpen.mem_nhds hq')
  have e : h q = g (a q) := hh hq'
  obtain rfl := G.toSEmb.deg_of_pos_pos' H.toSEmb A hq' (G.pos _ (hm hq') (e ▸ hc))
    (H.pos q (hVW hq') hc) (hh.eventuallyEq_of_mem (A.isOpen.mem_nhds hq')) hdq
  exact hd

lemma trans (G : SPos g U) (H : SPos h V) :
    PEmb (fun z => sinv g U (h z)) (V ∩ h ⁻¹' (g '' U)) :=
  ⟨G.toSEmb.trans H.toSEmb, fun _ hp => G.deg_trans H (G.toSEmb.trans H.toSEmb) hp
    (fun _ hz => SEmb.sinv_mem hz.2) (fun _ hz => (SEmb.apply_sinv hz.2).symm) inter_subset_left⟩

/-- If `g ∘ a` is positive at a point then so is `g`. -/
lemma of_comp {a : ℂ → ℂ} (G : SEmb g U) (hU : IsPreconnected U) (A : PEmb a V)
    (hm : MapsTo a V U) (H : SPos (fun z => g (a z)) V) (hp : p ∈ V) : SPos g U :=
  let ⟨q, hq, hpos⟩ := H.exists_pos hp
  of_one G hU (G.pos_of_comp H.toSEmb A.toCEmb hq (hm hq) (A.deg q hq) hpos .rfl)

end SPos

/-! ### Oriented charts -/

lemma semb_chart (e : Chart S) : SEmb (fun z => e.symm (ofC z)) (ofC ⁻¹' e.target) :=
  ⟨e.open_target.preimage continuous_ofC, e.continuousOn_symm.comp continuous_ofC.continuousOn
    fun _ h => h, fun _ hx _ hy h => congrArg cplx (e.symm.injOn hx hy h)⟩

lemma cemb_conj {U : Set ℂ} (hU : IsOpen U) : CEmb conj U :=
  ⟨hU, Complex.continuous_conj.continuousOn, star_injective.injOn⟩

/-- Either a parametrization or its reflection is positive. -/
lemma SEmb.pos_or_conj {g : ℂ → S} {U : Set ℂ} (G : SEmb g U) {p : ℂ} (hp : p ∈ U)
    (hc : Covered S (g p)) :
    SPosAt g U p ∨ SPosAt (fun z => g (conj z)) (conj ⁻¹' U) (conj p) := by
  obtain ⟨e, he, hs⟩ := hc
  have C := G.cemb e
  obtain ⟨d, hd⟩ := C.exists_deg ⟨hp, hs⟩
  rcases C.deg_unit ⟨hp, hs⟩ hd with rfl | rfl
  · exact .inl (SEmb.pos_of_deg he hs hd)
  right
  have hO : IsOpen (conj ⁻¹' U) := G.isOpen.preimage Complex.continuous_conj
  have H := G.comp (cemb_conj hO) fun _ h => h
  have hp' : conj p ∈ conj ⁻¹' U := by simpa using hp
  have K := cemb_conj isOpen_univ
  obtain ⟨d', hd'⟩ := K.exists_deg (p := conj p) trivial
  rcases K.deg_unit trivial hd' with rfl | rfl
  · exact (not_cdeg_conj K hd').elim
  have hs' : g (conj (conj p)) ∈ e.source := by simpa using hs
  have := K.deg_comp C hd' (by simpa using hd) trivial (k := inChart e fun z => g (conj z)) .rfl
    ((H.cemb e).isOpen.mem_nhds ⟨hp', hs'⟩)
  exact SEmb.pos_of_deg he hs' (by simpa using this)

/-- Around every point there is a positively oriented parametrization of a neighborhood of the
closed unit disc, centered at the point and inside a given neighborhood. -/
lemma exists_spos_disc (x : S) {W : Set S} (hW : W ∈ 𝓝 x) :
    ∃ g : ℂ → S, SPos g (ball 0 2) ∧ g 0 = x ∧ MapsTo g (ball 0 2) W := by
  obtain ⟨e, he⟩ := S.locallyEuclidean x
  have G := semb_chart e
  have hx : e.symm (ofC (cplx (e x))) = x := e.left_inv he
  have hN : ofC ⁻¹' e.target ∩ (fun z => e.symm (ofC z)) ⁻¹' W ∈ 𝓝 (cplx (e x)) :=
    inter_mem (G.isOpen.mem_nhds (e.map_source he))
      ((G.cont.continuousAt (G.isOpen.mem_nhds (e.map_source he))).preimage_mem_nhds
        (by rwa [hx]))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨c, hc0, hcn⟩ : ∃ c : ℝ, c ≠ 0 ∧ 2 * c = r := ⟨r / 2, by positivity, by ring⟩
  have hcp : 0 < c := by linarith
  let a : ℂ → ℂ := fun z => (c : ℂ) * z + cplx (e x)
  have A : PEmb a (ball 0 2) := PEmb.affine isOpen_ball _ (by exact_mod_cast hc0)
  have hm : MapsTo a (ball 0 2) (ball (cplx (e x)) r) := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    simp only [a, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcp.le]
    nlinarith [mem_ball_zero_iff.1 hz]
  have G1 := G.comp A.toCEmb fun z hz => (hsub (hm hz)).1
  have a0 : e.symm (ofC (a 0)) = x := by simp only [a, mul_zero, zero_add]; exact hx
  obtain ⟨q, hq, hcov⟩ := G1.exists_covered (mem_ball_self two_pos)
  rcases G1.pos_or_conj hq hcov with h | h
  · exact ⟨_, SPos.of_one G1 (convex_ball _ _).isPreconnected h, a0, fun z hz => (hsub (hm hz)).2⟩
  · have hc : ∀ z : ℂ, conj z ∈ ball (0 : ℂ) 2 ↔ z ∈ ball 0 2 := fun z => by simp
    have G2 := G1.comp (cemb_conj isOpen_ball) fun z hz => (hc z).2 hz
    have := SPos.of_one G2 (convex_ball _ _).isPreconnected (p := conj q)
      (G1.comp (cemb_conj (isOpen_ball.preimage Complex.continuous_conj)) (fun _ h => h)
        |>.pos_comp (CEmb.ident isOpen_ball) ((hc _).2 hq)
          ((CEmb.ident isOpen_ball).deg_id ((hc _).2 hq) .rfl) h .rfl G2 ((hc _).2 hq))
    exact ⟨_, this, by simpa using a0, fun z hz => (hsub (hm ((hc z).2 hz))).2⟩

/-! ### Flanks on a surface -/

/-- A positively oriented flank on a surface. -/
structure SFlank (γ : ℝ → S) (a b : ℝ) (f : ℂ → S) : Prop extends Flank γ a b f where
  pos : SPos f (rect a b 0 1)

namespace SFlank
variable {γ γ' : ℝ → S} {a b a' b' : ℝ} {f : ℂ → S}

lemma restrict (F : SFlank γ a b f) (h1 : a ≤ a') (h2 : a' < b') (h3 : b' ≤ b) :
    SFlank γ a' b' f :=
  ⟨F.toFlank.restrict h1 h2 h3, F.pos.mono (isOpen_rect _ _ _ _) fun z hz =>
    ⟨h1.trans_lt hz.1, hz.2.1.trans_le h3, hz.2.2⟩⟩

lemma scale (F : SFlank γ a b f) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    SFlank γ a b fun z => f (vsc k z) :=
  ⟨F.toFlank.scale hk hk1, F.pos.comp (pemb_vsc hk (isOpen_rect _ _ _ _)) (vsc_mapsTo' hk hk1)⟩

lemma aff (F : SFlank γ a' b' f) {k c : ℝ} (hab : a < b) (hk : 0 < k) (hk1 : k ≤ 1)
    (h1 : a' ≤ k * a + c) (h2 : k * b + c ≤ b') (hγ : ∀ t ∈ Icc a b, γ (k * t + c) = γ' t) :
    SFlank γ' a b fun z => f (Fried.Invariance.aff k c z) :=
  ⟨F.toFlank.aff hab hk hk1 h1 h2 hγ,
    F.pos.comp (pemb_aff hk.ne' c (isOpen_rect _ _ _ _)) (aff_mapsTo' hk hk1 h1 h2)⟩

lemma congr (F : SFlank γ a b f) (h : ∀ t ∈ Icc a b, γ t = γ' t) : SFlank γ' a b f :=
  ⟨⟨F.lt, F.cont, F.inj, fun t ht => (F.base t ht).trans (h t ht)⟩, F.pos⟩

lemma shrink (F : SFlank γ a b f) (h1 : a ≤ a') (h2 : a' < b') (h3 : b' ≤ b) {W : Set S}
    (hW : IsOpen W) (h : ∀ t ∈ Icc a' b', γ t ∈ W) : ∃ f', SFlank γ a' b' f' ∧
      MapsTo f' (crect a' b' 0 1) W ∧ f' '' rect a' b' 0 1 ⊆ f '' rect a b 0 1 ∧
      ∀ t, map f' (upAt t) = map f (upAt t) := by
  have G := F.restrict h1 h2 h3
  obtain ⟨k, hk, hk1, hm⟩ := G.exists_height hW h
  refine ⟨_, G.scale hk hk1, hm, ?_, map_scale f hk⟩
  rintro _ ⟨z, hz, rfl⟩
  have := vsc_mapsTo' hk hk1 hz
  exact ⟨_, ⟨h1.trans_lt this.1, this.2.1.trans_le h3, this.2.2⟩, rfl⟩

/-- Read a flank in a positive parametrization containing it. -/
lemma read {g : ℂ → S} {U : Set ℂ} (F : SFlank γ a b f) (G : SPos g U)
    (hm : MapsTo f (crect a b 0 1) (g '' U)) :
    PFlank (fun t => sinv g U (γ t)) a b fun z => sinv g U (f z) :=
  ⟨⟨F.lt, G.continuousOn_sinv.comp F.cont hm,
    fun z hz w hw e => F.inj hz hw (by
      rw [← SEmb.apply_sinv (hm hz), ← SEmb.apply_sinv (hm hw)]; exact congrArg g e),
    fun t ht => congrArg _ (F.base t ht)⟩,
    ((G.trans F.pos).mono (isOpen_rect _ _ _ _) fun z hz =>
      ⟨hz, hm (rect_sub_crect _ _ _ _ hz)⟩)⟩

end SFlank

lemma PFlank.push {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {g : ℂ → S} {U : Set ℂ}
    (F : PFlank γ a b f) (G : SPos g U) (hm : MapsTo f (crect a b 0 1) U) :
    SFlank (fun t => g (γ t)) a b fun z => g (f z) :=
  ⟨⟨F.lt, G.cont.comp F.cont hm, G.inj.comp F.inj hm, fun t ht => congrArg g (F.base t ht)⟩,
    G.comp F.pos fun _ hz => hm (rect_sub_crect _ _ _ _ hz)⟩

end
end Fried.Invariance
