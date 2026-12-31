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

public import Fried.Thurston.Orient
public import Fried.Thurston.Extend

/-! Every pseudo-Anosov map preserves orientation. The compatibility of the flat structure with
the orientation of the surface, given at one point, spreads over the complement of finitely many
points, which is connected. -/

@[expose] public section


set_option linter.all false

namespace Fried.Orientation

open Fried.Thurston Set Filter Topology Metric

theorem det_stretch {l : ℝ} (hl : 0 < l) : (stretch l).det = 1 := by
  rw [det_mat2]; simp [stretch, hl.ne']

/-! ### Local degree between charts -/

variable {X : Type} [TopologicalSpace X]

/-- `f` read in charts `c` and `e`. -/
def rd (c : Chart X) (f : X ≃ₜ X) (e : Chart X) (q : Plane) : Plane := e (f (c.symm q))

/-- Its domain. -/
def dom (c : Chart X) (f : X ≃ₜ X) (e : Chart X) : Set Plane :=
  {q | q ∈ c.target ∧ f (c.symm q) ∈ e.source}

/-- `f`, read in charts `c` and `e`, has local degree one at `x`. -/
def Pos (c : Chart X) (f : X ≃ₜ X) (e : Chart X) (x : X) : Prop :=
  LocDeg (rd c f e) (dom c f e) (c x) 1

variable {c e d : Chart X} {f g : X ≃ₜ X} {x : X}

theorem dom_open : IsOpen (dom c f e) :=
  c.isOpen_inter_preimage_symm (e.open_source.preimage f.continuous)

theorem dom_nhds (hc : x ∈ c.source) (he : f x ∈ e.source) : dom c f e ∈ 𝓝 (c x) :=
  dom_open.mem_nhds ⟨c.map_source hc, by simpa [c.left_inv hc] using he⟩

theorem rd_emb : LocEmb (rd c f e) (dom c f e) :=
  ⟨e.continuousOn.comp (f.continuous.comp_continuousOn (c.continuousOn_symm.mono
      fun _ h => h.1)) fun _ h => h.2,
    fun _ ha _ hb h => c.symm.injOn ha.1 hb.1 (f.injective (e.injOn ha.2 hb.2 h))⟩

theorem rd_apply (hc : x ∈ c.source) : rd c f e (c x) = e (f x) := by simp [rd, c.left_inv hc]

theorem Pos.comp (hc : x ∈ c.source) (he : f x ∈ e.source) (h1 : Pos c f e x)
    (h2 : Pos e g d (f x)) : Pos c (f.trans g) d x := by
  have hd : g (f x) ∈ d.source := by
    obtain ⟨a, ha, -⟩ := h2
    have : e (f x) ∈ e.target ∧ g (e.symm (e (f x))) ∈ d.source := ha _ (center_mem _ _)
    rw [e.left_inv he] at this
    exact this.2
  have hW : dom c f e ∩ dom c (f.trans g) d ∈ 𝓝 (c x) := inter_mem (dom_nhds hc he) (dom_nhds hc hd)
  have heq : ∀ q ∈ dom c f e, rd c (f.trans g) d q = rd e g d (rd c f e q) := fun q hq => by
    simp [rd, e.left_inv hq.2]
  have E0 : LocEmb (rd c (f.trans g) d) (dom c f e ∩ dom c (f.trans g) d) :=
    ⟨rd_emb.cont.mono inter_subset_right, rd_emb.inj.mono inter_subset_right⟩
  have E : LocEmb (fun q => rd e g d (rd c f e q)) (dom c f e ∩ dom c (f.trans g) d) :=
    ⟨E0.cont.congr fun q hq => (heq q hq.1).symm, fun a ha b hb hab =>
      E0.inj ha hb ((heq a ha.1).trans (hab.trans (heq b hb.1).symm))⟩
  have E1 : LocEmb (rd c f e) (dom c f e ∩ dom c (f.trans g) d) :=
    ⟨rd_emb.cont.mono inter_subset_left, rd_emb.inj.mono inter_subset_left⟩
  have hcomp := LocDeg.comp E1 rd_emb (LocDeg.restrict rd_emb h1 hW) (by rwa [rd_apply hc]) hW
  rw [one_mul] at hcomp
  have h3 := LocDeg.congr (h := rd c (f.trans g) d) E hcomp
    (mem_of_superset hW fun q hq => heq q hq.1)
  exact h3.mono inter_subset_right

theorem Pos.congr (h : Pos c f e x) (hfg : ∀ y, g y = f y) : Pos c g e x := by
  obtain rfl : g = f := Homeomorph.ext hfg
  exact h

theorem Pos.symm (hc : x ∈ c.source) (he : f x ∈ e.source) (h : Pos c f e x) :
    Pos e f.symm c (f x) := by
  have := LocDeg.inv rd_emb (rd_emb (c := e) (f := f.symm) (e := c)) h (dom_nhds hc he)
    (by rw [rd_apply hc]; exact dom_nhds he (by simpa using hc)) (by
      filter_upwards [dom_nhds hc he] with q hq
      simp [rd, e.left_inv hq.2, c.right_inv hq.1])
  rwa [rd_apply hc] at this

theorem Pos.eventually (hc : x ∈ c.source) (h : Pos c f e x) : ∀ᶠ y in 𝓝 x, Pos c f e y :=
  (c.continuousAt hc).eventually (LocDeg.eventually rd_emb h)

theorem Pos.eventually_not (hc : x ∈ c.source) (he : f x ∈ e.source) (h : ¬ Pos c f e x) :
    ∀ᶠ y in 𝓝 x, ¬ Pos c f e y := by
  obtain ⟨k, hk⟩ := rd_emb.exists_deg (dom_nhds hc he)
  have hne : k ≠ 1 := fun e => h (e ▸ hk : LocDeg _ _ _ 1)
  exact ((c.continuousAt hc).eventually (hk.eventually rd_emb)).mono fun y hy hy' =>
    hne (LocDeg.unique rd_emb hy hy')

theorem pos_of_affine {M : Mat2} (hc : x ∈ c.source) (he : f x ∈ e.source) (hM : 0 < M.det)
    (h : AffPM (rd c f e) M (c x)) : Pos c f e x := by
  rcases h with h | h
  · exact locDeg_affine hM h (dom_nhds hc he)
  · exact locDeg_affine (by rw [show (-M).det = M.det by simp [det_mat2]]; exact hM) h
      (dom_nhds hc he)

abbrev idh : X ≃ₜ X := Homeomorph.refl X

theorem pos_of_agree (h : ChartsAgreeAt c e x) : Pos c idh e x := locDeg_of_orient h

/-! ### The complement of a finite set in a surface is connected -/

/-- Around each point of a surface there are arbitrarily small open sets whose part off a
finite set `E` is nonempty and preconnected. -/
theorem exists_punctured_nbhd (S : Surface) {E : Set S} (hE : E.Finite) {x : S} {W : Set S}
    (hW : W ∈ 𝓝 x) : ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ (V \ E).Nonempty ∧ IsPreconnected (V \ E) := by
  obtain ⟨c, hc⟩ := S.locallyEuclidean x
  have hiso : ∀ᶠ y in 𝓝 x, y ∈ E → y = x := by
    have : (E \ {x})ᶜ ∈ 𝓝 x := (hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [this] with y hy hyE
    by_contra hne; exact hy ⟨hyE, hne⟩
  let ψ : ℂ → Plane := fun z => c x + ofC z
  have hψ : Continuous ψ := continuous_const.add continuous_ofC
  have hψ0 : Tendsto ψ (𝓝 0) (𝓝 (c x)) := by simpa [ψ] using hψ.tendsto 0
  let φ : ℂ → S := fun z => c.symm (ψ z)
  have hφ : Tendsto φ (𝓝 0) (𝓝 x) := (tendsto_symm c hc).comp hψ0
  obtain ⟨a, ha⟩ := exists_log_disc (inter_mem (hψ0.eventually (eventually_target c hc))
    (hφ.eventually (inter_mem hW hiso)))
  have hsub : ∀ z ∈ ball (0 : ℂ) (Real.exp a), ψ z ∈ c.target ∧ φ z ∈ W ∧ (φ z ∈ E → φ z = x) :=
    fun z hz => ha (ball_subset_closedBall hz)
  have h0 : φ 0 = x := by simp [φ, ψ, c.left_inv hc]
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (Real.exp a) := mem_ball_self (Real.exp_pos a)
  let B : Set Plane := (fun q => cplx (q - c x)) ⁻¹' ball 0 (Real.exp a)
  have hB : IsOpen B := isOpen_ball.preimage (continuous_cplx.comp (by fun_prop))
  have hψB : ∀ q, ψ (cplx (q - c x)) = q := fun q => by simp [ψ]
  have himg : c.symm '' B = φ '' ball 0 (Real.exp a) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨_, hq, by simp only [φ, hψB]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨ψ z, by simpa [B, ψ] using hz, rfl⟩
  have hφc : ContinuousOn φ (ball 0 (Real.exp a)) :=
    c.continuousOn_symm.comp hψ.continuousOn fun z hz => (hsub z hz).1
  refine ⟨φ '' ball 0 (Real.exp a), ?_, ⟨0, h0b, h0⟩, ?_, ?_⟩
  · rw [← himg]
    exact c.symm.isOpen_image_of_subset_source hB fun q hq => by
      rw [← hψB q]; exact (hsub _ hq).1
  · rintro _ ⟨z, hz, rfl⟩; exact (hsub z hz).2.1
  by_cases hx : x ∈ E
  · have hexp : ∀ z : ℂ, z.re < a → Complex.exp z ∈ ball (0 : ℂ) (Real.exp a) := fun z hz => by
      simpa [Complex.norm_exp] using hz
    have hdiff : φ '' ball 0 (Real.exp a) \ E = (fun z => φ (Complex.exp z)) '' {z | z.re < a} := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hyE⟩
        have hz0 : z ≠ 0 := by rintro rfl; exact hyE (h0 ▸ hx)
        refine ⟨Complex.log z, ?_, by simp [Complex.exp_log hz0]⟩
        simpa [Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)] using hz
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨_, hexp z hz, rfl⟩, fun hyE => ?_⟩
        have e := (hsub _ (hexp z hz)).2.2 hyE
        have := c.symm.injOn (hsub _ (hexp z hz)).1 (hsub _ h0b).1 (e.trans h0.symm)
        exact Complex.exp_ne_zero z (ofC_eq_zero.1 (by simpa [ψ] using this))
    rw [hdiff]
    exact ⟨⟨_, ((a - 1 : ℝ) : ℂ), by simp, rfl⟩, (convex_halfSpace_re_lt a).isPreconnected.image _
      (hφc.comp Complex.continuous_exp.continuousOn hexp)⟩
  · have hdiff : φ '' ball 0 (Real.exp a) \ E = φ '' ball 0 (Real.exp a) := by
      refine sdiff_eq_left.2 (disjoint_left.2 ?_)
      rintro _ ⟨z, hz, rfl⟩ hyE
      exact hx ((hsub z hz).2.2 hyE ▸ hyE)
    rw [hdiff]
    exact ⟨⟨x, 0, h0b, h0⟩, isPreconnected_ball.image _ hφc⟩

/-- A predicate that is locally constant off a finite subset of a surface is constant there. -/
theorem propagate (S : Surface) {E : Set S} (hE : E.Finite) (P : S → Prop)
    (hP : ∀ x ∉ E, ∀ᶠ y in 𝓝 x, P y ↔ P x) {x y : S} (hx : x ∉ E) (hy : y ∉ E) (h : P x) :
    P y := by
  have loc : ∀ z, ∃ V, IsOpen V ∧ z ∈ V ∧ (V \ E).Nonempty ∧ ∀ u ∈ V \ E, ∀ v ∈ V \ E, P u → P v := by
    intro z
    obtain ⟨V, hV, hzV, -, hne, hconn⟩ := exists_punctured_nbhd S hE (x := z) univ_mem
    refine ⟨V, hV, hzV, hne, fun u hu v hv hPu => ?_⟩
    have := const_of_locConst (h := P) hconn (fun w hw => (hP w hw.2).mono fun _ e => propext e)
      hu hv
    exact this ▸ hPu
  choose V hV hzV hne hconst using loc
  let U : Set S := ⋃ z ∈ {z | ∀ u ∈ V z \ E, P u}, V z
  let U' : Set S := ⋃ z ∈ {z | ∀ u ∈ V z \ E, ¬ P u}, V z
  have side : ∀ z, (∀ u ∈ V z \ E, P u) ∨ (∀ u ∈ V z \ E, ¬ P u) := fun z => by
    obtain ⟨u, hu⟩ := hne z
    by_cases hPu : P u
    · exact Or.inl fun v hv => hconst z u hu v hv hPu
    · exact Or.inr fun v hv hPv => hPu (hconst z v hv u hu hPv)
  have hdisj : Disjoint U U' := by
    refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
    obtain ⟨z', hz', hwz'⟩ := mem_iUnion₂.1 hw'
    obtain ⟨V', -, -, hsub, ⟨u, hu, huE⟩, -⟩ := exists_punctured_nbhd S hE
      (inter_mem ((hV z).mem_nhds hwz) ((hV z').mem_nhds hwz'))
    exact hz' u ⟨(hsub hu).2, huE⟩ (hz u ⟨(hsub hu).1, huE⟩)
  have hxU : x ∈ U := by
    rcases side x with s | s
    · exact mem_iUnion₂.2 ⟨x, s, hzV x⟩
    · exact absurd h (s x ⟨hzV x, hx⟩)
  have hall := isPreconnected_univ.subset_left_of_subset_union (u := U) (v := U')
    (isOpen_biUnion fun z _ => hV z) (isOpen_biUnion fun z _ => hV z) hdisj
    (fun z _ => (side z).imp (fun s => mem_iUnion₂.2 ⟨z, s, hzV z⟩)
      fun s => mem_iUnion₂.2 ⟨z, s, hzV z⟩) ⟨x, trivial, hxU⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hall (mem_univ y))
  exact hz y ⟨hyz, hy⟩

/-! ### Affinity in every pair of charts -/

variable {S : Surface} (F : FlatStructure S)

theorem affPM_of_half {c e : Chart X} {x : X} (h : HalfTransNear c e x) :
    AffPM (fun p => e (c.symm p)) 1 (c x) := h

/-- `IsAffine` holds in every pair of flat charts. -/
theorem affine_all {f : S ≃ₜ S} {M : Mat2} (hf : F.IsAffine f M) {c e : Chart S}
    (hc : c ∈ F.atlas) (he : e ∈ F.atlas) {x : S} (hx : x ∈ c.source) (hfx : f x ∈ e.source) :
    AffPM (fun p => e (f (c.symm p))) M (c x) := by
  obtain ⟨c₀, hc₀, e₀, he₀, hx₀, hfx₀, h⟩ := hf x (F.atlas_sub c hc hx) (F.atlas_sub e he hfx)
  have h1 := affPM_of_half (F.atlas_compat c hc c₀ hc₀ x ⟨hx, hx₀⟩)
  have h2 : AffPM (fun p => e₀ (f (c₀.symm p))) M (c₀ (c.symm (c x))) := by
    rw [c.left_inv hx]; exact h
  have h12 := h2.comp h1
  have h3 : AffPM (fun p => e (e₀.symm p)) 1 (e₀ (f (c₀.symm (c₀ (c.symm (c x)))))) := by
    rw [c.left_inv hx, c₀.left_inv hx₀]; exact F.atlas_compat e₀ he₀ e he _ ⟨hfx₀, hfx⟩
  have h123 := h3.comp (h := fun p => e₀ (f (c₀.symm (c₀ (c.symm p))))) h12
  rw [one_mul, mul_one] at h123
  refine h123.congr ?_
  have t1 := tendsto_symm c hx
  filter_upwards [eventually_source c₀ hx₀ t1,
    eventually_source e₀ hfx₀ ((f.continuous.tendsto x).comp t1)] with q q1 q2
  simp only [Function.comp] at q2
  simp [c₀.left_inv q1, e₀.left_inv q2]

/-! ### Orientation preservation -/

/-- The flat structure and the surface have the same orientation at `x`. -/
def Agrees (x : S) : Prop :=
  ∃ c ∈ F.atlas, ∃ e ∈ S.atlas, x ∈ c.source ∧ x ∈ e.source ∧ Pos c idh e x

theorem pos_flat {c e : Chart S} (hc : c ∈ F.atlas) (he : e ∈ F.atlas) {x : S}
    (hx : x ∈ c.source) (hx' : x ∈ e.source) : Pos c idh e x :=
  pos_of_affine hx hx' (by simp) (F.atlas_compat c hc e he x ⟨hx, hx'⟩)

theorem pos_surf {c e : Chart S} (hc : c ∈ S.atlas) (he : e ∈ S.atlas) {x : S}
    (hx : x ∈ c.source) (hx' : x ∈ e.source) : Pos c idh e x :=
  pos_of_agree (S.atlas_oriented c hc e he x ⟨hx, hx'⟩)

theorem Agrees.pos {x : S} (h : Agrees F x) {c e : Chart S} (hc : c ∈ F.atlas) (he : e ∈ S.atlas)
    (hx : x ∈ c.source) (hx' : x ∈ e.source) : Pos c idh e x := by
  obtain ⟨c₀, hc₀, e₀, he₀, h0, h0', hp⟩ := h
  have := ((pos_flat F hc hc₀ hx h0).comp hx h0 hp).comp hx h0' (pos_surf he₀ he h0' hx')
  exact this.congr fun _ => rfl

/-- Points where either atlas is undefined. -/
def bad : Set S := F.sing ∪ {x | ∀ e ∈ S.atlas, x ∉ e.source}

theorem bad_finite : (bad F).Finite := F.sing_finite.union S.atlas_finite_compl

theorem charts_of_not_bad {x : S} (hx : x ∉ bad F) :
    (∃ c ∈ F.atlas, x ∈ c.source) ∧ ∃ e ∈ S.atlas, x ∈ e.source := by
  simp only [bad, mem_union, not_or, mem_setOf_eq, not_forall, not_not] at hx
  exact ⟨F.atlas_cover x hx.1, by simpa using hx.2⟩

/-- The one-point compatibility in `FlatStructure.oriented` holds everywhere. -/
theorem agrees_all {x : S} (hx : x ∉ bad F) : Agrees F x := by
  obtain ⟨c, hc, p, hp, e, he, hpe, hor⟩ := F.oriented
  have hcs := c.map_target hp
  have h0 : Agrees F (c.symm p) := ⟨c, hc, e, he, hcs, hpe, by
    unfold Pos; rw [c.right_inv hp]; exact locDeg_of_orient hor⟩
  refine propagate S (bad_finite F) (Agrees F) (fun z hz => ?_) ?_ hx h0
  · obtain ⟨⟨c, hc, hzc⟩, e, he, hze⟩ := charts_of_not_bad F hz
    have nb := inter_mem (c.open_source.mem_nhds hzc) (e.open_source.mem_nhds hze)
    by_cases hA : Agrees F z
    · filter_upwards [nb, (hA.pos F hc he hzc hze).eventually hzc] with w hw hpw
      exact iff_of_true ⟨c, hc, e, he, hw.1, hw.2, hpw⟩ hA
    · filter_upwards [nb, Pos.eventually_not (f := idh) hzc hze
        fun hp => hA ⟨c, hc, e, he, hzc, hze, hp⟩] with w hw hpw
      exact iff_of_false (fun h => hpw (h.pos F hc he hw.1 hw.2)) hA
  · rintro (h | h)
    · exact F.atlas_sub c hc hcs h
    · exact h e he hpe

/-- Read in any pair of charts of the oriented atlas, `f` has local degree one at every point
off a finite set. -/
def OrientationPreserving (f : S ≃ₜ S) : Prop :=
  ∃ E : Set S, E.Finite ∧ ∀ e ∈ S.atlas, ∀ e' ∈ S.atlas, ∀ x ∉ E, x ∈ e.source →
    f x ∈ e'.source →
      OrientationPreservingAt (fun q => e' (f (e.symm q)))
        {q | q ∈ e.target ∧ f (e.symm q) ∈ e'.source} (e x)

theorem orientationPreserving_of_pseudoAnosov {f : S ≃ₜ S} {l : ℝ} (h : IsPseudoAnosov f l) :
    OrientationPreserving f := by
  obtain ⟨hl, F, hf⟩ := h
  have hdet : 0 < (stretch l).det := by rw [det_stretch (by linarith)]; exact one_pos
  refine ⟨bad F ∪ f ⁻¹' bad F, (bad_finite F).union ((bad_finite F).preimage
    f.injective.injOn), fun e he e' he' x hx hxe hfe => ?_⟩
  simp only [mem_union, mem_preimage, not_or] at hx
  obtain ⟨⟨c, hc, hxc⟩, -⟩ := charts_of_not_bad F hx.1
  obtain ⟨⟨c', hc', hfc⟩, -⟩ := charts_of_not_bad F hx.2
  have h1 : Pos e (idh (X := S)).symm c x := ((agrees_all F hx.1).pos F hc he hxc hxe).symm hxc hxe
  have h2 : Pos c f c' x := pos_of_affine hxc hfc hdet (affine_all F hf hc hc' hxc hfc)
  have h3 := (h1.comp (g := f) hxe hxc h2).comp hxe hfc ((agrees_all F hx.2).pos F hc' he' hfc hfe)
  exact LocDeg.orient (h3.congr (g := f) fun _ => rfl)

theorem exists_good {S : Surface} {E : Set S} (hE : E.Finite) : ∃ x, x ∉ E := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨-, -, -, -, ⟨y, -, hy⟩, -⟩ := exists_punctured_nbhd S hE (x := x) univ_mem
  exact ⟨y, hy⟩

end Fried.Orientation

namespace Fried

open Orientation Set

/-- Every pseudo-Anosov homeomorphism preserves orientation. -/
theorem IsPseudoAnosov.preservesOrientation {S : Surface} {f : S ≃ₜ S} {l : ℝ}
    (h : IsPseudoAnosov f l) : PreservesOrientation f := by
  obtain ⟨E, hE, h⟩ := orientationPreserving_of_pseudoAnosov h
  have hU := S.atlas_finite_compl
  obtain ⟨x, hx⟩ := exists_good ((hE.union hU).union (hU.preimage f.injective.injOn))
  simp only [mem_union, mem_preimage, not_or, mem_setOf_eq, not_forall, not_not] at hx
  obtain ⟨⟨hxE, e, he, hxe⟩, e', he', hfe⟩ := hx
  refine ⟨e, he, e x, e.map_source hxe, e', he', ?_, h e he e' he' x hxE hxe hfe⟩
  simpa [e.left_inv hxe] using hfe

end Fried
