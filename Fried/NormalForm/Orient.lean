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

/-! Orientation of parametrizations of pieces of a surface. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.NormalForm

open Set Filter Topology Fried.Thurston

variable {S : Surface}

/-- `g` parametrizes a piece of `S` by the open set `U`. -/
structure Param (g : Plane → S) (U : Set Plane) : Prop where
  isOpen : IsOpen U
  cont : ContinuousOn g U
  inj : InjOn g U

/-- The part of `U` seen by chart `e`. -/
def seen (e : Chart S) (g : Plane → S) (U : Set Plane) : Set Plane := {q | q ∈ U ∧ g q ∈ e.source}

variable {g h : Plane → S} {U V : Set Plane} {p : Plane}

lemma Param.locEmb (G : Param g U) (e : Chart S) : LocEmb (fun q => e (g q)) (seen e g U) :=
  ⟨e.continuousOn.comp (G.cont.mono fun _ h => h.1) fun _ h => h.2,
    fun _ ha _ hb h => G.inj ha.1 hb.1 (e.injOn ha.2 hb.2 h)⟩

lemma Param.isOpen_seen (G : Param g U) (e : Chart S) : IsOpen (seen e g U) :=
  G.cont.isOpen_inter_preimage G.isOpen e.open_source

lemma Param.mono (G : Param g U) (hV : IsOpen V) (hs : V ⊆ U) : Param g V :=
  ⟨hV, G.cont.mono hs, G.inj.mono hs⟩

lemma locEmb_trans (e e' : Chart S) :
    LocEmb (fun p => e' (e.symm p)) {p | p ∈ e.target ∧ e.symm p ∈ e'.source} :=
  ⟨e'.continuousOn.comp (e.continuousOn_symm.mono fun _ h => h.1) fun _ h => h.2,
    fun _ ha _ hb h => e.symm.injOn ha.1 hb.1 (e'.injOn ha.2 hb.2 h)⟩

/-- Transfer a local degree to an eventually equal map on another neighborhood. -/
lemma deg_move {a b : Plane → Plane} {W W' : Set Plane} {d : ℤ} (E : LocEmb a W)
    (hd : LocDeg a W p d) (e : b =ᶠ[𝓝 p] a) (hW' : W' ∈ 𝓝 p) : LocDeg b W' p d := by
  obtain ⟨r, hr, hd⟩ := hd.shrink E (W := {q | b q = a q} ∩ W') (inter_mem e hW')
  exact ⟨r, fun z hz => (hr z hz).2.2, hd.congr fun z hz => congrArg cplx (hr z hz).2.1⟩

/-- Composition of local degrees, read on another neighborhood through an equal map. -/
lemma deg_comp_move {a b c : Plane → Plane} {W W' W'' : Set Plane} {d d' : ℤ}
    (E : LocEmb a W) (F : LocEmb b W') (hd : LocDeg a W p d) (hd' : LocDeg b W' (a p) d')
    (hW : W ∈ 𝓝 p) (e : c =ᶠ[𝓝 p] fun q => b (a q)) (hW'' : W'' ∈ 𝓝 p) :
    LocDeg c W'' p (d * d') := by
  obtain ⟨r', hr', hd'⟩ := hd'
  have hN : a ⁻¹' (cplx ⁻¹' Metric.closedBall (cplx (a p)) (Real.exp r')) ∈ 𝓝 p :=
    (E.cont.continuousAt hW).preimage_mem_nhds (continuous_cplx.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ (Real.exp_pos r')))
  obtain ⟨r, hr, hd⟩ := hd.shrink E (inter_mem hN (inter_mem (s := {q | c q = b (a q)}) e hW''))
  have hc : Deg (fun z => cx b (cx a z)) (cplx p) r (d * d') :=
    Deg.comp (g := cx a) (h := cx b) (p := cplx p) (a := r) (F.emb hr') (fun z hz => (hr z hz).2.1)
      hd hd'
  exact ⟨r, fun z hz => (hr z hz).2.2.2, hc.congr fun z hz => congrArg cplx (hr z hz).2.2.1⟩

lemma mem_of_positive (hp : S.PositiveAt g U p) : p ∈ U := by
  obtain ⟨e, -, -, r, hr, hd, -⟩ := hp
  simpa using (hd 0 (by simpa using sq_nonneg r)).1

/-- The local degree read in one chart of the atlas is the one read in any other. -/
lemma Param.change (G : Param g U) {e e' : Chart S} (he : e ∈ S.atlas) (he' : e' ∈ S.atlas)
    (hp : p ∈ U) (h1 : g p ∈ e.source) (h2 : g p ∈ e'.source) {d : ℤ}
    (hd : LocDeg (fun q => e (g q)) (seen e g U) p d) :
    LocDeg (fun q => e' (g q)) (seen e' g U) p d := by
  have hU : seen e g U ∈ 𝓝 p := (G.isOpen_seen e).mem_nhds ⟨hp, h1⟩
  have hc := deg_comp_move (c := fun q => e' (g q)) (G.locEmb e) (locEmb_trans e e') hd
    (locDeg_of_orient (S.atlas_oriented e he e' he' _ ⟨h1, h2⟩)) hU
    (mem_of_superset hU fun q hq => by simp [e.left_inv hq.2])
    ((G.isOpen_seen e').mem_nhds ⟨hp, h2⟩)
  rwa [mul_one] at hc

lemma Param.deg_of_pos (G : Param g U) (hp : S.PositiveAt g U p) {e' : Chart S}
    (he' : e' ∈ S.atlas) (hs : g p ∈ e'.source) : LocDeg (fun q => e' (g q)) (seen e' g U) p 1 := by
  have hm := mem_of_positive hp
  obtain ⟨e, he, hpe, ho⟩ := hp
  exact G.change he he' hm hpe hs (locDeg_of_orient ho)

lemma pos_of_deg {e : Chart S} (he : e ∈ S.atlas) (hs : g p ∈ e.source)
    (hd : LocDeg (fun q => e (g q)) (seen e g U) p 1) : S.PositiveAt g U p := ⟨e, he, hs, hd.orient⟩

/-- A parametrization that is locally `g ∘ a` with `a` of degree one is positive. -/
lemma Param.pos_comp (G : Param g U) {a : Plane → Plane} {W : Set Plane} (A : LocEmb a W)
    (hW : W ∈ 𝓝 p) (hd : LocDeg a W p 1) (hpos : S.PositiveAt g U (a p))
    (hh : h =ᶠ[𝓝 p] fun q => g (a q)) (H : Param h V) (hpV : p ∈ V) : S.PositiveAt h V p := by
  obtain ⟨e, he, hpe, ho⟩ := hpos
  have e0 : h p = g (a p) := hh.self_of_nhds
  have hs : h p ∈ e.source := e0 ▸ hpe
  have hc := deg_comp_move (c := fun q => e (h q)) A (G.locEmb e) hd (locDeg_of_orient ho) hW
    (hh.mono fun q hq => congrArg e hq) ((H.isOpen_seen e).mem_nhds ⟨hpV, hs⟩)
  rw [mul_one] at hc
  exact pos_of_deg he hs hc

/-- The same for an affine change of coordinates of positive determinant. -/
lemma Param.pos_affine (G : Param g U) {M : Mat2} (c : Plane) (hM : 0 < M.det)
    (hpos : S.PositiveAt g U (act M p + c))
    (hh : h =ᶠ[𝓝 p] fun q => g (act M q + c)) (H : Param h V) (hpV : p ∈ V) :
    S.PositiveAt h V p :=
  G.pos_comp (a := fun q => act M q + c) (W := univ)
    ⟨((continuous_act M).add continuous_const).continuousOn,
      fun _ _ _ _ e => act_inj hM.ne' (add_right_cancel e)⟩
    univ_mem (locDeg_affine hM ⟨c, Eventually.of_forall fun _ => rfl⟩ univ_mem) hpos hh H hpV

/-- Positivity is an open condition. -/
lemma Param.eventually_pos (G : Param g U) (hp : S.PositiveAt g U p) :
    ∀ᶠ q in 𝓝 p, S.PositiveAt g U q := by
  have hm := mem_of_positive hp
  obtain ⟨e, he, hpe, ho⟩ := hp
  filter_upwards [(locDeg_of_orient ho).eventually (G.locEmb e),
    (G.isOpen_seen e).mem_nhds ⟨hm, hpe⟩] with q hq hq' using pos_of_deg he hq'.2 hq

/-- Non-positivity at a point covered by the atlas is an open condition. -/
lemma Param.eventually_not_pos (G : Param g U) (hm : p ∈ U) {e : Chart S} (he : e ∈ S.atlas)
    (hs : g p ∈ e.source) (hp : ¬ S.PositiveAt g U p) : ∀ᶠ q in 𝓝 p, ¬ S.PositiveAt g U q := by
  have hU : seen e g U ∈ 𝓝 p := (G.isOpen_seen e).mem_nhds ⟨hm, hs⟩
  obtain ⟨d, hd⟩ := (G.locEmb e).exists_deg hU
  have hne : d ≠ 1 := fun h => hp (pos_of_deg he hs (h ▸ hd))
  filter_upwards [hd.eventually (G.locEmb e), hU] with q hq hq' hpos
    using hne (LocDeg.unique (G.locEmb e) hq (G.deg_of_pos hpos he hq'.2))

/-- Positivity propagates along a preconnected set covered by the atlas. -/
lemma Param.propagate (G : Param g U) {W : Set Plane} (hW : IsPreconnected W) (hWU : W ⊆ U)
    (hcov : ∀ q ∈ W, ∃ e ∈ S.atlas, g q ∈ e.source) (hp : p ∈ W) (hpos : S.PositiveAt g U p) :
    ∀ q ∈ W, S.PositiveAt g U q := by
  refine hW.subset_left_of_subset_union (u := interior {q | S.PositiveAt g U q})
    (v := interior {q | ¬ S.PositiveAt g U q}) isOpen_interior isOpen_interior
    (disjoint_left.2 fun q h1 h2 => interior_subset h2 (interior_subset h1)) (fun q hq => ?_)
    ⟨p, hp, mem_interior_iff_mem_nhds.2 (G.eventually_pos hpos)⟩ |>.trans interior_subset
  by_cases h : S.PositiveAt g U q
  · exact Or.inl (mem_interior_iff_mem_nhds.2 (G.eventually_pos h))
  · obtain ⟨e, he, hs⟩ := hcov q hq
    exact Or.inr (mem_interior_iff_mem_nhds.2 (G.eventually_not_pos (hWU hq) he hs h))

end Fried.NormalForm
