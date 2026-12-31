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

public import Fried.Invariance.Fan

/-! Filling a component of the complement of a graph by a disc with prescribed boundary. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar)
open Fried.Thurston (cplx)

noncomputable section

variable {S : Surface}

/-! ### Components -/

lemma exists_conn_nbhd {U : Set S} (hU : IsOpen U) {x : S} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ IsPreconnected V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨g, G, h0, hm⟩ := exists_spos_disc x (hU.mem_nhds hx)
  exact ⟨_, G.isOpen_image, (convex_ball _ _).isPreconnected.image _ G.cont,
    ⟨0, mem_ball_self two_pos, h0⟩, hm.image_subset⟩

lemma isOpen_comp {K : Set S} (hK : IsClosed K) (x : S) : IsOpen (connectedComponentIn Kᶜ x) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨V, hV, hc, hyV, hs⟩ := exists_conn_nbhd hK.isOpen_compl (connectedComponentIn_subset _ _ hy)
  rw [connectedComponentIn_eq hy]
  exact mem_of_superset (hV.mem_nhds hyV) (hc.subset_connectedComponentIn hyV hs)

lemma comp_eq_of_mem {K : Set S} {x y : S} {L : Filter S} [L.NeBot]
    (hx : connectedComponentIn Kᶜ x ∈ L) (hy : connectedComponentIn Kᶜ y ∈ L) :
    connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y := by
  obtain ⟨z, h1, h2⟩ := Filter.nonempty_of_mem (inter_mem hx hy)
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

/-- A point chosen in the component carrying `L`. -/
def compPt (K : Set S) (L : Filter S) : S :=
  Classical.epsilon fun x => x ∉ K ∧ connectedComponentIn Kᶜ x ∈ L

lemma compPt_spec {K : Set S} {L : Filter S} (h : ∃ x ∉ K, connectedComponentIn Kᶜ x ∈ L) :
    compPt K L ∉ K ∧ connectedComponentIn Kᶜ (compPt K L) ∈ L :=
  Classical.epsilon_spec (p := fun x => x ∉ K ∧ connectedComponentIn Kᶜ x ∈ L) h

/-- The component carrying `L`. -/
def compOf (K : Set S) (L : Filter S) : Set S := connectedComponentIn Kᶜ (compPt K L)

lemma compOf_eq {K : Set S} {L : Filter S} [L.NeBot] {x : S} (hx : x ∉ K)
    (h : connectedComponentIn Kᶜ x ∈ L) : compOf K L = connectedComponentIn Kᶜ x :=
  comp_eq_of_mem (compPt_spec ⟨x, hx, h⟩).2 h

lemma LFlank.compOf_eq {K : Set S} {γ : ℝ → S} {a b t s : ℝ} {f : ℂ → S}
    (F : LFlank K γ a b f) (ht : t ∈ Ioo a b) (hs : s ∈ Ioo a b) :
    compOf K (map f (upAt t)) = compOf K (map f (upAt s)) := by
  have hz : (⟨t, 1 / 2⟩ : ℂ) ∈ rect a b 0 1 := ⟨ht.1, ht.2, by norm_num, by norm_num⟩
  have := neBot_upAt t; have := neBot_upAt s
  rw [Fried.Invariance.compOf_eq (F.off hz) (F.comp_mem ht hz),
    Fried.Invariance.compOf_eq (F.off hz) (F.comp_mem hs hz)]

lemma LFlank.mapsTo_compOf {K : Set S} {γ : ℝ → S} {a b t : ℝ} {f : ℂ → S}
    (F : LFlank K γ a b f) (ht : t ∈ Ioo a b) :
    MapsTo f (rect a b 0 1) (compOf K (map f (upAt t))) := by
  have hz : (⟨t, 1 / 2⟩ : ℂ) ∈ rect a b 0 1 := ⟨ht.1, ht.2, by norm_num, by norm_num⟩
  have := neBot_upAt t
  rw [Fried.Invariance.compOf_eq (F.off hz) (F.comp_mem ht hz)]
  exact F.sub_comp hz

/-- A locally constant function on an interval is constant. -/
lemma const_of_loc {X : Type} {I : Set ℝ} (hI : IsPreconnected I) {φ : ℝ → X}
    (h : ∀ t ∈ I, ∀ᶠ s in 𝓝[I] t, φ s = φ t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    φ s = φ t := by
  letI : TopologicalSpace X := ⊥
  haveI : DiscreteTopology X := ⟨rfl⟩
  have hc : ContinuousOn φ I := fun t ht =>
    (continuousWithinAt_const (b := φ t)).congr_of_eventuallyEq (h t ht) rfl
  exact hI.constant hc hs ht

/-! ### Filling one component -/

lemma exists_plane {C : Set S} (h : Nonempty (C ≃ₜ ball (0 : ℂ) 1)) :
    ∃ e : ℂ → S, SEmb e univ ∧ e '' univ = C := by
  obtain ⟨h⟩ := h
  let H : ℂ ≃ₜ C := Homeomorph.unitBall.trans h.symm
  refine ⟨fun z => H z, ⟨isOpen_univ, (continuous_subtype_val.comp H.continuous).continuousOn,
    fun z _ w _ e => H.injective (Subtype.ext e)⟩, ?_⟩
  ext x
  exact ⟨by rintro ⟨z, -, rfl⟩; exact (H z).2, fun hx => ⟨H.symm ⟨x, hx⟩, trivial, by simp⟩⟩

/-- A loop `γ` running counterclockwise around the component `C`, with side filters `σ`. -/
structure Border (K C : Set S) (γ : ℝ → S) (σ : ℝ → Filter S) : Prop where
  cont : Continuous γ
  per : Periodic γ 1
  per' : Periodic σ 1
  mem : ∀ t, γ t ∈ K
  off : Disjoint C K
  flank : ∀ t, ∃ a b f, t ∈ Ioo a b ∧ b - a ≤ 1 ∧ LFlank K γ a b f ∧
    MapsTo f (rect a b 0 1) C ∧ ∀ s ∈ Ioo a b, σ s = map f (upAt s)
  sep : ∀ s t, circ s ≠ circ t → Disjoint (σ s) (σ t)

/-- A positively oriented disc filling `C` with boundary `γ`. -/
structure Cell (C : Set S) (γ : ℝ → S) (σ : ℝ → Filter S) (g : ℂ → S) : Prop where
  cont : ContinuousOn g (closedBall 0 1)
  bdry : ∀ t, g (circ t) = γ t
  image : g '' ball 0 1 = C
  pos : SPos g (ball 0 1)
  side : ∀ t, map g (inAt (circ t)) = σ t

lemma Cell.bdry' {C : Set S} {γ : ℝ → S} {σ : ℝ → Filter S} {g : ℂ → S} (G : Cell C γ σ g)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t, g z = γ t := by
  obtain ⟨t, ht⟩ := circ_surj ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  exact ⟨t, by rw [← G.bdry, ht]⟩

lemma map_comap_eq {e : ℂ → S} (E : SEmb e univ) {L : Filter S} (hL : e '' univ ∈ L) :
    map e (comap e L) = L := map_comap_of_mem (by rwa [← image_univ])

theorem Border.exists_cell {K C : Set S} {γ : ℝ → S} {σ : ℝ → Filter S} (B : Border K C γ σ)
    (hC : Nonempty (C ≃ₜ ball (0 : ℂ) 1)) : ∃ g, Cell C γ σ g := by
  obtain ⟨e, E, rfl⟩ := exists_plane hC
  let side : Circ → Filter ℂ := fun θ => comap e (onCirc σ θ)
  have hside : ∀ t, side (circ t) = comap e (σ t) := fun t => by
    simp only [side, onCirc_circ B.per']
  have hle : ∀ t, σ t ≤ 𝓝[e '' univ] (γ t) ∧ σ t ≤ 𝓝 (γ t) := fun t => by
    obtain ⟨a, b, f, ht, -, F, hm, hσ⟩ := B.flank t
    rw [hσ t ht]
    exact ⟨tendsto_nhdsWithin_iff.2 ⟨F.tendsto ht,
      mem_of_superset (rect_mem_upAt ht one_pos) fun _ hz => hm hz⟩, F.tendsto ht⟩
  have hmap : ∀ t, map e (side (circ t)) = σ t := fun t => by
    rw [hside]; exact map_comap_eq E ((hle t).1 self_mem_nhdsWithin)
  have hpatch : ∀ t, ∃ a b f, t ∈ Ioo a b ∧ LFlank K γ a b f ∧
      Patch side a b (fun z => sinv e univ (f z)) ∧
      EqOn f (fun z => e (sinv e univ (f z))) (rect a b 0 1) := fun t => by
    obtain ⟨a, b, f, ht, hsh, F, hm, hσ⟩ := B.flank t
    have heq : EqOn f (fun z => e (sinv e univ (f z))) (rect a b 0 1) := fun z hz =>
      (SEmb.apply_sinv (hm hz)).symm
    refine ⟨a, b, f, ht, F, ⟨hsh, ⟨isOpen_rect _ _ _ _, E.continuousOn_sinv.comp F.pos.cont hm,
      fun z hz w hw h => F.pos.inj hz hw (by rw [heq hz, heq hw]; exact congrArg e h)⟩,
      fun s hs => ?_⟩, heq⟩
    rw [hside, hσ s hs]
    have : map f (upAt s) = map e (map (fun z => sinv e univ (f z)) (upAt s)) := by
      rw [Filter.map_map]
      exact map_congr (mem_of_superset (rect_mem_upAt hs one_pos) fun z hz => heq hz)
    rw [this, comap_map (injOn_univ.1 E.inj)]
  have R : Rimmed side := by
    refine ⟨fun t => ?_, fun θ => ?_, fun θ θ' hne => ?_⟩
    · obtain ⟨a, b, f, ht, -, P, -⟩ := hpatch t; exact ⟨a, b, _, ht, P⟩
    · obtain ⟨t, rfl⟩ := circ_surj θ
      rw [hside]
      intro W hW
      obtain ⟨M, hM, hMW⟩ := mem_cocompact.1 hW
      have hcl : IsClosed (e '' M) := (hM.image (continuousOn_univ.1 E.cont)).isClosed
      have hn : γ t ∉ e '' M := by
        rintro ⟨z, -, ez⟩; exact disjoint_left.1 B.off ⟨z, trivial, ez⟩ (B.mem t)
      exact mem_of_superset (preimage_mem_comap ((hle t).2 (hcl.isOpen_compl.mem_nhds hn)))
        fun z hz => hMW fun hzM => hz ⟨z, hzM, rfl⟩
    · obtain ⟨s, rfl⟩ := circ_surj θ
      obtain ⟨t, rfl⟩ := circ_surj θ'
      rw [hside, hside]; exact Filter.disjoint_comap (B.sep s t hne)
  obtain ⟨g, G⟩ := R.exists_fill
  obtain ⟨a, b, f, ht, F, P, heq⟩ := hpatch 0
  obtain ⟨z, hz, hd⟩ := G.deg P ht

  have hg : ∀ w, g (cinv g (ball 0 1) w) = w := fun w => CEmb.apply_cinv (G.surj ▸ trivial)
  have hgb : ∀ w, cinv g (ball 0 1) w ∈ ball (0 : ℂ) 1 := fun w => CEmb.cinv_mem (G.surj ▸ trivial)
  let D : ℂ → S := fun z => if ‖z‖ < 1 then e (g z) else onCirc γ (dirC z)
  have hD : EqOn D (fun z => e (g z)) (ball 0 1) := fun z hz => if_pos (mem_ball_zero_iff.1 hz)
  have hD' : ∀ θ : Circ, D θ = onCirc γ θ := fun θ => by
    simp only [D, norm_eq_of_mem_sphere θ, lt_irrefl, if_false, dirC_coe]
  have E2 : SEmb (fun z => e (g z)) (ball 0 1) := E.comp G.emb (mapsTo_univ _ _)
  have A : PEmb (fun w => cinv g (ball 0 1) (sinv e univ (f w))) (rect a b 0 1) :=
    PEmb.of_one (P.emb.comp G.emb.inv fun w _ => show _ ∈ g '' ball 0 1 by rw [G.surj]; trivial) (isPreconnected_rect _ _ _ _)
      hz hd
  have H : SPos (fun w => e (g (cinv g (ball 0 1) (sinv e univ (f w))))) (rect a b 0 1) :=
    F.pos.congr fun w hw => by simp only [hg]; exact (heq hw).symm
  have P2 : SPos (fun z => e (g z)) (ball 0 1) :=
    SPos.of_comp E2 (convex_ball _ _).isPreconnected A (fun w _ => hgb _) H hz
  have hDb : ∀ t, D (circ t) = γ t := fun t => by rw [hD', onCirc_circ B.per]
  refine ⟨D, fun z hz => ?_, hDb, ?_, P2.congr hD, fun t => ?_⟩
  · rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · have hb : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)
      exact ((E2.cont.continuousAt hb).congr (hD.eventuallyEq_of_mem hb).symm).continuousWithinAt
    · let θ : Circ := ⟨z, mem_sphere_zero_iff_norm.2 h⟩
      obtain ⟨t, ht⟩ := circ_surj θ
      change Tendsto D (𝓝[closedBall 0 1] (θ : ℂ)) (𝓝 (D θ))
      rw [← ball_union_sphere, nhdsWithin_union, tendsto_sup, ← ht, hDb]
      constructor
      · have : Tendsto (fun z => e (g z)) (inAt (circ t)) (𝓝 (γ t)) := by
          have := (hle t).2
          rwa [← hmap, ← G.side, Filter.map_map] at this
        exact this.congr' (mem_of_superset self_mem_nhdsWithin fun w hw => (hD hw).symm)
      · have : Tendsto (fun w => onCirc γ (dirC w)) (𝓝 (circ t : ℂ)) (𝓝 (γ t)) := by
          have h0 : (circ t : ℂ) ≠ 0 := fun h => by
            have := norm_eq_of_mem_sphere (circ t); rw [h, norm_zero] at this; norm_num at this
          have := ((continuous_onCirc B.cont B.per).continuousAt.comp
            (continuousAt_dirC h0)).tendsto
          rwa [comp_apply, dirC_coe, onCirc_circ B.per] at this
        refine (this.mono_left nhdsWithin_le_nhds).congr'
          (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
        simp [D, mem_sphere_zero_iff_norm.1 hw]
  · rw [hD.image_eq, ← image_image, G.surj]
  · rw [← hmap, ← G.side, Filter.map_map]
    exact map_congr (mem_of_superset self_mem_nhdsWithin fun w hw => hD hw)

/-- A proper filter in `C` escaping every compact subset of `C` meets some side filter. -/
lemma Cell.meets {C : Set S} {γ : ℝ → S} {σ : ℝ → Filter S} {g : ℂ → S} (G : Cell C γ σ g)
    {L : Filter S} [L.NeBot] (hL : C ∈ L) (hesc : ∀ M, IsCompact M → M ⊆ C → Mᶜ ∈ L) :
    ∃ t, (L ⊓ σ t).NeBot := by
  by_contra hno
  push Not at hno
  have key : ∀ θ : Circ, ∃ U ∈ 𝓝 (θ : ℂ), ∃ V ∈ L, ∀ z ∈ U, ‖z‖ < 1 → g z ∉ V := fun θ => by
    obtain ⟨t, rfl⟩ := circ_surj θ
    obtain ⟨V, hV, W, hW, hd⟩ := Filter.disjoint_iff.1 (disjoint_iff.2 (hno t))
    rw [← G.side] at hW
    obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hW)
    exact ⟨U, hU, V, hV, fun z hz hz1 hv => disjoint_left.1 hd hv
      (hs ⟨hz, mem_ball_zero_iff.2 hz1⟩)⟩
  choose U hU V hV hd using key
  obtain ⟨T, hT⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover'
    (fun z hz => interior (U ⟨z, hz⟩)) fun z hz => interior_mem_nhds.2 (hU ⟨z, hz⟩)
  let M := closedBall (0 : ℂ) 1 \ ⋃ θ ∈ T, interior (U θ)
  have hM : IsCompact M := (isCompact_closedBall _ _).diff
    (isOpen_biUnion fun _ _ => isOpen_interior)
  have hMb : M ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun e => hz.2 (by
      obtain ⟨θ, hθ, h⟩ := mem_iUnion₂.1 (hT (mem_sphere_zero_iff_norm.2 e))
      exact mem_iUnion₂.2 ⟨θ, hθ, h⟩))
  have hVall : ∀ᶠ y in L, ∀ θ ∈ T, y ∈ V θ := (eventually_all_finset T).2 fun θ _ => hV θ
  obtain ⟨y, hy, hyM, hyV⟩ := Filter.nonempty_of_mem (inter_mem hL (inter_mem
    (hesc _ (hM.image_of_continuousOn (G.pos.cont.mono hMb))
      (G.image ▸ image_mono hMb)) hVall))
  rw [← G.image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have : z ∈ ⋃ θ ∈ T, interior (U θ) := by
    by_contra h; exact hyM ⟨z, ⟨ball_subset_closedBall hz, h⟩, rfl⟩
  obtain ⟨θ, hθ, h⟩ := mem_iUnion₂.1 this
  exact hd θ z (interior_subset h) (mem_ball_zero_iff.1 hz) (hyV θ hθ)

end
end Fried.Invariance
