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

public import Fried.Invariance.Splice

/-! Consequences of filling the faces of a web, and the filling of a drawing. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Growth (cl cl_mem cl_eq continuous_cl lerp cat cat_apply continuous_cat'
  exists_int_add mem01 mem11 one_sub_mem one_sub_mem' zpow_succ_apply zpow_add_apply
  zpow_nat_apply)
open Fried.Surface (polar)

noncomputable section

/-- A compact connected surface is not an open disc. -/
lemma not_fills_empty (S : Surface) : ¬ Fills (∅ : Set S) := fun h => by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨e⟩ := h x (notMem_empty x)
  have hu : connectedComponentIn (∅ : Set S)ᶜ x = univ := by
    rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have : CompactSpace (connectedComponentIn (∅ : Set S)ᶜ x) :=
    isCompact_iff_compactSpace.1 (hu ▸ isCompact_univ)
  have : CompactSpace ℂ := (Homeomorph.unitBall.trans e.symm).symm.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

namespace Web
variable {Δ : Type} {S : Surface} (W : Web Δ S)

lemma nth_zero (d : Δ) : W.nth d 0 = d := rfl

lemma loop_zero (d : Δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : W.loop d u = W.edge d u := by
  simpa [nth_zero] using W.loop_apply d 0 hu

lemma loop_one (d : Δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : W.loop d (1 + u) = W.edge (W.step d) u := by
  have := W.loop_apply d 1 hu
  rw [show W.nth d 1 = W.step d from (W.nth_succ d 0).trans (congrArg W.step (W.nth_zero d)),
    Int.cast_one] at this
  exact this

lemma loop_neg (d : Δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    W.loop d (u - 1) = W.edge (W.step.symm d) u := by
  have := W.loop_apply d (-1) hu
  rw [show W.nth d (-1) = W.step.symm d by
    rw [Equiv.eq_symm_apply, ← nth_succ]; rfl] at this
  rw [← this]; congr 1; push_cast; ring

lemma opp_nxt_eq (d : Δ) : W.opp (W.nxt d) = W.step.symm d := by
  rw [← nxt_step_symm, opp_opp]

lemma step_eq_of_nxt {d e : Δ} (h : W.nxt e = W.opp d) : W.step d = e := by
  rw [step_apply, ← h, Equiv.symm_apply_apply]

variable (hF : Fills W.K)
include hF in

/-- A label constant around vertices and along edges is constant. -/
lemma const_label {L : Type} (l : Δ → L) (hv : ∀ d e, W.edge d 0 = W.edge e 0 → l d = l e)
    (ho : ∀ d, l (W.opp d) = l d) (d e : Δ) : l d = l e := by
  have := W.finite
  have hs : ∀ d, l (W.step d) = l d := fun d => by rw [step_apply, hv _ _ (W.prv_vert _), ho]
  have hz' : ∀ (k : ℤ) d, l (W.nth d k) = l d := fun k d => by
    unfold nth
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [zpow_succ_apply, hs, ih]
    | pred n ih => rw [← hs, ← zpow_succ_apply, sub_add_cancel, ih]
  let M := (⋃ d' ∈ {d' | l d' = l d}, W.edge d' '' Icc 0 1) ∪ ⋃ d' ∈ {d' | l d' = l d}, W.face d'
  have hE : ∀ d', l d' = l d → ∀ t ∈ Icc (0 : ℝ) 1, W.edge d' t ∈ M := fun d' h t ht =>
    .inl (mem_iUnion₂.2 ⟨d', h, t, ht, rfl⟩)
  have hFc : ∀ d', l d' = l d → W.face d' ⊆ M := fun d' h =>
    (subset_biUnion_of_mem (u := W.face) (s := {d' | l d' = l d}) h).trans subset_union_right
  have hcl : IsClosed M := by
    have : M = ⋃ d' ∈ {d' | l d' = l d}, W.cell hF d' 0 '' closedBall 0 1 := by
      ext x
      constructor
      · rintro (h | h)
        · obtain ⟨d', h', t, ht, rfl⟩ := mem_iUnion₂.1 h
          exact mem_iUnion₂.2 ⟨d', h', _, mem_closedBall_zero_iff.2 (W.norm_bpt d' t).le,
            (W.cell_bpt hF d' t).trans (W.loop_zero d' ht)⟩
        · obtain ⟨d', h', hx⟩ := mem_iUnion₂.1 h
          rw [← (W.isCell hF d' 0).image] at hx
          exact mem_iUnion₂.2 ⟨d', h', image_mono ball_subset_closedBall hx⟩
      · intro h
        obtain ⟨d', h', z, hz, rfl⟩ := mem_iUnion₂.1 h
        rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
        · exact hFc d' h' (W.cell_mem hF d' h1)
        · obtain ⟨t, ht⟩ := (W.isCell hF d' 0).bdry' h1
          rw [ht, rim]
          obtain ⟨k, u, hu, ek⟩ := exists_int_add (W.len d' * t + 0)
          rw [ek, W.loop_apply d' k hu]
          exact hE _ ((hz' k d').trans h') u hu
    rw [this]
    exact (toFinite _).isClosed_biUnion fun d' _ =>
      ((isCompact_closedBall _ _).image_of_continuousOn (W.isCell hF d' 0).cont).isClosed
  have hopen : IsOpen M := isOpen_iff_mem_nhds.2 fun x hx => by
    rcases hx with hx | hx
    · obtain ⟨d', h', t, ht, rfl⟩ := mem_iUnion₂.1 hx
      have h' : l d' = l d := h'
      obtain ⟨f, s, hs', hf, ef⟩ : ∃ f, ∃ s ∈ Ico (0 : ℝ) 1, l f = l d ∧ W.edge f s = W.edge d' t := by
        rcases ht.2.lt_or_eq with h1 | rfl
        · exact ⟨d', t, ⟨ht.1, h1⟩, h', rfl⟩
        · exact ⟨_, 0, zero_mem_Ico, (ho d').trans h', (W.edge_one d').symm⟩
      rw [← ef]
      rcases hs'.1.eq_or_lt with rfl | h0
      · let v := W.vert f
        have hl : ∀ a : W.Out v, l a = l d := fun a => (hv a f a.2).trans hf
        have : ∀ᶠ y in 𝓝 (W.edge f 0), ∀ a : W.Out v, y ∈ (W.vfan v).sec a → y ∈ M :=
          eventually_all.2 fun a => by
            have h := W.face_mem a zero_mem_Ico
            rw [W.sd_fan v a, Fan.side, (W.vfan v).cut_nonneg a le_rfl] at h
            have h2 : ∀ᶠ y in 𝓝[(W.vfan v).sec a] (W.edge a 0), y ∈ M :=
              mem_of_superset h (hFc a (hl a))
            rw [a.2] at h2
            exact eventually_nhdsWithin_iff.1 h2
        filter_upwards [this, (W.vfan v).isOpen_nb.mem_nhds (W.vfan v).center_mem] with y hy hn
        by_cases hK : y ∈ W.K
        · obtain ⟨a, t, ht, rfl⟩ := (W.vfan v).mem_nb hn hK
          exact hE a (hl a) t ⟨ht.1, by linarith [ht.2, (W.vfan v).le a]⟩
        · obtain ⟨a, ha⟩ := (W.vfan v).exists_sec hn hK
          exact hy a ha
      · have hs2 : s ∈ Ioo (0 : ℝ) 1 := ⟨h0, hs'.2⟩
        have h1 := W.face_mem f hs'
        have h2 := W.face_mem (W.opp f) (Ioo_subset_Ico_self (one_sub_mem' hs2))
        rw [W.sd_pos h0] at h1
        rw [W.sd_pos (one_sub_mem' hs2).1] at h2
        exact (W.mid f hs2).nbhd M (mem_of_superset h1 (hFc _ hf))
          (mem_of_superset h2 (hFc _ ((ho f).trans hf)))
          (mem_of_superset (Icc_mem_nhds hs2.1 hs2.2) fun s hs => hE f hf s hs)
    · obtain ⟨d', h', hx⟩ := mem_iUnion₂.1 hx
      exact mem_of_superset ((W.isOpen_face d').mem_nhds hx) (hFc d' h')
  have huniv := IsClopen.eq_univ ⟨hcl, hopen⟩ ⟨_, hE d rfl 0 mem01⟩
  rcases (huniv ▸ mem_univ _ : W.edge e 0 ∈ M) with h | h
  · obtain ⟨d', h', t, ht, et⟩ := mem_iUnion₂.1 h
    rcases W.vert_eq ht et with rfl | rfl
    · exact h'.symm.trans (hv _ _ et)
    · rw [edge_one] at et
      exact h'.symm.trans ((ho d').symm.trans (hv _ _ et))
  · obtain ⟨d', -, hx⟩ := mem_iUnion₂.1 h
    exact absurd (W.mem_K e mem01) (disjoint_left.1 (W.face_off d') hx)

/-- The boundary of a face. -/
def rimPer (d : Δ) : Per S (W.len d) := ⟨W.loop d, W.continuous_loop d, W.cat_per d W.edge⟩

include hF in
lemma nullhomotopic_rim (d : Δ) : (W.rimPer d).loop.Nullhomotopic := by
  refine ⟨W.cell hF d 0 0, Growth.homotopic_of_per
    (fun r t => W.cell hF d 0 (mix (cl r) (circ t) 0)) ?_ (fun r _ t => ?_) (fun t => ?_)
    fun t => ?_⟩
  · exact (W.isCell hF d 0).cont.comp_continuous
      (continuous_mix (continuous_cl.comp (continuous_subtype_val.comp continuous_fst))
        (by fun_prop) continuous_const)
      fun z => mem_closedBall_zero_iff.2 (norm_mix_le (cl_mem _) (norm_polar1 _).le (by simp))
  · simp only [circ_add_one]
  · simp only [cl_eq mem01, mix_zero]
    rw [(W.isCell hF d 0).bdry, rim, add_zero, Per.loop_apply]; rfl
  · simp [cl_eq mem11]

include hF in
/-- Cut the corner of the face of `d` at position `0`, replacing `[a, b]` of `γ`. -/
lemma cut_chord (d : Δ) {N a b c : ℝ} (hab : a < b) (hb : b < a + N) (hl : b - a < W.len d)
    (γ : Per S N) (hγ : ∀ x ∈ Icc a b, W.loop d (x + c) = γ x) :
    ∃ (γ' : Per S N) (q : ℝ → S), γ'.toFun = splice N a b γ q ∧ γ.loop.Homotopic γ'.loop ∧
      q a = γ a ∧ q b = γ b ∧ ∀ x ∈ Ioo a b, q x ∉ W.K := by
  have hl' : 0 < b - a := sub_pos.2 hab
  let q : ℝ → ℂ := fun x => mix (cl ((x - a) / (b - a))) (W.bpt d (a + c)) (W.bpt d (b + c))
  have qa : q a = W.bpt d (a + c) := by simp [q, cl_eq mem01]
  have qb : q b = W.bpt d (b + c) := by simp [q, hl'.ne', cl_eq mem11]
  have H := W.phom_cell hF d (a := a) (b := b) (p := fun x => W.bpt d (x + c)) (q := q)
    ((W.continuous_bpt d).comp (by fun_prop))
    (continuous_mix (by fun_prop) continuous_const continuous_const)
    (fun x => (W.norm_bpt d _).le)
    (fun x => norm_mix_le (cl_mem _) (W.norm_bpt d _).le (W.norm_bpt d _).le) qa.symm qb.symm
  have H' := H.congr hab.le (fun x hx => (W.cell_bpt hF d _).trans (hγ x hx)) fun _ _ => rfl
  obtain ⟨γ', e, hh⟩ := H'.cut hab hb γ
  refine ⟨γ', _, e, hh, ?_, ?_, fun x hx => ?_⟩
  · simp only [qa]; exact (W.cell_bpt hF d _).trans (hγ a (left_mem_Icc.2 hab.le))
  · simp only [qb]; exact (W.cell_bpt hF d _).trans (hγ b (right_mem_Icc.2 hab.le))
  · refine disjoint_left.1 (W.face_off d) (W.cell_mem hF d ?_)
    have : (x - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.2 hx.1) hl', (div_lt_one hl').2 (by linarith [hx.2])⟩
    simp only [q, cl_eq (Ioo_subset_Icc_self this)]
    exact norm_mix_lt this (W.norm_bpt d _).le (W.norm_bpt d _).le
      (W.bpt_ne d (by linarith) (by linarith))

end Web

/-! ### Drawings as webs -/

lemma ccw_ne {Q : Type} (d : Dart Q) : ccw d ≠ d := fun h => by
  obtain ⟨x, _ | _⟩ := d <;> simp at h

lemma dart_cases4 {Q : Type} {d e : Dart Q} (h : e.1.1 = d.1.1) :
    e = d ∨ e = ccw d ∨ e = ccw (ccw d) ∨ e = cw d := by
  obtain ⟨⟨q, b⟩, k⟩ := d
  obtain ⟨⟨q', b'⟩, k'⟩ := e
  simp only at h; subst h
  cases b <;> cases k <;> cases b' <;> cases k' <;> simp [halfTurn]

namespace Drawing
variable {Q : Type} {Γ : Grid Q} {S : Surface} (D : Drawing Γ S)

lemma vert_iff {d e : Dart Q} : D.edge d 0 = D.edge e 0 ↔ d.1.1 = e.1.1 :=
  ⟨fun h => by
    rcases D.inj d e 0 zero_mem_Ico 0 zero_mem_Ico h with h | ⟨rfl, -⟩ | ⟨-, h⟩
    · exact h.2.2
    · rfl
    · norm_num at h, D.vert d e⟩

/-- The web of a drawing. -/
def web (hne : ∀ d, Γ.opp d ≠ d) : Web (Dart Q) S where
  finite := haveI := Γ.finite; inferInstance
  edge := D.edge
  cont := D.cont
  opp := Γ.opp
  opp_opp := Γ.opp_opp
  opp_ne := hne
  edge_opp := D.opp
  inj d e s hs t ht h := (D.inj d e s hs t ht h).imp_left fun h => ⟨h.1, h.2.1⟩
  other d := ⟨ccw d, ccw_ne d, D.vert _ _ (ccw_fst d)⟩

variable {hne : ∀ d, Γ.opp d ≠ d}

lemma web_step (hrot : ∀ d, (D.web hne).nxt d = ccw d) : (D.web hne).step = Γ.step :=
  Equiv.ext fun d => (D.web hne).step_eq_of_nxt (by rw [hrot]; exact Γ.ccw_step d)

lemma web_loop (hrot : ∀ d, (D.web hne).nxt d = ccw d) (d : Dart Q) (k : ℤ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (D.web hne).loop d (k + θ + -(1 / 2)) = D.walk ((Γ.step ^ k) d) θ := by
  have hn : ∀ k, (D.web hne).nth d k = (Γ.step ^ k) d := fun k => by
    rw [Web.nth, D.web_step hrot]
  rcases le_total θ (1 / 2) with h | h
  · rw [show (k : ℝ) + θ + -(1 / 2) = ((k - 1 : ℤ) : ℝ) + (θ + 1 / 2) by push_cast; ring,
      (D.web hne).loop_apply d _ ⟨by linarith [hθ.1], by linarith⟩, ← Web.nth_pred, hn, hrot,
      D.walk_lo _ h]
    change D.edge (Γ.opp _) _ = _
    rw [D.opp _ _ ⟨by linarith [hθ.1], by linarith⟩]; congr 1; ring
  · rw [show (k : ℝ) + θ + -(1 / 2) = k + (θ - 1 / 2) by ring,
      (D.web hne).loop_apply d _ ⟨by linarith, by linarith [hθ.2]⟩, hn, D.walk_hi _ h]; rfl

/-- Filling the faces of a drawing whose rotation is that of the grid. -/
def fill (hrot : ∀ d, (D.web hne).nxt d = ccw d) (hF : Fills (D.web hne).K) [Nonempty Q] :
    Fill D where
  disc r := (D.web hne).cell hF r (-(1 / 2))
  cont d := ((D.web hne).isCell hF _ _).cont
  bdry d θ hθ := by
    have hl : (D.web hne).len (Γ.rep d) = Γ.nsec d := by rw [Web.len, D.web_step hrot]; exact Γ.nsec_rep d
    have hN : (Γ.nsec d : ℝ) ≠ 0 := by exact_mod_cast (Γ.nsec_pos d).ne'
    have := ((D.web hne).isCell hF (Γ.rep d) (-(1 / 2))).bdry ((Γ.idx d + θ) / Γ.nsec d)
    rw [coe_circ, ← polar_scale] at this
    rw [this, Web.rim, hl, mul_div_cancel₀ _ hN]
    have := D.web_loop hrot (Γ.rep d) (Γ.idx d) hθ
    rwa [zpow_nat_apply, Grid.iter_idx, Int.cast_natCast] at this
  inj d e z w hz hw h := by
    have G := (D.web hne).isCell hF (Γ.rep d) (-(1 / 2))
    have G' := (D.web hne).isCell hF (Γ.rep e) (-(1 / 2))
    have hzd : (D.web hne).cell hF (Γ.rep d) (-(1 / 2)) z ∈ (D.web hne).face (Γ.rep d) :=
      G.image ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 hz)
    rcases hw.lt_or_eq with hw | hw
    · have hwe : (D.web hne).cell hF (Γ.rep e) (-(1 / 2)) w ∈ (D.web hne).face (Γ.rep e) :=
        G'.image ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 hw)
      rw [← h] at hwe
      obtain ⟨x, -, ex⟩ := (D.web hne).face_eq (Γ.rep d)
      obtain ⟨y, -, ey⟩ := (D.web hne).face_eq (Γ.rep e)
      have hc := (D.web hne).sameCycle_of_face hF (d := Γ.rep d) (e := Γ.rep e) (by
        rw [ex] at hzd ⊢; rw [ey] at hwe ⊢
        rw [connectedComponentIn_eq hzd, connectedComponentIn_eq hwe])
      rw [D.web_step hrot] at hc
      have hr := Γ.rep_eq hc
      rw [Grid.rep_rep, Grid.rep_rep] at hr
      rw [← hr] at h
      exact ⟨hr, G.pos.inj (mem_ball_zero_iff.2 hz) (mem_ball_zero_iff.2 hw) h⟩
    · obtain ⟨t, ht⟩ := G'.bdry' hw
      rw [h, ht] at hzd
      exact absurd ((D.web hne).loop_mem _ _) (disjoint_left.1 ((D.web hne).face_off _) hzd)
  surj x := by
    by_cases hx : x ∈ (D.web hne).K
    · obtain ⟨d, t, ht, rfl⟩ := (D.web hne).exists_Ico hx
      obtain ⟨k, hk⟩ := Γ.sameCycle_rep d
      have hN := ((D.web hne).len_pos (Γ.rep d)).ne'
      refine ⟨d, circ ((k + t + 1 / 2) / (D.web hne).len (Γ.rep d)), (norm_polar1 _).le, ?_⟩
      rw [((D.web hne).isCell hF (Γ.rep d) (-(1 / 2))).bdry, Web.rim, mul_div_cancel₀ _ hN,
        show (k : ℝ) + t + 1 / 2 + -(1 / 2) = k + t by ring,
        (D.web hne).loop_apply _ k (Ico_subset_Icc_self ht), Web.nth, D.web_step hrot, hk]
    · obtain ⟨d, hd⟩ := (D.web hne).exists_face hx
      obtain ⟨k, hk⟩ := Γ.sameCycle_rep d
      have := (D.web hne).face_zpow (Γ.rep d) k
      rw [D.web_step hrot, hk] at this
      rw [this, ← ((D.web hne).isCell hF (Γ.rep d) (-(1 / 2))).image] at hd
      obtain ⟨z, hz, rfl⟩ := hd
      exact ⟨d, z, (mem_ball_zero_iff.1 hz).le, rfl⟩
  pos d := by
    obtain ⟨w, -, hw⟩ := ((D.web hne).isCell hF (Γ.rep d) (-(1 / 2))).pos.exists_pos
      (mem_ball_self one_pos)
    have : Thurston.cplx ⁻¹' ball (0 : ℂ) 1 = openDisc := by
      ext w; exact mem_ball_zero_iff (a := Thurston.cplx w)
    unfold SPosAt at hw
    exact ⟨_, this ▸ hw⟩

end Drawing

end
end Fried.Invariance
