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

public import Fried.Invariance.Signs

/-! The rotation system of a web is intrinsic. Crossings of a filling pair are transverse and
the faces are not bigons. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Growth (Fr mem01 mem11 one_sub_mem one_sub_mem' zpow_succ_apply zpow_add_apply
  zpow_nat_apply halfTurn_halfTurn)
open Fried.NormalForm (Cross Cyc)

noncomputable section

/-! ### The rotation is intrinsic -/

/-- Near `γ 0`, the left side of `γ` and the left side of `γ'` near `1` share a connected
region. -/
def Adj {S : Surface} (K : Set S) (γ γ' : ℝ → S) : Prop :=
  ∀ U ∈ 𝓝 (γ 0), ∀ δ > (0 : ℝ), ∃ M ⊆ U \ K, IsPreconnected M ∧
    ∃ t ∈ Ioo 0 δ, ∃ s ∈ Ioo 0 δ, M ∈ lft K γ t ∧ M ∈ lft K γ' (1 - s)

namespace Web
variable {Δ : Type} {S : Surface} (W : Web Δ S)

lemma adj_nxt (d : Δ) : Adj W.K (W.edge d) (W.edge (W.opp (W.nxt d))) := fun U hU δ hδ => by
  obtain ⟨ε, hε, hε4, f, F, -, e⟩ := W.corner_flank d
  have hc : ContinuousAt (W.crn d) 0 :=
    ((W.continuous_loop d).continuousAt (x := 0)).congr
      (mem_of_superset (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)
        fun t ht => W.loop_crn d ht)
  have hU' : ∀ᶠ s in 𝓝 (0 : ℝ), W.crn d s ∈ interior U ∧ s ∈ Ioo (-δ) δ := by
    refine Eventually.and (hc.eventually (p := fun y => y ∈ interior U) ?_)
      (Ioo_mem_nhds (by linarith) hδ)
    rw [W.crn_nonneg d le_rfl]; exact interior_mem_nhds.2 hU
  obtain ⟨a, b, h1, h0, h2, h3⟩ := exists_sub (a := -ε) (b := ε) ⟨by linarith, hε⟩ hU'
  obtain ⟨f', G, hm, e'⟩ := F.shrink h1 (h0.1.trans h0.2) h2 isOpen_interior fun s hs => (h3 s hs).1
  have ha := (h3 a (left_mem_Icc.2 (h0.1.trans h0.2).le)).2.1
  have hb := (h3 b (right_mem_Icc.2 (h0.1.trans h0.2).le)).2.2
  have ht : b / 2 ∈ Ioo 0 ε := ⟨by linarith [h0.2], by linarith [h0.2]⟩
  have hs : -a / 2 ∈ Ioo 0 ε := ⟨by linarith [h0.1], by linarith [h0.1]⟩
  have mem : ∀ s ∈ Ioo a b, f' '' rect a b 0 1 ∈ map f (upAt s) := fun s hs => by
    rw [← e']
    exact mem_map.2 (mem_of_superset (rect_mem_upAt hs one_pos) fun z hz => mem_image_of_mem f' hz)
  refine ⟨_, ?_, (isPreconnected_rect a b 0 1).image f' G.pos.cont, b / 2,
    ⟨ht.1, by linarith [h0.2]⟩, -a / 2, ⟨hs.1, by linarith [h0.1]⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨interior_subset (hm (rect_sub_crect _ _ _ _ hz)), G.off hz⟩
  · rw [← W.sd_pos ht.1, ← (e _ ht).1]; exact mem _ ⟨by linarith [h0.1, h0.2], by linarith [h0.2]⟩
  · rw [← W.sd_pos (by linarith [hs.2]), ← (e _ hs).2]
    exact mem _ ⟨by linarith [h0.1], by linarith [h0.1, h0.2]⟩

lemma isOpen_sec (v : W.Vert) (a : W.Out v) : IsOpen ((W.vfan v).sec a) :=
  ((W.vfan v).pos.toSEmb.mono (((W.vfan v).R.isCut a).isOpen_wedge.inter isOpen_ball)
    (inter_subset_right.trans (W.vfan v).ball_sub)).isOpen_image

lemma nxt_eq_of_adj {d e : Δ} (hv : W.edge e 0 = W.edge d 0)
    (h : Adj W.K (W.edge d) (W.edge (W.opp e))) : W.nxt d = e := by
  let v := W.vert d
  let F := W.vfan v
  let a : W.Out v := ⟨d, rfl⟩
  let b : W.Out v := ⟨W.nxt.symm e, (W.prv_vert e).trans hv⟩
  obtain ⟨M, hM, hMc, t, ht, s, hs, h1, h2⟩ :=
    h F.nb (F.isOpen_nb.mem_nhds F.center_mem) F.ε F.εpos
  have h1' : M ∈ F.side a t := by
    rw [← W.sd_out v a ht, W.sd_pos ht.1]; exact h1
  have h2' : M ∈ F.side b (-s) := by
    rw [← W.sd_in v b hs, W.sd_pos (by linarith [hs.2, W.ε_lt v a])]
    change M ∈ lft W.K (W.edge (W.opp (W.nxt (W.nxt.symm e)))) _
    rwa [Equiv.apply_symm_apply]
  have := (F.isLft a (F.out_mem ht)).neBot
  have := (F.isLft b (F.in_mem hs)).neBot
  obtain ⟨y, hy, hy'⟩ := Filter.nonempty_of_mem (inter_mem h1' (F.side_mem a t))
  obtain ⟨z, hz, hz'⟩ := Filter.nonempty_of_mem (inter_mem h2' (F.side_mem b (-s)))
  by_contra hne
  have hab : a ≠ b := fun h => hne (by
    have : d = W.nxt.symm e := congrArg Subtype.val h
    rw [this, Equiv.apply_symm_apply])
  have hsub : M ⊆ F.sec a := hMc.subset_left_of_subset_union (W.isOpen_sec v a)
    (isOpen_biUnion (s := {c | c ≠ a}) fun c _ => W.isOpen_sec v c)
    (disjoint_iUnion₂_right.2 fun c hc => F.disjoint_sec (Ne.symm hc))
    (fun w hw => by
      obtain ⟨c, hc⟩ := F.exists_sec (hM hw).1 (hM hw).2
      by_cases hca : c = a
      · exact .inl (hca ▸ hc)
      · exact .inr (mem_iUnion₂.2 ⟨c, hca, hc⟩)) ⟨y, hy, hy'⟩
  exact disjoint_left.1 (F.disjoint_sec hab) (hsub hz) hz'

lemma nxt_eq_iff {d e : Δ} (hv : W.edge e 0 = W.edge d 0) :
    W.nxt d = e ↔ Adj W.K (W.edge d) (W.edge (W.opp e)) :=
  ⟨fun h => h ▸ W.adj_nxt d, W.nxt_eq_of_adj hv⟩

end Web

/-! ### Transversality -/

variable {S : Surface} {A B : Type} (P : FillingPair S A B) (sg : Cross P → Bool)

lemma cedge_mem (d : Dart (Cross P)) (t : ℝ) : cedge P sg d t ∈ ⋃ v, range (P.curve v) := by
  obtain ⟨k, q, rfl | rfl⟩ := dart_cases' (sg := sg) d
  · rw [cedge_f]; exact mem_iUnion.2 ⟨_, _, rfl⟩
  · rw [cedge_o]; exact mem_iUnion.2 ⟨_, _, rfl⟩

lemma range_sub_cweb (k : Bool) (q : Cross P) :
    range (P.curve ((cycK P k).lab q)) ⊆ (cweb P sg).K := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, hr, u, hu, rfl⟩ := (cycK P k).exists_arc q x
  have := (cweb P sg).mem_K (fdart sg k r) (Ico_subset_Icc_self hu)
  rwa [cweb_edge, cedge_f, arcPt, hr] at this

lemma not_fewer (q : Cross P) :
    ¬ intersectionNumber (P.curve (.inl q.a)) (P.curve (.inr q.b)) <
      crossings (P.curve (.inl q.a)) (P.curve (.inr q.b)) := by
  rw [(P.minimal q.a q.b).2]; exact lt_irrefl _

lemma cweb_nxt_fst (d : Dart (Cross P)) : ((cweb P sg).nxt d).1.1 = d.1.1 :=
  (drawn P sg).vert_iff.1 ((cweb P sg).nxt_vert d)

variable {P sg}

lemma quarter_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) : t ∈ Icc (0 : ℝ) 1 :=
  ⟨ht.1, by linarith [ht.2]⟩

lemma quarter_mem' {t : ℝ} (ht : t ∈ Icc (-(1 / 4) : ℝ) 0) : -t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The two halves of a curve of the first family are not consecutive around a crossing. -/
lemma nxt_ne_turn (hF : Fills (cweb P sg).K) (x : Fr (Cross P)) :
    (cweb P sg).nxt (x, false) ≠ (halfTurn x, false) := fun h => by
  refine not_fewer P x.1 ((cweb P sg).corner_fewer hF (x, false) (track P sg x)
    (P.essential _).1 (P.essential _).1 (P.minimal _ _).1 (range_sub_cweb P sg true x.1)
    (fun t ht => ?_) ?_)
  · change _ = trk P sg x t
    rcases le_total t 0 with h0 | h0
    · rw [(cweb P sg).crn_nonpos _ h0, h, cweb_edge, ← trk_neg P sg x (quarter_mem' ⟨ht.1, h0⟩), neg_neg]
    · rw [(cweb P sg).crn_nonneg _ h0, trk_zero P sg x (quarter_mem ⟨h0, ht.2⟩)]; rfl
  · change trk P sg x 0 ∈ _
    rw [trk_zero P sg x mem01, cedge_zero]; exact pt_mem_right P _

lemma nxt_snd (hF : Fills (cweb P sg).K) (d : Dart (Cross P)) :
    ((cweb P sg).nxt d).2 = !d.2 := by
  have key : ∀ x, ((cweb P sg).nxt (x, false)).2 = true := fun x => by
    rcases dart_cases4 (cweb_nxt_fst P sg (x, false)) with h | h | h | h
    · exact absurd h ((cweb P sg).nxt_ne _)
    · rw [h]; rfl
    · exact absurd h (nxt_ne_turn hF x)
    · rw [h]; rfl
  obtain ⟨x, _ | _⟩ := d
  · exact key x
  · rcases dart_cases4 (cweb_nxt_fst P sg (x, true)) with h | h | h | h
    · exact absurd h ((cweb P sg).nxt_ne _)
    · rw [h]; rfl
    · exfalso
      have c : ∀ b, (cweb P sg).nxt ((x.1, b), false) = (x, true) := fun b => by
        have h1 := cweb_nxt_fst P sg ((x.1, b), false)
        have h2 := key (x.1, b)
        have h3 : (cweb P sg).nxt ((x.1, b), false) ≠ (halfTurn x, true) := fun e => by
          have := (cweb P sg).nxt.injective (e.trans h.symm); simp at this
        generalize (cweb P sg).nxt ((x.1, b), false) = e at h1 h2 h3
        obtain ⟨⟨q, c⟩, k⟩ := e
        obtain ⟨q', b'⟩ := x
        simp only at h1 h2; subst h1 h2
        cases c <;> cases b' <;> simp_all [halfTurn]
      have := (cweb P sg).nxt.injective ((c false).trans (c true).symm); simp at this
    · rw [h]; rfl


/-! ### Choice of signs -/

variable (P) in
/-- The sign of a crossing: the curve of the second family turns left off the first. -/
def sgn (q : Cross P) : Bool :=
  @decide ((cweb P fun _ => false).nxt ((q, false), false) = fdart (fun _ => false) true q)
    (Classical.dec _)

lemma sgn_iff (q : Cross P) :
    sgn P q = true ↔ (cweb P fun _ => false).nxt ((q, false), false) = fdart (fun _ => false) true q :=
  @decide_eq_true_iff _ (Classical.dec _)

lemma cweb_K_eq (sg sg' : Cross P → Bool) : (cweb P sg).K = (cweb P sg').K := by
  have sub : ∀ sg sg' : Cross P → Bool, (cweb P sg).K ⊆ (cweb P sg').K := fun sg sg' y hy => by
    obtain ⟨d, t, -, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨k, q, rfl | rfl⟩ := dart_cases' (sg := sg) d
    · rw [cweb_edge, cedge_f]; exact range_sub_cweb P sg' k q ⟨_, rfl⟩
    · rw [cweb_edge, cedge_o]; exact range_sub_cweb P sg' k q ⟨_, rfl⟩
  exact (sub _ _).antisymm (sub _ _)

lemma cedge_o' (k : Bool) (q : Cross P) :
    cedge P sg ((gridP P sg).opp (fdart sg k q)) = fun t => arcPt P k q (1 - t) :=
  funext (cedge_o k q)

lemma nxt_sgn (hF : Fills (cweb P (sgn P)).K) (q : Cross P) :
    (cweb P (sgn P)).nxt ((q, false), false) = ((q, false), true) := by
  have e0 : ∀ sg : Cross P → Bool, (cweb P sg).edge ((q, false), false) = arcPt P false q :=
    fun sg => cedge_f (sg := sg) false q
  have key : (cweb P (sgn P)).nxt ((q, false), false) = fdart (sgn P) true q ↔
      (cweb P fun _ => false).nxt ((q, false), false) = fdart (fun _ => false) true q := by
    have hv : ∀ sg : Cross P → Bool, (cweb P sg).edge (fdart sg true q) 0 =
        (cweb P sg).edge ((q, false), false) 0 := fun sg => (drawn P sg).vert (fdart sg true q) ((q, false), false) rfl
    rw [(cweb P _).nxt_eq_iff (hv _), (cweb P _).nxt_eq_iff (hv _), e0, e0, cweb_opp, cweb_opp,
      cweb_edge, cweb_edge, cedge_o', cedge_o', cweb_K_eq (sgn P) fun _ => false]
  rw [← sgn_iff] at key
  have h1 := cweb_nxt_fst P (sgn P) ((q, false), false)
  have h2 := nxt_snd hF ((q, false), false)
  generalize (cweb P (sgn P)).nxt ((q, false), false) = e at key h1 h2
  obtain ⟨⟨q', c⟩, k⟩ := e
  simp only [Bool.not_false] at h1 h2; subst h1 h2
  cases h : sgn P q' <;> cases c <;> simp_all [fdart, dirK]


lemma Web.nxt_nxt_ne {Δ : Type} (W : Web Δ S) {d e : Δ} (hv : W.edge e 0 = W.edge d 0)
    (h1 : e ≠ d) (h2 : e ≠ W.nxt d) : W.nxt (W.nxt d) ≠ d := fun h => by
  obtain ⟨n, hn⟩ := W.reach (W.vert d) ⟨d, rfl⟩ ⟨e, hv⟩
  have : ∀ n : ℕ, (W.nxt : Δ → Δ)^[n] d = d ∨ (W.nxt : Δ → Δ)^[n] d = W.nxt d := fun n => by
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      rcases ih with ih | ih <;> rw [ih]
      exacts [.inr rfl, .inl h]
  exact (this n).elim (fun e' => h1 (hn.symm.trans e')) fun e' => h2 (hn.symm.trans e')

lemma rot_sgn (hF : Fills (cweb P (sgn P)).K) (d : Dart (Cross P)) :
    (cweb P (sgn P)).nxt d = ccw d := by
  set W := cweb P (sgn P)
  have other : ∀ d e : Dart (Cross P), e.1.1 = d.1.1 → e.2 = !d.2 → e ≠ ccw d → e = cw d := fun d e h1 h2 h3 => by
    obtain ⟨⟨q, b⟩, k⟩ := d; obtain ⟨⟨q', b'⟩, k'⟩ := e
    obtain rfl : q' = q := h1
    cases b <;> cases k <;> cases b' <;> cases k' <;> simp_all [halfTurn]
  have follow : ∀ d : Dart (Cross P), W.nxt d = ccw d → W.nxt (ccw d) = ccw (ccw d) := fun d h => by
    by_contra hn
    have := other _ _ (cweb_nxt_fst P _ (ccw d)) (nxt_snd hF _) hn
    rw [cw_ccw] at this
    refine W.nxt_nxt_ne (e := cw d) ((drawn P _).vert _ _ (cw_fst d)) ?_ ?_ (by rw [h, this])
    · exact fun e => ccw_ne _ ((ccw_cw d).trans e.symm)
    · rw [h]; obtain ⟨⟨q, _ | _⟩, _ | _⟩ := d <;> simp [halfTurn]
  obtain ⟨⟨q, b⟩, k⟩ := d
  have s1 := nxt_sgn hF q
  have s2 := follow _ s1
  have s3 := follow _ s2
  have s4 := follow _ s3
  cases b <;> cases k <;> assumption


/-! ### Bigons -/

lemma Grid.opp_step_eq {Q : Type} (Γ : Grid Q) (d : Dart Q) (h : Γ.step (Γ.step d) = d) :
    Γ.opp (Γ.step d) = ccw d := by
  rw [← Grid.opp_opp Γ (ccw d), Γ.opp_ccw, (Equiv.eq_symm_apply _).2 h]

lemma Grid.step_ccw {Q : Type} (Γ : Grid Q) (d : Dart Q) (h : Γ.step (Γ.step d) = d) :
    Γ.step (ccw d) = (Γ.fwd d.2 d.1, d.2) := by
  rw [← Γ.opp_step_eq d h, Γ.step_opp, Grid.step_apply, cw_ccw]

lemma ccw_ccw {Q : Type} (d : Dart Q) : ccw (ccw d) = (halfTurn d.1, d.2) := by
  obtain ⟨x, _ | _⟩ := d <;> rfl

lemma Grid.step_ne {Q : Type} (Γ : Grid Q) (d : Dart Q) : Γ.step d ≠ d := fun h => by
  have := Γ.step_snd d
  rw [h] at this; simp at this

lemma adv_ne_self {x : Fr (Cross P)}
    (h : (gridP P sg).step ((gridP P sg).step (x, false)) = (x, false)) : adv P sg x ≠ x :=
  fun e => by
    rw [Grid.step_false, show (gridP P sg).fwd false x = x from e, Grid.step_true] at h
    have h' : halfTurn ((gridP P sg).fwd true x) = x := congrArg Prod.fst h
    exact opp_ne_self P sg (x, true) (Prod.ext h' rfl)

lemma no_bigon (hF : Fills (cweb P sg).K) (hrot : ∀ d, (cweb P sg).nxt d = ccw d)
    (x : Fr (Cross P)) : (gridP P sg).step ((gridP P sg).step (x, false)) ≠ (x, false) :=
  fun h => by
  set W := cweb P sg
  set Γ := gridP P sg
  have hs : W.step = Γ.step := (drawn P sg).web_step hrot
  have hf : W.opp (W.step (x, false)) = ccw (x, false) := by rw [hs]; exact Γ.opp_step_eq _ h
  have hN : (2 : ℝ) ≤ minimalPeriod (adv P sg) x := by
    have h1 := mper_pos (adv P sg) x
    have h2 : minimalPeriod (adv P sg) x ≠ 1 := fun e =>
      adv_ne_self h (minimalPeriod_eq_one_iff_isFixedPt.1 e)
    exact_mod_cast (show 2 ≤ minimalPeriod (adv P sg) x by omega)
  refine not_fewer P x.1 (W.bigon_fewer hF (x, false) (track P sg x)
    (P.essential _).1 (P.essential _).1 (P.minimal _ _).1 (range_sub_cweb P sg true x.1) hN
    (by rw [hs]; exact h) (by rw [hs]; exact Γ.step_ne _)
    (W.two_le_len (by rw [hs]; exact Γ.step_ne _)) (fun t ht => ?_)
    (fun t ht => (trk_zero P sg x ht).symm) (fun t ht => ?_) ?_)
  · rw [hf, W.crn_nonpos _ ht.2, hrot, ccw_ccw]
    change cedge P sg _ _ = trk P sg x t
    rw [← trk_neg P sg x (quarter_mem' ht), neg_neg]
  · rw [hf, hs, Γ.step_ccw _ h]
    exact (trk_one P sg x (quarter_mem ht)).symm
  · change trk P sg x 0 ∈ _
    rw [trk_zero P sg x mem01, cedge_zero]; exact pt_mem_right P _

lemma noBigon_sgn (hF : Fills (cweb P (sgn P)).K) (x : Fr (Cross P)) :
    halfTurn ((NormalForm.upP P (sgn P)).symm ((NormalForm.rightP P).symm x)) ≠ x := fun h => by
  refine no_bigon hF (rot_sgn hF) (halfTurn x) ?_
  rw [Grid.step_step]
  exact congrArg (·, false) ((halfTurn_halfTurn _).symm.trans (congrArg halfTurn h))

end
end Fried.Invariance
