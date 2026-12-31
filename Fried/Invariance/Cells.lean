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

public import Fried.Invariance.Web

/-! Filling the faces of an embedded graph whose complementary components are discs. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Growth (mem01 mem11 one_sub_mem one_sub_mem' cat cat_apply continuous_cat'
  exists_int_add zpow_succ_apply zpow_add_apply zpow_nat_apply)

noncomputable section

/-! ### Cycles of a permutation -/

section Perm
variable {Δ : Type} [Finite Δ] (σ : Equiv.Perm Δ)

lemma mper_pos (d : Δ) : 0 < minimalPeriod σ d :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)

lemma zpow_mper (d : Δ) (m : ℤ) : (σ ^ (m * minimalPeriod σ d)) d = d := by
  have h : (σ ^ (minimalPeriod σ d : ℤ)) d = d := by
    rw [zpow_nat_apply]; exact iterate_minimalPeriod
  rw [mul_comm, zpow_mul]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h m

lemma mper_dvd {d : Δ} {k l : ℤ} (h : (σ ^ k) d = (σ ^ l) d) :
    ∃ m : ℤ, (k : ℝ) = l + m * minimalPeriod σ d := by
  have h' : (σ ^ (k - l)) d = d := by
    rw [sub_eq_neg_add, zpow_add_apply, h, ← zpow_add_apply, neg_add_cancel]; rfl
  set N : ℤ := (minimalPeriod σ d : ℤ)
  have hp : 0 < N := Int.natCast_pos.2 (mper_pos σ d)
  have e := Int.emod_add_mul_ediv (k - l) N
  have h0 := Int.emod_nonneg (k - l) hp.ne'
  have h1 := Int.emod_lt_of_pos (k - l) hp
  rw [← e, zpow_add_apply, mul_comm, zpow_mper] at h'
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hr, zpow_nat_apply] at h'
  rw [hr] at h1 e
  have hr0 : r = 0 := by
    by_contra hr0
    exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := σ) (x := d) (n := r) hr0
      (Int.ofNat_lt.1 h1) h'
  refine ⟨(k - l) / N, ?_⟩
  have : k = l + (k - l) / N * minimalPeriod σ d := by
    rw [hr0] at e; simp only [N] at e ⊢; push_cast at e; linarith
  exact_mod_cast this

end Perm

lemma exists_int_add' (t : ℝ) : ∃ k : ℤ, ∃ u ∈ Ico (0 : ℝ) 1, t = k + u :=
  ⟨⌊t⌋, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, (Int.self_sub_floor t ▸ by ring)⟩

lemma zero_mem_Ico : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩

lemma half_mem_Ioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num

/-- A left flank along `γ` around `t` inducing the side filters `σ`. -/
def HasFlank {S : Surface} (K : Set S) (γ : ℝ → S) (σ : ℝ → Filter S) (t : ℝ) : Prop :=
  ∃ a b f, t ∈ Ioo a b ∧ b - a ≤ 1 ∧ LFlank K γ a b f ∧ ∀ s ∈ Ioo a b, σ s = map f (upAt s)

lemma HasFlank.hsc {S : Surface} {K : Set S} {γ γ' : ℝ → S} {σ σ' : ℝ → Filter S} {k c t : ℝ}
    (hk : 1 ≤ k) (hγ : ∀ s, γ (k * s + c) = γ' s) (hσ : ∀ s, σ (k * s + c) = σ' s)
    (h : HasFlank K γ σ (k * t + c)) : HasFlank K γ' σ' t := by
  obtain ⟨a, b, f, ht, hsh, F, e⟩ := h
  have hk0 : 0 < k := one_pos.trans_le hk
  have e1 : k * ((a - c) / k) + c = a := by field_simp; ring
  have e2 : k * ((b - c) / k) + c = b := by field_simp; ring
  have ht' : t ∈ Ioo ((a - c) / k) ((b - c) / k) :=
    ⟨(div_lt_iff₀ hk0).2 (by linarith [ht.1]), (lt_div_iff₀ hk0).2 (by linarith [ht.2])⟩
  have hlt := ht'.1.trans ht'.2
  refine ⟨_, _, _, ht', ?_, F.hsc hlt hk0 e1.ge e2.le fun s _ => hγ s, fun s hs => ?_⟩
  · rw [← sub_div, sub_sub_sub_cancel_right, div_le_one hk0]; linarith
  · rw [map_comp_hsc f hk0, ← hσ]
    have := (div_lt_iff₀ hk0).1 hs.1
    have := (lt_div_iff₀ hk0).1 hs.2
    exact e _ ⟨by linarith, by linarith⟩

lemma HasFlank.shift {S : Surface} {K : Set S} {γ γ' : ℝ → S} {σ' : ℝ → Filter S} {a b t : ℝ}
    {f : ℂ → S} (c : ℝ) (F : LFlank K γ a b f) (ht : t + c ∈ Ioo a b) (hsh : b - a ≤ 1)
    (hγ : ∀ s ∈ Icc a b, γ s = γ' (s - c)) (hσ : ∀ s ∈ Ioo a b, σ' (s - c) = map f (upAt s)) :
    HasFlank K γ' σ' t := by
  refine ⟨a - c, b - c, _, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith,
    F.hsc (k := 1) (c := c) (by linarith [ht.1, ht.2]) one_pos (by linarith) (by linarith)
      fun s hs => ?_, fun s hs => ?_⟩
  · rw [hγ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]; congr 1; ring
  · rw [map_comp_hsc f one_pos, ← hσ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]; congr 1; ring

namespace Web
variable {Δ : Type} {S : Surface} (W : Web Δ S)

/-! ### Properties of the sides -/

lemma side_facts (d : Δ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (W.sd d t).NeBot ∧ W.sd d t ≤ 𝓝[W.Kᶜ] (W.edge d t) ∧
      ∃ x ∉ W.K, connectedComponentIn W.Kᶜ x ∈ W.sd d t := by
  have key : ∀ {γ : ℝ → S} {L : Filter S}, IsLft W.K γ t L → γ t = W.edge d t →
      L.NeBot ∧ L ≤ 𝓝[W.Kᶜ] (W.edge d t) ∧ ∃ x ∉ W.K, connectedComponentIn W.Kᶜ x ∈ L :=
    fun h e => ⟨h.neBot, e ▸ h.le, h.exists_comp⟩
  rcases ht.1.eq_or_lt with rfl | h
  · let a : W.Out (W.vert d) := ⟨d, rfl⟩
    rw [show W.sd d 0 = _ from W.sd_fan (W.vert d) a]
    exact key ((W.vfan _).isLft a (W.vfan _).ε_mem) ((W.vfan _).cut_nonneg a le_rfl)
  · rw [W.sd_pos h]
    exact key (Classical.epsilon_spec (W.mid d ⟨h, ht.2⟩).ex) rfl

lemma disjoint_sd {d e : Δ} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hne : ¬ (d = e ∧ s = t)) : Disjoint (W.sd d s) (W.sd e t) := by
  by_cases hp : W.edge d s = W.edge e t
  · rcases W.inj d e s hs t ht hp with ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩
    · let a : W.Out (W.vert d) := ⟨d, rfl⟩
      let b : W.Out (W.vert d) := ⟨e, hp.symm⟩
      rw [show W.sd d 0 = _ from W.sd_fan (W.vert d) a, show W.sd e 0 = _ from W.sd_fan (W.vert d) b]
      exact disjoint_of_mem ((W.vfan _).side_mem a 0) ((W.vfan _).side_mem b 0)
        ((W.vfan _).disjoint_sec fun h => hne ⟨congrArg Subtype.val h, rfl⟩)
    · exact absurd h hne
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], hs.2⟩
      rw [W.sd_pos hs'.1, W.sd_pos (one_sub_mem' hs').1]
      exact (W.mid d hs').disj
  · exact (disjoint_nhds_nhds.2 hp).mono ((W.side_facts d hs).2.1.trans nhdsWithin_le_nhds)
      ((W.side_facts e ht).2.1.trans nhdsWithin_le_nhds)

lemma ε_lt (x : W.Vert) (a : W.Out x) : (W.vfan x).ε < 1 / 4 :=
  ((W.vfan x).εlt a).trans_le ((W.vfan x).le a)

/-- The side of the outgoing spoke of a corner. -/
lemma sd_out (x : W.Vert) (a : W.Out x) {t : ℝ} (ht : t ∈ Ioo 0 (W.vfan x).ε) :
    W.sd a t = (W.vfan x).side a t := by
  rw [W.sd_pos ht.1, ← (W.vfan x).lft_eq a ((W.vfan x).out_mem ht)]
  exact lft_congr fun L => isLft_congr (mem_of_superset (Ioi_mem_nhds ht.1) fun s hs =>
    ((W.vfan x).cut_nonneg a (le_of_lt hs)).symm)

/-- The side of the incoming spoke of a corner. -/
lemma sd_in (x : W.Vert) (a : W.Out x) {t : ℝ} (ht : t ∈ Ioo 0 (W.vfan x).ε) :
    W.sd (W.opp (W.nxt a)) (1 - t) = (W.vfan x).side a (-t) := by
  have hε := W.ε_lt x a
  rw [W.sd_pos (by linarith [ht.2]), ← (W.vfan x).lft_eq a ((W.vfan x).in_mem ht), W.cut_fan]
  refine (lft_congr fun L => ?_).symm
  have := isLft_hsc (K := W.K) (γ := W.edge (W.opp (W.nxt a))) (γ' := W.crn a) (c := 1)
    (t := -t) (L := L) one_pos (by
      filter_upwards [Ioo_mem_nhds (show -1 < -t by linarith [ht.2]) (neg_lt_zero.2 ht.1)]
        with s hs
      rw [W.crn_nonpos a hs.2.le, W.edge_opp _ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      congr 1; ring)
  rwa [show 1 * -t + 1 = 1 - t by ring] at this

/-- A left flank around the corner of `d`, indexed from `-ε` to `ε`. -/
lemma corner_flank (d : Δ) : ∃ ε > 0, ε < 1 / 4 ∧ ∃ f, LFlank W.K (W.crn d) (-ε) ε f ∧
    map f (upAt 0) = W.sd d 0 ∧ ∀ t ∈ Ioo 0 ε, map f (upAt t) = W.sd d t ∧
      map f (upAt (-t)) = W.sd (W.opp (W.nxt d)) (1 - t) := by
  let a : W.Out (W.vert d) := ⟨d, rfl⟩
  obtain ⟨f, F, -, e⟩ := (W.vfan (W.vert d)).exists_flank a
  rw [W.cut_fan] at F
  refine ⟨_, (W.vfan (W.vert d)).εpos, W.ε_lt _ a, f, F,
    (e 0 (W.vfan _).ε_mem).trans (W.sd_fan _ a).symm, fun t ht => ⟨?_, ?_⟩⟩
  · rw [e t ((W.vfan _).out_mem ht)]; exact (W.sd_out _ a ht).symm
  · rw [e _ ((W.vfan _).in_mem ht)]; exact (W.sd_in _ a ht).symm

/-- A left flank around an interior point of an edge. -/
lemma mid_flank (d : Δ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ a b f, t ∈ Ioo a b ∧ 0 < a ∧ b < 1 ∧
    LFlank W.K (W.edge d) a b f ∧ ∀ s ∈ Ioo a b, map f (upAt s) = W.sd d s := by
  obtain ⟨_, a, b, f, F, htf, -⟩ := (W.mid d ht).ex
  obtain ⟨a', b', h1, ht', h2, h3⟩ := exists_sub htf (Ioo_mem_nhds ht.1 ht.2)
  have G := F.restrict h1 (ht'.1.trans ht'.2) h2
  have ha := (h3 a' (left_mem_Icc.2 G.lt.le)).1
  have hb := (h3 b' (right_mem_Icc.2 G.lt.le)).2
  refine ⟨a', b', f, ht', ha, hb, G, fun s hs => ?_⟩
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hs.1, hs.2.trans hb⟩
  rw [W.sd_pos hs'.1, G.lft_eq hs (W.mid d hs').uniq]

/-! ### Components -/

/-- The component on the left of `d`. -/
def face (d : Δ) : Set S := compOf W.K (W.sd d 0)

lemma compOf_sd (d : Δ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : compOf W.K (W.sd d t) = W.face d := by
  refine const_of_loc (φ := fun t => compOf W.K (W.sd d t)) isPreconnected_Ico
    (fun t ht => ?_) ht zero_mem_Ico
  rcases ht.1.eq_or_lt with rfl | h
  · obtain ⟨ε, hε, -, f, F, e0, e⟩ := W.corner_flank d
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hε)] with s hs hsε
    rcases hs.1.eq_or_lt with rfl | h
    · rfl
    · rw [← (e s ⟨h, hsε⟩).1, ← e0]
      exact F.compOf_eq ⟨by linarith, hsε⟩ ⟨by linarith, hε⟩
  · obtain ⟨a, b, f, htf, -, -, F, e⟩ := W.mid_flank d ⟨h, ht.2⟩
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds htf.1 htf.2)] with s hs
    rw [← e s hs, ← e t htf]; exact F.compOf_eq hs htf

lemma face_step (d : Δ) : W.face (W.step d) = W.face d := by
  obtain ⟨ε, hε, hε4, f, F, e0, e⟩ := W.corner_flank (W.step d)
  have ht : ε / 2 ∈ Ioo 0 ε := ⟨by linarith, by linarith⟩
  have ht' : 1 - ε / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have := (e _ ht).2
  rw [W.nxt_step, W.opp_opp] at this
  rw [← W.compOf_sd d ht', ← this, face, ← e0]
  exact F.compOf_eq ⟨by linarith, hε⟩ ⟨by linarith, by linarith⟩

lemma face_zpow (d : Δ) (k : ℤ) : W.face ((W.step ^ k) d) = W.face d := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [zpow_succ_apply, face_step, ih]
  | pred n ih => rw [← face_step W, ← zpow_succ_apply, sub_add_cancel, ih]

lemma face_eq (d : Δ) : ∃ x ∉ W.K, W.face d = connectedComponentIn W.Kᶜ x :=
  ⟨_, (compPt_spec (W.side_facts d zero_mem_Ico).2.2).1, rfl⟩

lemma face_off (d : Δ) : Disjoint (W.face d) W.K :=
  disjoint_left.2 fun _ h => connectedComponentIn_subset _ _ h

lemma face_mem (d : Δ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : W.face d ∈ W.sd d t := by
  rw [← W.compOf_sd d ht]; exact (compPt_spec (W.side_facts d ht).2.2).2

lemma face_nonempty (d : Δ) : (W.face d).Nonempty :=
  let ⟨x, hx, e⟩ := W.face_eq d; ⟨x, e ▸ mem_connectedComponentIn hx⟩

lemma isOpen_face (d : Δ) : IsOpen (W.face d) := isOpen_comp W.isClosed_K _

/-- `M` contains the graph and every face. -/
def Covers (M : Set S) : Prop := W.K ⊆ M ∧ ∀ d, W.face d ⊆ M

/-- Near a point of the graph every point off the graph lies in a face. -/
lemma Covers.mem_nhds {M : Set S} (hM : W.Covers M) {x : S} (hx : x ∈ W.K) : M ∈ 𝓝 x := by
  obtain ⟨d, t, ht, rfl⟩ := W.exists_Ico hx
  rcases ht.1.eq_or_lt with rfl | h
  · let v := W.vert d
    have : ∀ᶠ y in 𝓝 (W.edge d 0), ∀ a : W.Out v, y ∈ (W.vfan v).sec a → y ∈ M :=
      eventually_all.2 fun a => by
        have h := W.face_mem a zero_mem_Ico
        rw [W.sd_fan v a, Fan.side, (W.vfan v).cut_nonneg a le_rfl] at h
        have h' : ∀ᶠ y in 𝓝[ (W.vfan v).sec a] (W.edge a 0), y ∈ M :=
          mem_of_superset h (hM.2 a)
        rw [a.2] at h'
        exact eventually_nhdsWithin_iff.1 h'
    filter_upwards [this, (W.vfan v).isOpen_nb.mem_nhds (W.vfan v).center_mem] with y hy hn
    by_cases hK : y ∈ W.K
    · exact hM.1 hK
    · obtain ⟨a, ha⟩ := (W.vfan v).exists_sec hn hK
      exact hy a ha
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨h, ht.2⟩
    have h1 := W.face_mem d ht
    have h2 := W.face_mem (W.opp d) (Ioo_subset_Ico_self (one_sub_mem' ht'))
    rw [W.sd_pos h] at h1
    rw [W.sd_pos (one_sub_mem' ht').1] at h2
    exact (W.mid d ht').nbhd M (mem_of_superset h1 (hM.2 _)) (mem_of_superset h2 (hM.2 _))
      (mem_of_superset (Icc_mem_nhds ht'.1 ht'.2) fun s hs => hM.1 (W.mem_K d hs))

/-- Every component off a nonempty graph is a face. -/
lemma exists_face [Nonempty Δ] {x : S} (hx : x ∉ W.K) : ∃ d, x ∈ W.face d := by
  let M := W.K ∪ ⋃ d, W.face d
  have hM : W.Covers M := ⟨subset_union_left, fun d => (subset_iUnion _ d).trans subset_union_right⟩
  have ho : IsOpen M := isOpen_iff_mem_nhds.2 fun y hy => by
    rcases hy with hy | hy
    · exact Covers.mem_nhds W hM hy
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hy
      exact mem_of_superset ((W.isOpen_face d).mem_nhds hd) (hM.2 d)
  have hc : IsClosed M := isClosed_of_closure_subset fun y hy => by
    by_cases hK : y ∈ W.K
    · exact .inl hK
    obtain ⟨z, hz, hzM⟩ := mem_closure_iff.1 hy _ (isOpen_comp W.isClosed_K y)
      (mem_connectedComponentIn hK)
    rcases hzM with hzM | hzM
    · exact absurd hzM (connectedComponentIn_subset _ _ hz)
    obtain ⟨d, hd⟩ := mem_iUnion.1 hzM
    obtain ⟨w, -, e⟩ := W.face_eq d
    rw [e] at hd
    refine .inr (mem_iUnion.2 ⟨d, ?_⟩)
    rw [e, connectedComponentIn_eq hd, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hK
  obtain ⟨d⟩ := ‹Nonempty Δ›
  have := IsClopen.eq_univ ⟨hc, ho⟩ ⟨_, hM.1 (W.mem_K d mem01)⟩
  rcases (this ▸ mem_univ x : x ∈ M) with h | h
  · exact absurd h hx
  · exact mem_iUnion.1 h

/-! ### Boundary loops -/

/-- The number of darts around the face of `d`. -/
def len (d : Δ) : ℕ := minimalPeriod W.step d

lemma one_le_len (d : Δ) : (1 : ℝ) ≤ W.len d :=
  have := W.finite; Nat.one_le_cast.2 (mper_pos W.step d)

/-- The dart `k` steps after `d`. -/
def nth (d : Δ) (k : ℤ) : Δ := (W.step ^ k) d

lemma nth_succ (d : Δ) (k : ℤ) : W.nth d (k + 1) = W.step (W.nth d k) := zpow_succ_apply _ _ _

lemma nth_pred (d : Δ) (k : ℤ) : W.opp (W.nxt (W.nth d k)) = W.nth d (k - 1) := by
  conv_lhs => rw [show k = k - 1 + 1 by ring]
  rw [nth_succ, nxt_step, opp_opp]

/-- The boundary of the face of `d`, in edge units. -/
def loop (d : Δ) : ℝ → S := cat fun k => W.edge (W.nth d k)

lemma loop_join (d : Δ) (k : ℤ) : W.edge (W.nth d k) 1 = W.edge (W.nth d (k + 1)) 0 := by
  rw [nth_succ, step_vert]

lemma loop_apply (d : Δ) (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    W.loop d (k + u) = W.edge (W.nth d k) u := cat_apply (W.loop_join d) k hu

lemma continuous_loop (d : Δ) : Continuous (W.loop d) :=
  continuous_cat' (fun k => (W.cont _).comp Growth.continuous_cl) (W.loop_join d)

lemma nth_per (d : Δ) (k : ℤ) : W.nth d (k + 1 * W.len d) = W.nth d k := by
  have := W.finite
  rw [nth, zpow_add_apply, len, zpow_mper]; rfl

/-- The side filter along `loop`. -/
def lsd (d : Δ) : ℝ → Filter S := cat fun k => W.sd (W.nth d k)

lemma lsd_apply (d : Δ) (k : ℤ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    W.lsd d (k + u) = W.sd (W.nth d k) u := by
  have : ⌊(k : ℝ) + u⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [lsd, cat, this, add_sub_cancel_left]

lemma cat_per {X : Type} (d : Δ) (φ : Δ → ℝ → X) :
    Periodic (cat fun k => φ (W.nth d k)) (W.len d) := fun t => by
  obtain ⟨k, u, hu, rfl⟩ := exists_int_add' t
  have fl : ∀ k : ℤ, ⌊(k : ℝ) + u⌋ = k := fun k =>
    Int.floor_eq_iff.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [show (k : ℝ) + u + W.len d = ((k + 1 * W.len d : ℤ) : ℝ) + u by push_cast; ring]
  simp only [cat, fl, add_sub_cancel_left, nth_per]

lemma loop_mem (d : Δ) (t : ℝ) : W.loop d t ∈ W.K := by
  obtain ⟨k, u, hu, rfl⟩ := exists_int_add t
  rw [W.loop_apply d k hu]; exact W.mem_K _ hu

lemma face_mem_lsd (d : Δ) (t : ℝ) : W.face d ∈ W.lsd d t := by
  obtain ⟨k, u, hu, rfl⟩ := exists_int_add' t
  rw [W.lsd_apply d k hu, ← W.face_zpow d k]; exact W.face_mem _ hu

/-- A left flank along the boundary loop around any point. -/
lemma loop_flank (d : Δ) (t : ℝ) : HasFlank W.K (W.loop d) (W.lsd d) t := by
  obtain ⟨k, u, hu, rfl⟩ := exists_int_add' t
  rcases hu.1.eq_or_lt with rfl | h
  · obtain ⟨ε, hε, hε4, f, F, e0, e⟩ := W.corner_flank (W.nth d k)
    have hlo : ∀ s, s - -(k : ℝ) = ((k - 1 : ℤ) : ℝ) + (1 - -s) := fun s => by push_cast; ring
    have hhi : ∀ s, s - -(k : ℝ) = k + s := fun s => by ring
    refine HasFlank.shift (-k) F ⟨by linarith, by linarith⟩ (by linarith) (fun s hs => ?_)
      fun s hs => ?_
    · rcases le_or_gt s 0 with h | h
      · rw [hlo, W.loop_apply d _ ⟨by linarith [hs.1], by linarith⟩, ← nth_pred,
          W.edge_opp _ _ ⟨by linarith [hs.1], by linarith⟩, sub_sub_cancel,
          W.crn_nonpos _ h]
      · rw [hhi, W.loop_apply d _ ⟨h.le, by linarith [hs.2]⟩, W.crn_nonneg _ h.le]
    · rcases lt_trichotomy s 0 with h | rfl | h
      · rw [hlo, W.lsd_apply d _ ⟨by linarith [hs.1], by linarith⟩, ← nth_pred,
          ← (e (-s) ⟨by linarith, by linarith [hs.1]⟩).2, neg_neg]
      · rw [hhi, W.lsd_apply d _ zero_mem_Ico, e0]
      · rw [hhi, W.lsd_apply d _ ⟨h.le, by linarith [hs.2]⟩, (e s ⟨h, hs.2⟩).1]
  · obtain ⟨a, b, f, htf, ha, hb, F, e⟩ := W.mid_flank (W.nth d k) ⟨h, hu.2⟩
    refine HasFlank.shift (-k) F (by rwa [show (k : ℝ) + u + -k = u by ring]) (by linarith) (fun s hs => ?_)
      fun s hs => ?_
    · rw [sub_neg_eq_add, add_comm, W.loop_apply d _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    · rw [sub_neg_eq_add, add_comm, W.lsd_apply d _ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        e s hs]

/-! ### Cells -/

/-- The boundary of the face of `d` with period one, starting at `c`. -/
def rim (d : Δ) (c t : ℝ) : S := W.loop d (W.len d * t + c)

/-- The side filters along `rim`. -/
def rsd (d : Δ) (c t : ℝ) : Filter S := W.lsd d (W.len d * t + c)

lemma border (d : Δ) (c : ℝ) : Border W.K (W.face d) (W.rim d c) (W.rsd d c) := by
  have := W.finite
  have hN : (0 : ℝ) < W.len d := one_pos.trans_le (W.one_le_len d)
  have per : ∀ {X : Type} (φ : Δ → ℝ → X),
      Periodic (fun t => cat (fun k => φ (W.nth d k)) (W.len d * t + c)) 1 := fun φ t => by
    simp only
    rw [show (W.len d : ℝ) * (t + 1) + c = W.len d * t + c + W.len d by ring]
    exact W.cat_per d φ _
  refine ⟨(W.continuous_loop d).comp (by fun_prop), per W.edge, per W.sd,
    fun t => W.loop_mem d _, W.face_off d, fun t => ?_, fun s t hne => ?_⟩
  · obtain ⟨a, b, f, ht, hsh, F, e⟩ := HasFlank.hsc (γ' := W.rim d c) (σ' := W.rsd d c)
      (W.one_le_len d) (fun _ => rfl) (fun _ => rfl) (W.loop_flank d _)
    refine ⟨a, b, f, ht, hsh, F, ?_, e⟩
    have := neBot_upAt t
    have hm : W.face d ∈ map f (upAt t) := e t ht ▸ W.face_mem_lsd d _
    obtain ⟨x, hx, ex⟩ := W.face_eq d
    rw [ex] at hm ⊢
    rw [← compOf_eq hx hm]; exact F.mapsTo_compOf ht
  · change Disjoint (W.lsd d _) (W.lsd d _)
    obtain ⟨k, u, hu, ek⟩ := exists_int_add' (W.len d * s + c)
    obtain ⟨l, v, hv, el⟩ := exists_int_add' (W.len d * t + c)
    rw [ek, el, W.lsd_apply d _ hu, W.lsd_apply d _ hv]
    refine W.disjoint_sd hu hv ?_
    rintro ⟨h, rfl⟩
    obtain ⟨m, hm⟩ := mper_dvd W.step h
    refine hne (circ_eq_iff.2 ⟨m, mul_left_cancel₀ hN.ne' ?_⟩)
    rw [len] at ek el ⊢
    linarith

lemma exists_cell (hF : Fills W.K) (d : Δ) (c : ℝ) :
    ∃ g, Cell (W.face d) (W.rim d c) (W.rsd d c) g :=
  let ⟨x, hx, e⟩ := W.face_eq d
  (W.border d c).exists_cell (e ▸ hF x hx)

/-- The disc filling the face of `d`. -/
def cell (hF : Fills W.K) (d : Δ) (c : ℝ) : ℂ → S := (W.exists_cell hF d c).choose

lemma isCell (hF : Fills W.K) (d : Δ) (c : ℝ) :
    Cell (W.face d) (W.rim d c) (W.rsd d c) (W.cell hF d c) := (W.exists_cell hF d c).choose_spec

/-- Each component is bounded by a single cycle. -/
lemma sameCycle_of_face (hF : Fills W.K) {d e : Δ} (h : W.face d = W.face e) :
    W.step.SameCycle d e := by
  have ht := Ioo_subset_Ico_self half_mem_Ioo
  obtain ⟨_, hle, -⟩ := W.side_facts e ht
  obtain ⟨t, hne⟩ := (W.isCell hF d 0).meets (L := W.sd e (1 / 2)) (h ▸ W.face_mem e ht)
    fun M hM hs => hle (nhdsWithin_le_nhds (hM.isClosed.isOpen_compl.mem_nhds fun hm =>
      disjoint_left.1 (W.face_off d) (hs hm) (W.mem_K e (Ico_subset_Icc_self ht))))
  obtain ⟨k, u, hu, ek⟩ := exists_int_add' (W.len d * t + 0)
  rw [rsd, ek, W.lsd_apply d _ hu] at hne
  by_contra hn
  exact hne.ne (W.disjoint_sd ht hu fun h => hn ⟨k, h.1.symm⟩).eq_bot

end Web

end
end Fried.Invariance
