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

public import Fried.Final.LiftedTiles
public import Fried.Stretch.Horiz

/-! Following a horizontal segment through the lifted tiles: the lower bound for horizontal
segments from the seams of a tiling. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Final

open Set Filter Topology Fried.Growth Fried.Invariance
open Fried.Stretch (HSeg HSegLower)

noncomputable section

open Classical

/-- `1`, or `-1` if `o`. -/
def sg (o : Bool) : ℝ := if o then -1 else 1

/-- Move `p` horizontally by `r` in direction `o`. -/
def mvh (p : Plane) (o : Bool) (r : ℝ) : Plane := (p.1, p.2 + sg o * r)

@[simp] lemma mvh_zero (p : Plane) (o : Bool) : mvh p o 0 = p := by simp [mvh]

lemma mvh_mvh (p : Plane) (o : Bool) (r r' : ℝ) : mvh (mvh p o r) o r' = mvh p o (r + r') := by
  simp only [mvh, Prod.mk.injEq, true_and]; ring

lemma mvh_inj {p : Plane} {o o' : Bool} {r : ℝ} (hr : r ≠ 0) (h : mvh p o r = mvh p o' r) :
    o = o' := by
  simp only [mvh, Prod.mk.injEq, add_right_inj] at h
  have := mul_right_cancel₀ hr h.2
  cases o <;> cases o' <;> simp [sg] at this ⊢ <;> norm_num at this

lemma continuous_mvh (p : Plane) (o : Bool) : Continuous (mvh p o) := by unfold mvh; fun_prop

/-- Distance from `x` to the end of `[0, l]` in direction `o`. -/
def rem (l : ℝ) (o : Bool) (x : ℝ) : ℝ := if o then x else l - x

lemma rem_nonneg {l x : ℝ} (o : Bool) (h : x ∈ Icc 0 l) : 0 ≤ rem l o x := by
  cases o <;> simp [rem] <;> linarith [h.1, h.2]

lemma rem_le {l x : ℝ} (o : Bool) (h : x ∈ Icc 0 l) : rem l o x ≤ l := by
  cases o <;> simp [rem] <;> linarith [h.1, h.2]

lemma mem_of_rem {l x r : ℝ} {o : Bool} (h : x ∈ Icc 0 l) (h0 : 0 ≤ r) (h1 : r ≤ rem l o x) :
    x + sg o * r ∈ Icc 0 l := by
  obtain ⟨a, b⟩ := h
  cases o <;> simp [rem, sg] at h1 ⊢ <;> constructor <;> linarith

lemma rem_of_mem {l x r : ℝ} {o : Bool} (h : x + sg o * r ∈ Icc 0 l) : r ≤ rem l o x := by
  obtain ⟨a, b⟩ := h
  cases o <;> simp [rem, sg] at a b ⊢ <;> linarith

lemma rem_exit (l x : ℝ) (o : Bool) : x + sg o * rem l o x = sc l (!o) := by
  cases o <;> simp [rem, sg, sc]

lemma rem_entry (l : ℝ) (o : Bool) : rem l o (sc l o) = l := by cases o <;> simp [rem, sc]

lemma rem_add (l x r : ℝ) (o : Bool) : rem l o (x + sg o * r) = rem l o x - r := by
  cases o <;> simp [rem, sg] <;> ring

variable {S : Surface} {F : FlatStructure S} {ι E : Type} [Fintype E]

namespace Tiling
variable (T : Tiling F ι)

/-- Remaining distance in tile `i`. -/
def room (i : ι) (o : Bool) (p : Plane) : ℝ := rem (T.len i true) o p.2

lemma mvh_mem {i : ι} {o : Bool} {p : Plane} {r : ℝ} (hp : p ∈ T.box i) (h0 : 0 ≤ r)
    (h1 : r ≤ T.room i o p) : mvh p o r ∈ T.box i := ⟨hp.1, mem_of_rem hp.2 h0 h1⟩

lemma room_of_mem {i : ι} {o : Bool} {p : Plane} {r : ℝ} (h : mvh p o r ∈ T.box i) :
    r ≤ T.room i o p := rem_of_mem h.2

variable {L : ℝ} {γ : ℝ → Cov S}

/-- Near `t`, `γ` runs through the lifted tile `a` in direction `o`. -/
def Loc (L : ℝ) (γ : ℝ → Cov S) (a : LT S ι) (o : Bool) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[Icc 0 L] t,
    (mvh (T.lc a (γ t)) o (s - t) ∈ T.box a.1 → γ s = T.lf a (mvh (T.lc a (γ t)) o (s - t))) ∧
    (γ s ∈ T.K a → T.lc a (γ s) = mvh (T.lc a (γ t)) o (s - t))

lemma exists_loc (hγ : HSeg F L γ) {a : LT S ι} {t : ℝ} (ht : t ∈ Icc 0 L)
    (ha : γ t ∈ T.K a) : ∃ o, T.Loc L γ a o t := by
  obtain ⟨hp, hpt⟩ := T.lc_spec ha
  set p := T.lc a (γ t) with hpdef
  have hgp : T.gp a.1 p = pr (γ t) := by rw [← T.pr_lf a hp, hpt]
  obtain ⟨c, hc, hcs, ε, τ, hε, hfl⟩ := T.flat a.1 p.swap hp.symm (by
    change T.gp a.1 p ∉ _; rw [hgp]; exact hγ.reg ht)
  change T.gp a.1 p ∈ _ at hcs
  obtain ⟨-, ε', w, hε', hhor⟩ := hγ.horizIn ht hc (hgp ▸ hcs)
  obtain ⟨o, ho⟩ : ∃ o, ε * sg o = ε' := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
    exacts [⟨false, by simp [sg]⟩, ⟨true, by simp [sg]⟩, ⟨true, by simp [sg]⟩,
      ⟨false, by simp [sg]⟩]
  refine ⟨o, ?_⟩
  -- the tile read in the chart
  have hsw : Tendsto Prod.swap (𝓝[T.box a.1] p) (𝓝[rect (T.sz a.1)] p.swap) :=
    continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun q hq => hq.symm
  have hch : ∀ᶠ q in 𝓝[T.box a.1] p, T.gp a.1 q ∈ c.source ∧ c (T.gp a.1 q) = ε • q.swap + τ :=
    ((T.cont_gp a.1 p hp).eventually (c.open_source.mem_nhds hcs)).and (hsw.eventually hfl)
  have hc0 : c (pr (γ t)) = ε • p.swap + τ := by
    rw [← hgp]; exact (hch.self_of_nhdsWithin hp).2
  have hw0 : c (pr (γ t)) = w + (ε' * t, 0) := (hhor.self_of_nhdsWithin ht).2
  have hkey : ∀ s, ε • (mvh p o (s - t)).swap + τ = w + (ε' * s, 0) := fun s => by
    have e1 := congrArg Prod.fst (hc0.symm.trans hw0)
    have e2 := congrArg Prod.snd (hc0.symm.trans hw0)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_swap, Prod.snd_swap, mvh] at e1 e2
    refine Prod.ext ?_ e2
    change ε * (p.2 + sg o * (s - t)) + τ.1 = w.1 + ε' * s
    rw [← ho] at e1 ⊢
    linear_combination e1
  -- a sheet of the cover
  obtain ⟨sh, hsh, hshe⟩ := exists_sheet (γ t)
  have hlf : ∀ᶠ q in 𝓝 p, T.lf a q ∈ sh.source :=
    (T.cont_lf a).continuousAt.eventually (sh.open_source.mem_nhds (by rwa [hpt]))
  have hmv : Tendsto (fun s => mvh p o (s - t)) (𝓝[Icc 0 L] t) (𝓝 p) := by
    have : Continuous fun s => mvh p o (s - t) := (continuous_mvh p o).comp (by fun_prop)
    simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
  have hgs : ∀ᶠ s in 𝓝[Icc 0 L] t, γ s ∈ sh.source :=
    (hγ.cont t ht).eventually (sh.open_source.mem_nhds hsh)
  -- nearby points of the tile have nearby coordinates
  have hback : ∀ᶠ s in 𝓝[Icc 0 L] t, γ s ∈ T.K a →
      T.gp a.1 (T.lc a (γ s)) ∈ c.source ∧ c (T.gp a.1 (T.lc a (γ s))) =
        ε • (T.lc a (γ s)).swap + τ := by
    obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hch
    obtain ⟨N', hN'N, hN'o, hpN'⟩ := mem_nhds_iff.1 hN
    have hcl : IsClosed (T.lf a '' (T.box a.1 \ N')) :=
      (((T.isCompact_box _).diff hN'o).image (T.cont_lf a)).isClosed
    have hn : γ t ∉ T.lf a '' (T.box a.1 \ N') := by
      rintro ⟨q, hq, e⟩
      exact hq.2 (by rw [← T.lc_lf hq.1, e]; exact hpN')
    filter_upwards [(hγ.cont t ht).eventually (hcl.isOpen_compl.mem_nhds hn)] with s hs hsK
    obtain ⟨h1, h2⟩ := T.lc_spec hsK
    refine hNs ⟨hN'N ?_, h1⟩
    by_contra hc'
    exact hs ⟨_, ⟨h1, hc'⟩, h2⟩
  rw [eventually_nhdsWithin_iff] at hch
  filter_upwards [hhor, hgs, hback, hmv.eventually hch, hmv.eventually hlf]
    with s ⟨hs1, hs2⟩ hs3 hs4 hs5 hs6
  refine ⟨fun hm => ?_, fun hK => ?_⟩
  · obtain ⟨b1, b2⟩ := hs5 hm
    refine sh.injOn hs3 hs6 ?_
    rw [← hshe, T.pr_lf a hm]
    exact c.injOn hs1 b1 (by rw [hs2, b2, hkey])
  · obtain ⟨b1, b2⟩ := hs4 hK
    obtain ⟨h1, h2⟩ := T.lc_spec hK
    have : pr (γ s) = T.gp a.1 (T.lc a (γ s)) := by rw [← T.pr_lf a h1, h2]
    rw [this, b2, ← hkey] at hs2
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    exact Prod.swap_injective (smul_right_injective Plane hε0 (add_right_cancel hs2))

/-- The direction is determined by one other point. -/
lemma loc_unique {a : LT S ι} {o o' : Bool} {s : ℝ} {J : Set ℝ} (hJ : J ⊆ Icc 0 L)
    [(𝓝[J] s).NeBot] (h : T.Loc L γ a o' s)
    (hJ' : ∀ s' ∈ J, s' ≠ s ∧ mvh (T.lc a (γ s)) o (s' - s) ∈ T.box a.1 ∧
      γ s' = T.lf a (mvh (T.lc a (γ s)) o (s' - s))) : o' = o := by
  obtain ⟨s', hs', h'⟩ := ((h.filter_mono (nhdsWithin_mono s hJ)).and
    self_mem_nhdsWithin).exists
  obtain ⟨hne, hm, e⟩ := hJ' s' h'
  have := hs'.2 ⟨_, hm, e.symm⟩
  rw [e, T.lc_lf hm] at this
  exact (mvh_inj (sub_ne_zero.2 hne) this).symm

/-- `γ` follows the straight line through tile `a` as far as it goes. -/
lemma follow (hγ : HSeg F L γ) {a : LT S ι} {o : Bool} {t r : ℝ} (ht : 0 ≤ t)
    (hr : t + r ≤ L) (hloc : T.Loc L γ a o t) (ha : γ t ∈ T.K a)
    (hroom : r ≤ T.room a.1 o (T.lc a (γ t))) :
    ∀ s ∈ Icc t (t + r), γ s = T.lf a (mvh (T.lc a (γ t)) o (s - t)) := by
  obtain ⟨hp, hpt⟩ := T.lc_spec ha
  set p := T.lc a (γ t) with hpdef
  have hsub : Icc t (t + r) ⊆ Icc 0 L := Icc_subset_Icc ht hr
  have hmem : ∀ s ∈ Icc t (t + r), mvh p o (s - t) ∈ T.box a.1 := fun s hs =>
    T.mvh_mem hp (by linarith [hs.1]) (by linarith [hs.2])
  have hcont : Continuous fun s => T.lf a (mvh p o (s - t)) :=
    (T.cont_lf a).comp ((continuous_mvh p o).comp (by fun_prop))
  have hcl : IsClosed ({s | γ s = T.lf a (mvh p o (s - t))} ∩ Icc t (t + r)) := by
    rw [inter_comm]
    exact ((hγ.cont.mono hsub).prodMk hcont.continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_diagonal
  refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (s := {s | γ s = T.lf a (mvh p o (s - t))}) hcl (by simpa using hpt.symm) ?_
  rintro s ⟨hs1, hs2⟩ hprev
  have hs : γ s = T.lf a (mvh p o (s - t)) := hprev ⟨hs1, le_rfl⟩
  have hsI : s ∈ Icc t (t + r) := ⟨hs1, hs2.le⟩
  have hloc' : T.Loc L γ a o s := by
    rcases hs1.eq_or_lt with rfl | hlt
    · exact hloc
    have hlc : T.lc a (γ s) = mvh p o (s - t) := by rw [hs, T.lc_lf (hmem s hsI)]
    obtain ⟨o', ho'⟩ := T.exists_loc hγ (hsub hsI) ⟨_, hmem s hsI, hs.symm⟩
    have : (𝓝[Ico t s] s).NeBot := right_nhdsWithin_Ico_neBot hlt
    rwa [T.loc_unique (o := o) (J := Ico t s)
      (Ico_subset_Icc_self.trans ((Icc_subset_Icc_right hs2.le).trans hsub)) ho'
      fun s' hs' => by
        have e : mvh (T.lc a (γ s)) o (s' - s) = mvh p o (s' - t) := by
          rw [hlc, mvh_mvh]; congr 1; ring
        rw [e]
        exact ⟨hs'.2.ne, hmem s' ⟨hs'.1, hs'.2.le.trans hs2.le⟩, hprev ⟨hs'.1, hs'.2.le⟩⟩] at ho'
  have hlc : T.lc a (γ s) = mvh p o (s - t) := by rw [hs, T.lc_lf (hmem s hsI)]
  have hle : 𝓝[>] s ≤ 𝓝[Icc 0 L] s :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT (hs2.trans_le hr)) fun x hx =>
      ⟨by linarith [hx.1], hx.2.le⟩)
  filter_upwards [hloc'.filter_mono hle, Ioo_mem_nhdsGT hs2] with s' h1 h2
  have e : mvh (T.lc a (γ s)) o (s' - s) = mvh p o (s' - t) := by
    rw [hlc, mvh_mvh]; congr 1; ring
  rw [e] at h1
  exact h1.1 (hmem s' ⟨hs1.trans h2.1.le, h2.2.le⟩)

/-- A tile in which `γ` continues after `t`. -/
lemma exists_ahead (hγ : HSeg F L γ) {t : ℝ} (ht : t ∈ Ico 0 L) :
    ∃ a o, γ t ∈ T.K a ∧ T.Loc L γ a o t ∧ 0 < T.room a.1 o (T.lc a (γ t)) := by
  have ht' := Ico_subset_Icc_self ht
  have hle : 𝓝[Ioc t L] t ≤ 𝓝[Icc 0 L] t :=
    nhdsWithin_mono _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1))
  have : (𝓝[Ioc t L] t).NeBot := left_nhdsWithin_Ioc_neBot ht.2
  have hF : {a | γ t ∈ T.K a}.Finite := T.locallyFinite_K.point_finite _
  have hfr : ∃ a ∈ {a | γ t ∈ T.K a}, ∃ᶠ s in 𝓝[Ioc t L] t, γ s ∈ T.K a := by
    by_contra hc
    push Not at hc
    have h1 := (eventually_all_finite hF).2 hc
    have h2 := ((hγ.cont t ht').eventually (eventually_mem_of_mem T.locallyFinite_K
      (fun a => (T.isCompact_K a).isClosed) (γ t))).filter_mono hle
    obtain ⟨s, a1, a2⟩ := (h1.and h2).exists
    exact a1 _ (a2 _ (T.mem_tileOf _)) (T.mem_tileOf _)
  obtain ⟨a, ha, hfr⟩ := hfr
  obtain ⟨o, ho⟩ := T.exists_loc hγ ht' ha
  obtain ⟨s, hsK, hs, hsI⟩ := (hfr.and_eventually ((ho.filter_mono hle).and
    self_mem_nhdsWithin)).exists
  have hm := (T.lc_spec hsK).1
  rw [hs.2 hsK] at hm
  exact ⟨a, o, ha, ho, (sub_pos.2 hsI.1).trans_le (T.room_of_mem hm)⟩

lemma eq_of_fst {a b : LT S ι} {x : Cov S} (ha : x ∈ T.K a) (hb : x ∈ T.K b) (h : a.1 = b.1) :
    a = b := by
  obtain ⟨i, δ⟩ := a; obtain ⟨j, δ'⟩ := b
  simp only at h; subst h
  have h1 : δ • (T.exists_base i).choose (T.lc (i, δ) x) =
      δ' • (T.exists_base i).choose (T.lc (i, δ) x) := (T.lc_spec ha).2.trans (T.lc_spec hb).2.symm
  rw [smul_inj h1]

/-- After following `γ` through tile `a`, the direction is still `o`. -/
lemma loc_after (hγ : HSeg F L γ) {a : LT S ι} {o : Bool} {t r : ℝ} (ht : 0 ≤ t) (hr0 : 0 < r)
    (hr : t + r ≤ L) (ha : γ t ∈ T.K a) (hroom : r ≤ T.room a.1 o (T.lc a (γ t)))
    (hf : ∀ s ∈ Icc t (t + r), γ s = T.lf a (mvh (T.lc a (γ t)) o (s - t))) :
    γ (t + r) ∈ T.K a ∧ T.lc a (γ (t + r)) = mvh (T.lc a (γ t)) o r ∧
      T.Loc L γ a o (t + r) := by
  have hp := (T.lc_spec ha).1
  set p := T.lc a (γ t)
  have hm := T.mvh_mem hp hr0.le hroom
  have e : γ (t + r) = T.lf a (mvh p o r) := by
    rw [hf _ ⟨by linarith, le_rfl⟩, add_sub_cancel_left]
  have hK : γ (t + r) ∈ T.K a := ⟨_, hm, e.symm⟩
  have hlc : T.lc a (γ (t + r)) = mvh p o r := by rw [e, T.lc_lf hm]
  obtain ⟨o', ho'⟩ := T.exists_loc hγ ⟨by linarith, hr⟩ hK
  have : (𝓝[Ico t (t + r)] (t + r)).NeBot := right_nhdsWithin_Ico_neBot (by linarith)
  rw [T.loc_unique (o := o) (J := Ico t (t + r))
    (Ico_subset_Icc_self.trans (Icc_subset_Icc ht hr)) ho' fun s' hs' => by
      rw [hlc, mvh_mvh, show r + (s' - (t + r)) = s' - t by ring]
      exact ⟨hs'.2.ne, T.mvh_mem hp (by linarith [hs'.1]) (by linarith [hs'.2]),
        hf s' ⟨hs'.1, hs'.2.le⟩⟩] at ho'
  exact ⟨hK, hlc, ho'⟩

end Tiling

lemma o_eq_of_room {l : ℝ} {s o : Bool} (h : 0 < rem l o (sc l s)) : o = s := by
  cases s <;> cases o <;> simp [rem, sc] at h ⊢

namespace GeoSeams
variable {T : Tiling F ι} (H : GeoSeams T E) [Finite ι] (W : Wt H.Z)
  {L : ℝ} {γ : ℝ → Cov S}

/-- The state of the walk in tile `a` in direction `o`. -/
def st (u : LT S ι → H.Fb W) (a : LT S ι) (o : Bool) : H.Fb W :=
  W.oT H.noBigon (tree _) a.1 o 0 0 (u a)

/-- The frame of the walk in tile `a` in direction `o`. -/
def fr (a : LT S ι) (o : Bool) := (W.op H.noBigon a.1 o).c 0 0

variable (u : LT S ι → H.Fb W)

/-- Leaving tile `a` at time `t` in direction `o`. -/
lemma cross (hγ : HSeg F L γ) (hV : ∀ t ∈ Icc 0 L, pr (γ t) ∉ H.V)
    (hu : ∀ a b x, x ∈ T.K a → x ∈ T.K b → H.tr W (tree _) a.1 b.1 (pr x) (u a) = u b)
    {a : LT S ι} {o : Bool} {t : ℝ} (ht : t ∈ Ico 0 L) (ha : γ t ∈ T.K a)
    (hloc0 : T.Loc L γ a o t)
    (hex : (T.lc a (γ t)).2 = sc (T.len a.1 true) (!o)) :
    ∃ b o', γ t ∈ T.K b ∧ T.Loc L γ b o' t ∧ T.room b.1 o' (T.lc b (γ t)) = T.len b.1 true ∧
      Adv (W.G H.noBigon) (W.n a.1 true) (H.fr W a o) (H.st W u a o) (H.fr W b o')
        (H.st W u b o') := by
  obtain ⟨b, o', hb, hloc, hroom⟩ := T.exists_ahead hγ ht
  have hab : a.1 ≠ b.1 := fun e => by
    obtain rfl := T.eq_of_fst ha hb e
    have hle : 𝓝[Ioc t L] t ≤ 𝓝[Icc 0 L] t :=
      nhdsWithin_mono _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1))
    have : (𝓝[Ioc t L] t).NeBot := left_nhdsWithin_Ioc_neBot ht.2
    have hsm : ∀ᶠ s in 𝓝[Ioc t L] t, s - t < T.room a.1 o' (T.lc a (γ t)) :=
      Filter.mem_of_superset ((Iio_mem_nhds (lt_add_of_pos_right t hroom)) |>
        fun h => mem_nhdsWithin_of_mem_nhds h) fun s hs => by
          have : s < t + _ := hs
          change s - t < _; linarith
    obtain ⟨s, ⟨h1, h2⟩, h3, h4⟩ := (((hloc.filter_mono hle).and (hloc0.filter_mono hle)).and
      (hsm.and self_mem_nhdsWithin)).exists
    have hm := T.mvh_mem (T.lc_spec ha).1 (sub_pos.2 h4.1).le h3.le
    have e1 := h1.1 hm
    have e2 := h2.2 ⟨_, hm, e1.symm⟩
    rw [e1, T.lc_lf hm] at e2
    obtain rfl := mvh_inj (sub_ne_zero.2 h4.1.ne') e2
    rw [Tiling.room, hex] at hroom
    exact Bool.not_ne_self _ (o_eq_of_room hroom).symm
  obtain ⟨hp, -⟩ := T.lc_spec ha
  obtain ⟨hq, -⟩ := T.lc_spec hb
  have hga : T.gp a.1 (T.lc a (γ t)) = pr (γ t) := (crd_spec (T.pr_mem ha)).2
  have hgb : T.gp b.1 (T.lc b (γ t)) = pr (γ t) := (crd_spec (T.pr_mem hb)).2
  obtain ⟨e, r, hi, hj, hr, hpe, hqe⟩ := H.exists_inner hp hq (hga.trans hgb.symm) hab
    (by rw [hga]; exact hV t (Ico_subset_Icc_self ht))
  obtain ⟨f, hf, hrf, hpf⟩ := H.exists_on (d := true) hp hex
  have hfi : (H.Z.side f).1 = a.1 := by rw [hf]
  obtain ⟨rfl, -⟩ := H.eq_of_pt (hi.trans hfi.symm) hr (hpe.trans hpf.symm) hrf
  have hs' : (H.Z.side (H.Z.mt e)).2.2 = xor o (H.Z.fl e) := by rw [H.Z.mt_hi, hf]; simp
  have hax : (H.Z.side (H.Z.mt e)).2.1 = true := by rw [H.Z.mt_ax, hf]
  have hent : (T.lc b (γ t)).2 = sc (T.len b.1 true) (xor o (H.Z.fl e)) := by
    have := H.Z.co_pt (H.Z.mt e) (H.Z.cm e r)
    rwa [hqe, hax, hs', hj, H.len_eq] at this
  obtain rfl : o' = xor o (H.Z.fl e) := o_eq_of_room (by rwa [Tiling.room, hent] at hroom)
  refine ⟨b, _, hb, hloc, by rw [Tiling.room, hent, rem_entry], ?_⟩
  have htr := hu a b _ ha hb
  rw [H.tr_inn W _ ⟨hi, hj, r, hr, by rw [im, hi, hpe, hga]⟩] at htr
  have := W.adv_cross H.noBigon e hf (u a)
  rw [hj, htr] at this
  exact this

/-- The walk along `γ` from time `t` to the end. -/
lemma walk (hγ : HSeg F L γ) (hV : ∀ t ∈ Icc 0 L, pr (γ t) ∉ H.V)
    (hu : ∀ a b x, x ∈ T.K a → x ∈ T.K b → H.tr W (tree _) a.1 b.1 (pr x) (u a) = u b)
    {m M : ℝ} (hm : ∀ i, m ≤ T.len i true) (hM : ∀ i, T.len i true ≤ M) (k : ℕ) :
    ∀ (t : ℝ) (a : LT S ι) (o : Bool), t ∈ Ico 0 L → γ t ∈ T.K a → T.Loc L γ a o t →
      0 < T.room a.1 o (T.lc a (γ t)) → L - t ≤ T.room a.1 o (T.lc a (γ t)) + k * m →
      ∃ n b o', γ L ∈ T.K b ∧
        Adv (W.G H.noBigon) n (H.fr W a o) (H.st W u a o) (H.fr W b o') (H.st W u b o') ∧
        L - t ≤ M * (n + 1) := by
  have hM0 : 0 ≤ M := (T.len_pos (Classical.choice H.Z.nonempty) true).le.trans (hM _)
  have fin : ∀ (t : ℝ) (a : LT S ι) (o : Bool), t ∈ Ico 0 L → γ t ∈ T.K a → T.Loc L γ a o t →
      L - t ≤ T.room a.1 o (T.lc a (γ t)) →
      ∃ n b o', γ L ∈ T.K b ∧
        Adv (W.G H.noBigon) n (H.fr W a o) (H.st W u a o) (H.fr W b o') (H.st W u b o') ∧
        L - t ≤ M * (n + 1) := by
    intro t a o ht ha hloc hend
    have hrM : T.room a.1 o (T.lc a (γ t)) ≤ M := (rem_le o (T.lc_spec ha).1.2).trans (hM _)
    have hf := T.follow hγ ht.1 (r := L - t) (by linarith) hloc ha hend
    refine ⟨0, a, o, ⟨_, T.mvh_mem (T.lc_spec ha).1 (sub_pos.2 ht.2).le hend, ?_⟩,
      .refl _ _, by rw [Nat.cast_zero]; linarith⟩
    exact (hf L ⟨ht.2.le, by linarith⟩).symm
  induction k with
  | zero =>
    intro t a o ht ha hloc _ hk
    exact fin t a o ht ha hloc (by rw [Nat.cast_zero] at hk; linarith)
  | succ k ih =>
    intro t a o ht ha hloc hroom hk
    have hrM : T.room a.1 o (T.lc a (γ t)) ≤ M := (rem_le o (T.lc_spec ha).1.2).trans (hM _)
    by_cases hend : L - t ≤ T.room a.1 o (T.lc a (γ t))
    · exact fin t a o ht ha hloc hend
    rw [not_le] at hend
    set r := T.room a.1 o (T.lc a (γ t)) with hr
    have hf := T.follow hγ ht.1 (r := r) (by linarith) hloc ha le_rfl
    obtain ⟨hK, hlc, hloc'⟩ := T.loc_after hγ ht.1 hroom (by linarith) ha le_rfl hf
    have ht' : t + r ∈ Ico 0 L := ⟨by linarith [ht.1], by linarith⟩
    obtain ⟨b, o', hb, hlb, hrb, hadv⟩ := H.cross W u hγ hV hu ht' hK hloc' (by
      rw [hlc]; exact rem_exit _ _ _)
    push_cast at hk
    obtain ⟨n, c, o'', hc, hadv', hn⟩ := ih (t + r) b o' ht' hb hlb
      (by rw [hrb]; exact T.len_pos _ _) (by rw [hrb]; linarith [hm b.1])
    refine ⟨_, c, o'', hc, hadv.trans hadv', ?_⟩
    have : (1 : ℝ) ≤ W.n a.1 true := by exact_mod_cast W.n_pos a.1 true
    push_cast
    nlinarith

lemma disp_oT (i : ι) (o : Bool) : ∃ M, Disp M (W.oT H.noBigon (tree _) i o 0 0) := by
  unfold Wt.oT
  split_ifs
  · exact ⟨_, (disp_T _ _ _).mul (disp_T _ _ _)⟩
  · exact ⟨_, (disp_T _ _ _).mul disp_one⟩

include H W in
/-- The seams of a tiling give the coarse lower bound for horizontal segments. -/
theorem hsegLower : HSegLower F := by
  have := T.finite
  have := H.Z.nonempty
  obtain ⟨Λ, hΛ⟩ := H.exists_labels W
  obtain ⟨D, hD⟩ := H.exists_disp W
  obtain ⟨D', hD'⟩ := exists_disp_finite (finite_range fun io : ι × Bool =>
    W.oT H.noBigon (tree _) io.1 io.2 0 0) (by rintro _ ⟨io, rfl⟩; exact H.disp_oT W io.1 io.2)
  obtain ⟨A, B, hA, hB, hAB⟩ := T.exists_coarse (M := 3 * D) (by positivity)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => T.len i true
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => T.len i true
  set m := T.len i₀ true
  set M := T.len i₁ true
  have hm0 : 0 < m := T.len_pos _ _
  have hM0 : 0 < M := T.len_pos _ _
  refine ⟨H.V, H.finite_V, 1 / ((A + 1) * M), (2 * D + 2 * D' + B) / (A + 1) + 1, by positivity,
    fun L γ hL hγ hV => ?_⟩
  obtain ⟨a, o, ha, hloc, hroom⟩ := T.exists_ahead hγ ⟨le_rfl, hL⟩
  let ρ : H.Fb W := (W.oT H.noBigon (tree _) a.1 o 0 0 * Λ a)⁻¹ (root _)
  let u : LT S ι → H.Fb W := fun b => Λ b ρ
  have hu : ∀ a b x, x ∈ T.K a → x ∈ T.K b → H.tr W (tree _) a.1 b.1 (pr x) (u a) = u b :=
    fun a b x h1 h2 => congrArg (fun σ : Equiv.Perm (H.Fb W) => σ ρ) (hΛ a b x h1 h2)
  have hroot : H.st W u a o = root _ :=
    (W.oT H.noBigon (tree _) a.1 o 0 0 * Λ a).apply_symm_apply _
  obtain ⟨k, hk⟩ := exists_nat_ge (L / m)
  rw [div_le_iff₀ hm0] at hk
  obtain ⟨n, b, o', hb, hadv, hn⟩ := H.walk W u hγ hV hu hi₀ hi₁ k 0 a o ⟨le_rfl, hL⟩ ha hloc
    hroom (by linarith)
  rw [hroot] at hadv
  have hdep := hadv.dep_root
  have d1 : ∀ a b x, x ∈ T.K a → x ∈ T.K b →
      dep1 (u b) ≤ dep1 (u a) + D ∧ dep1 (u a) ≤ dep1 (u b) + D := fun a b x h1 h2 => by
    rw [← hu a b x h1 h2]; exact hD a b x h1 h2 _
  have d2 : ∀ a o, dep1 (H.st W u a o) ≤ dep1 (u a) + D' ∧
      dep1 (u a) ≤ dep1 (H.st W u a o) + D' := fun a o => hD' _ ⟨(a.1, o), rfl⟩ _
  let φ : Cov S → ℝ := fun x => dep1 (u (T.tileOf x))
  have hφ : ∀ x y, T.Near x y → |φ y - φ x| ≤ 3 * D := by
    rintro x y ⟨c, c', w, h1, h2, h3, h4⟩
    have e1 := d1 _ _ x (T.mem_tileOf x) h1
    have e2 := d1 _ _ w h3 h4
    have e3 := d1 _ _ y h2 (T.mem_tileOf y)
    have f1 : (dep1 (u (T.tileOf y)) : ℝ) ≤ dep1 (u (T.tileOf x)) + 3 * D := by
      exact_mod_cast (by omega : dep1 (u (T.tileOf y)) ≤ dep1 (u (T.tileOf x)) + 3 * D)
    have f2 : (dep1 (u (T.tileOf x)) : ℝ) ≤ dep1 (u (T.tileOf y)) + 3 * D := by
      exact_mod_cast (by omega : dep1 (u (T.tileOf x)) ≤ dep1 (u (T.tileOf y)) + 3 * D)
    exact abs_sub_le_iff.2 ⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩
  have hup : φ (γ L) - φ (γ 0) ≤ A * fd1 F (γ 0) (γ L) + B := hAB φ hφ _ _
  have g1 := d1 _ _ _ (T.mem_tileOf (γ 0)) ha
  have g2 := d1 _ _ _ hb (T.mem_tileOf (γ L))
  have g3 := d2 a o
  have g4 := d2 b o'
  rw [hroot] at g3
  have g5 : dep1 (root (W.G H.noBigon)) = 0 := rfl
  have g6 : (n : ℝ) + dep1 (u (T.tileOf (γ 0))) ≤
      dep1 (u (T.tileOf (γ L))) + (2 * D + 2 * D') := by
    exact_mod_cast (by omega : n + dep1 (u (T.tileOf (γ 0))) ≤
      dep1 (u (T.tileOf (γ L))) + (2 * D + 2 * D'))
  simp only [φ] at hup
  have hfd := (fd1 F).nonneg (γ 0) (γ L)
  have hA1 : 0 < A + 1 := by linarith
  have h1 : L / M ≤ n + 1 := by rw [div_le_iff₀ hM0]; linarith
  have h2 : (n : ℝ) - (2 * D + 2 * D' + B) ≤ (A + 1) * fd1 F (γ 0) (γ L) := by linarith
  have h3 : L / M - 1 - (2 * D + 2 * D' + B) ≤ (A + 1) * fd1 F (γ 0) (γ L) := by linarith
  have e : 1 / ((A + 1) * M) * L - ((2 * D + 2 * D' + B) / (A + 1) + 1) =
      (L / M - (A + 1) - (2 * D + 2 * D' + B)) / (A + 1) := by field_simp; ring
  rw [e, div_le_iff₀ hA1]
  linarith

/-- The seams of a tiling give the coarse lower bound for horizontal segments. -/
theorem hsegLower_of_geoSeams {ι E : Type} [Fintype E] {T : Tiling F ι} (H : GeoSeams T E) :
    HSegLower F := by
  have := T.finite
  have := Fintype.ofFinite ι
  exact H.hsegLower H.Z.nonempty_wt.some

end GeoSeams

/-- The existence of seams for some tiling of every flat structure carrying a pseudo-Anosov
map. -/
def HasGeoSeams : Prop :=
  ∀ (S : Surface) (F : FlatStructure S) (f : S ≃ₜ S) (lam : ℝ), 1 < lam →
    F.IsAffine f (stretch lam) →
      ∃ (ι E : Type) (_ : Fintype E) (T : Tiling F ι), Nonempty (GeoSeams T E)

theorem stretchLeGrowth_of_geoSeams (h : HasGeoSeams) : Contract.StretchLeGrowth :=
  stretchLeGrowth_of_growth (Stretch.flatGrowth_of_hseg fun S F f lam hl hf => by
    obtain ⟨ι, E, _, T, ⟨H⟩⟩ := h S F f lam hl hf
    exact H.hsegLower_of_geoSeams)
end
end Fried.Final
