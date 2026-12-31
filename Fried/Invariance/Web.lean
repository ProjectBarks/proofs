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

public import Fried.Invariance.Cell

/-! Embedded graphs of minimum degree two on a surface, their rotation systems and the sides
of their edges. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Growth (mem01 mem11 one_sub_mem one_sub_mem')
open Fried.NormalForm (Cyc)

noncomputable section

/-- An embedded finite graph on `S` in which every vertex has degree at least two. -/
structure Web (Δ : Type) (S : Surface) where
  finite : Finite Δ
  edge : Δ → ℝ → S
  cont : ∀ d, Continuous (edge d)
  opp : Δ → Δ
  opp_opp : ∀ d, opp (opp d) = d
  opp_ne : ∀ d, opp d ≠ d
  edge_opp : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, edge (opp d) t = edge d (1 - t)
  inj : ∀ d e, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, edge d s = edge e t →
    (s = 0 ∧ t = 0) ∨ (d = e ∧ s = t) ∨ (e = opp d ∧ t = 1 - s)
  other : ∀ d, ∃ e, e ≠ d ∧ edge e 0 = edge d 0

/-- The path coming in along `b` and going out along `a`. -/
def bend {X : Type} (a b : ℝ → X) (t : ℝ) : X := if t ≤ 0 then b (-t) else a t

lemma bend_nonpos {X : Type} (a b : ℝ → X) {t : ℝ} (h : t ≤ 0) : bend a b t = b (-t) := if_pos h

lemma bend_nonneg {X : Type} {a b : ℝ → X} (h0 : a 0 = b 0) {t : ℝ} (h : 0 ≤ t) :
    bend a b t = a t := by
  rcases h.eq_or_lt with rfl | h
  · rw [bend_nonpos _ _ le_rfl, neg_zero, h0]
  · exact if_neg (not_le.2 h)

lemma Fan.cut_eq {S : Surface} {K : Set S} {x : S} {ι : Type} [Finite ι] {γ : ι → ℝ → S}
    {T : ℝ} (F : Fan K x γ T) (i : ι) : F.cut i = bend (γ i) (γ (F.R.nxt i)) := rfl

lemma Fan.ε_mem {S : Surface} {K : Set S} {x : S} {ι : Type} {γ : ι → ℝ → S}
    {T : ℝ} (F : Fan K x γ T) : (0 : ℝ) ∈ Ioo (-F.ε) F.ε := ⟨neg_lt_zero.2 F.εpos, F.εpos⟩

lemma Fan.half_mem {S : Surface} {K : Set S} {x : S} {ι : Type} {γ : ι → ℝ → S}
    {T : ℝ} (F : Fan K x γ T) : F.ε / 2 ∈ Ioo 0 F.ε := ⟨half_pos F.εpos, half_lt_self F.εpos⟩

lemma Fan.out_mem {S : Surface} {K : Set S} {x : S} {ι : Type} {γ : ι → ℝ → S}
    {T : ℝ} (F : Fan K x γ T) {t : ℝ} (ht : t ∈ Ioo 0 F.ε) : t ∈ Ioo (-F.ε) F.ε :=
  ⟨F.ε_mem.1.trans ht.1, ht.2⟩

lemma Fan.in_mem {S : Surface} {K : Set S} {x : S} {ι : Type} {γ : ι → ℝ → S}
    {T : ℝ} (F : Fan K x γ T) {t : ℝ} (ht : t ∈ Ioo 0 F.ε) : -t ∈ Ioo (-F.ε) F.ε :=
  ⟨neg_lt_neg ht.2, (neg_lt_zero.2 ht.1).trans F.εpos⟩

lemma disjoint_of_mem {X : Type} {L M : Filter X} {A B : Set X} (hA : A ∈ L) (hB : B ∈ M)
    (h : Disjoint A B) : Disjoint L M := Filter.disjoint_of_disjoint_of_mem h hA hB

lemma IsLft.disjoint {S : Surface} {K : Set S} {γ γ' : ℝ → S} {s t : ℝ} {L M : Filter S}
    (h : IsLft K γ s L) (h' : IsLft K γ' t M) (hne : γ s ≠ γ' t) : Disjoint L M :=
  (disjoint_nhds_nhds.2 hne).mono (h.le.trans nhdsWithin_le_nhds) (h'.le.trans nhdsWithin_le_nhds)

namespace Web
variable {Δ : Type} {S : Surface} (W : Web Δ S)

/-- The union of the edges. -/
def K : Set S := ⋃ d, W.edge d '' Icc 0 1

lemma mem_K (d : Δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : W.edge d t ∈ W.K :=
  mem_iUnion.2 ⟨d, t, ht, rfl⟩

lemma isClosed_K : IsClosed W.K :=
  have := W.finite
  isClosed_iUnion_of_finite fun d => (isCompact_Icc.image (W.cont d)).isClosed

lemma edge_one (d : Δ) : W.edge d 1 = W.edge (W.opp d) 0 := by
  rw [W.edge_opp d 0 mem01, sub_zero]

lemma exists_Ico {x : S} (hx : x ∈ W.K) : ∃ d, ∃ t ∈ Ico (0 : ℝ) 1, W.edge d t = x := by
  obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 hx
  rcases ht.2.lt_or_eq with h | rfl
  · exact ⟨d, t, ⟨ht.1, h⟩, rfl⟩
  · exact ⟨_, 0, ⟨le_rfl, one_pos⟩, (W.edge_one d).symm⟩

/-- Fibers at interior points of edges. -/
lemma inj_mid {d e : Δ} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : W.edge d s = W.edge e t) : (d = e ∧ s = t) ∨ (e = W.opp d ∧ t = 1 - s) := by
  rcases ht.2.lt_or_eq with h1 | rfl
  · rcases W.inj d e s (Ioo_subset_Ico_self hs) t ⟨ht.1, h1⟩ h with h | h | h
    · exact absurd h.1 hs.1.ne'
    · exact .inl h
    · exact .inr h
  · rw [W.edge_one] at h
    rcases W.inj d _ s (Ioo_subset_Ico_self hs) 0 ⟨le_rfl, one_pos⟩ h with h | h | h
    · exact absurd h.1 hs.1.ne'
    · exact absurd h.2 hs.1.ne'
    · linarith [hs.2, h.2]

lemma mid_ne {d e : Δ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : W.edge d s ≠ W.edge e 0 := fun h => by
  rcases W.inj_mid hs mem01 h with h | h
  · exact hs.1.ne' h.2
  · linarith [hs.2, h.2]

/-- Near `x` the graph lies in the pieces `O e` of the edges, if these contain every
preimage of `x`. -/
lemma ev_K {x : S} {P : S → Prop} (O : Δ → Set ℝ) (hO : ∀ e, IsOpen (O e))
    (hx : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, W.edge e t = x → t ∈ O e)
    (hP : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ O e → P (W.edge e t)) :
    ∀ᶠ y in 𝓝 x, y ∈ W.K → P y := by
  have := W.finite
  have hc : IsClosed (⋃ e, W.edge e '' (Icc 0 1 \ O e)) :=
    isClosed_iUnion_of_finite fun e => ((isCompact_Icc.diff (hO e)).image (W.cont e)).isClosed
  have hn : x ∉ ⋃ e, W.edge e '' (Icc 0 1 \ O e) := fun h => by
    obtain ⟨e, t, ht, h⟩ := mem_iUnion.1 h; exact ht.2 (hx e t ht.1 h)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy hK
  obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hK
  exact hP e t ht (by_contra fun h => hy (mem_iUnion.2 ⟨e, t, ⟨ht, h⟩, rfl⟩))

lemma vert_eq {d e : Δ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : W.edge e t = W.edge d 0) :
    t = 0 ∨ t = 1 := by
  by_contra hn
  push Not at hn
  exact W.mid_ne ⟨ht.1.lt_of_ne' hn.1, ht.2.lt_of_ne hn.2⟩ h

/-! ### Vertices -/

/-- The darts leaving `x`. -/
abbrev Out (x : S) := {d : Δ // W.edge d 0 = x}

instance (x : S) : Finite (W.Out x) := have := W.finite; inferInstance

/-- The vertices. -/
abbrev Vert := {x : S // ∃ d, W.edge d 0 = x}

instance (x : W.Vert) : Nontrivial (W.Out x) := by
  obtain ⟨x, d, rfl⟩ := x
  obtain ⟨e, he, h⟩ := W.other d
  exact ⟨⟨⟨e, h⟩, ⟨d, rfl⟩, fun h => he (congrArg Subtype.val h)⟩⟩

lemma spokes_vert (x : W.Vert) : Spokes W.K x (W.Out x) (fun d => W.edge d) (1 / 4) := by
  obtain ⟨x, d₀, rfl⟩ := x
  have sub : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 4) → t ∈ Ico (0 : ℝ) 1 := fun ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  refine ⟨by norm_num, fun d => W.cont d, fun d => d.2,
    fun d t ht => W.mem_K d (Ico_subset_Icc_self (sub ht)), fun d e s hs t ht h => ?_, ?_⟩
  · rcases W.inj d e s (sub hs) t (sub ht) h with ⟨rfl, rfl⟩ | ⟨h', rfl⟩ | ⟨-, rfl⟩
    · exact ⟨rfl, fun h => (h rfl).elim⟩
    · exact ⟨rfl, fun _ => Subtype.ext h'⟩
    · linarith [hs.2, ht.2]
  · refine W.ev_K (fun e => ({t | t < 1 / 4} ∩ {_t | W.edge e 0 = W.edge d₀ 0}) ∪
      ({t | 3 / 4 < t} ∩ {_t | W.edge e 1 = W.edge d₀ 0}))
      (fun e => ((isOpen_lt continuous_id continuous_const).inter isOpen_const).union
        ((isOpen_lt continuous_const continuous_id).inter isOpen_const)) (fun e t ht h => ?_)
      fun e t ht h => ?_
    · rcases W.vert_eq ht h with rfl | rfl
      · exact .inl ⟨show (0 : ℝ) < 1 / 4 by norm_num, h⟩
      · exact .inr ⟨show (3 / 4 : ℝ) < 1 by norm_num, h⟩
    · rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨⟨e, h'⟩, t, ⟨ht.1, le_of_lt h⟩, rfl⟩
      · have h : 3 / 4 < t := h
        refine ⟨⟨W.opp e, (W.edge_one e).symm.trans h'⟩, 1 - t, ⟨by linarith [ht.2], by linarith⟩, ?_⟩
        change W.edge (W.opp e) _ = _
        rw [W.edge_opp e _ (one_sub_mem ht), sub_sub_cancel]

/-- The fan at a vertex. -/
def vfan (x : W.Vert) : Fan W.K x (fun d : W.Out x => W.edge d) (1 / 4) :=
  (exists_fan (W.spokes_vert x)).some

/-- The vertex of `d`. -/
def vert (d : Δ) : W.Vert := ⟨W.edge d 0, d, rfl⟩

/-- The rotation system. -/
def rot : Cyc Δ S where
  lab d := W.edge d 0
  pos d := (W.vfan (W.vert d)).R.ang ⟨d, rfl⟩
  inj d e h h' := by
    have key : ∀ (x y : W.Vert) (a : W.Out x) (b : W.Out y), x = y →
        ((W.vfan x).R.ang a : UnitAddCircle) = (W.vfan y).R.ang b → a.1 = b.1 := by
      rintro x _ a b rfl h
      exact congrArg Subtype.val ((W.vfan x).R.cyc.inj a b rfl h)
    exact key _ _ _ _ (Subtype.ext h) h'

/-- The next dart counterclockwise around the same vertex. -/
def nxt : Equiv.Perm Δ := haveI := W.finite; W.rot.perm

lemma nxt_vert (d : Δ) : W.edge (W.nxt d) 0 = W.edge d 0 :=
  have := W.finite; W.rot.lab_next d

lemma prv_vert (d : Δ) : W.edge (W.nxt.symm d) 0 = W.edge d 0 := by
  rw [← W.nxt_vert (W.nxt.symm d), Equiv.apply_symm_apply]

lemma pos_rot (x : W.Vert) (a : W.Out x) : W.rot.pos a = (W.vfan x).R.cyc.pos a := by
  obtain ⟨d, hd⟩ := a
  obtain ⟨x, hx⟩ := x
  change W.edge d 0 = x at hd
  subst hd; rfl

lemma nxt_fan (x : W.Vert) (a : W.Out x) : ((W.vfan x).R.nxt a).1 = W.nxt a := by
  have := W.finite
  set C := (W.vfan x).R.cyc
  symm
  refine W.rot.next_eq (r := (C.next a).1) (d := C.len a)
    ((C.next a).2.trans a.2.symm) ⟨C.len_pos a, C.len_le_one a⟩ ?_ fun e he d' hd' => ?_
  · rw [W.pos_rot x a, W.pos_rot x (C.next a)]; exact (C.pos_next a).symm
  · have := C.not_inside (q := a) (s := ⟨e, he.trans a.2⟩) rfl hd'
    rwa [← W.pos_rot x a, ← W.pos_rot x ⟨e, he.trans a.2⟩] at this

lemma nxt_ne (d : Δ) : W.nxt d ≠ d := fun h =>
  (W.vfan (W.vert d)).R.nxt_ne ⟨d, rfl⟩ (Subtype.ext ((W.nxt_fan _ _).trans h))

lemma reach (x : W.Vert) (a b : W.Out x) : ∃ n : ℕ, (W.nxt : Δ → Δ)^[n] a = b := by
  have := W.finite
  obtain ⟨n, hn⟩ := W.rot.reach (q := a.1) (s := b.1) (b.2.trans a.2.symm)
  exact ⟨n + 1, hn⟩

/-- The next dart around the face on the left. -/
def step : Equiv.Perm Δ :=
  (⟨W.opp, W.opp, W.opp_opp, W.opp_opp⟩ : Equiv.Perm Δ).trans W.nxt.symm

lemma step_apply (d : Δ) : W.step d = W.nxt.symm (W.opp d) := rfl

lemma nxt_step (d : Δ) : W.nxt (W.step d) = W.opp d := Equiv.apply_symm_apply _ _

lemma nxt_step_symm (d : Δ) : W.opp (W.step.symm d) = W.nxt d := by
  rw [← W.nxt_step, Equiv.apply_symm_apply]

lemma step_vert (d : Δ) : W.edge (W.step d) 0 = W.edge d 1 := by
  rw [step_apply, prv_vert, edge_one]

/-! ### Sides -/

/-- The path bounding the corner on the left of `d` at its vertex. -/
def crn (d : Δ) : ℝ → S := bend (W.edge d) (W.edge (W.nxt d))

lemma cut_fan (x : W.Vert) (a : W.Out x) : (W.vfan x).cut a = W.crn a := by
  rw [Fan.cut_eq, crn, W.nxt_fan]

lemma crn_nonneg (d : Δ) {t : ℝ} (h : 0 ≤ t) : W.crn d t = W.edge d t :=
  bend_nonneg (W.nxt_vert d).symm h

lemma crn_nonpos (d : Δ) {t : ℝ} (h : t ≤ 0) : W.crn d t = W.edge (W.nxt d) (-t) :=
  bend_nonpos _ _ h

/-- The two halves of an edge around an interior point. -/
def halves (d : Δ) (t : ℝ) (b : Bool) (s : ℝ) : S := if b then W.edge d (t + s) else W.edge d (t - s)

lemma spokes_mid (d : Δ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Spokes W.K (W.edge d t) Bool (W.halves d t) (min t (1 - t) / 2) := by
  set T := min t (1 - t) / 2 with hT
  have hT0 : 0 < T := half_pos (lt_min ht.1 (sub_pos.2 ht.2))
  have hT1 : 2 * T ≤ t := by rw [hT]; linarith [min_le_left t (1 - t)]
  have hT2 : 2 * T ≤ 1 - t := by rw [hT]; linarith [min_le_right t (1 - t)]
  let u : Bool → ℝ → ℝ := fun b s => if b then t + s else t - s
  have hu : ∀ b s, W.halves d t b s = W.edge d (u b s) := fun b s => by cases b <;> rfl
  have hum : ∀ b, ∀ s ∈ Icc 0 T, u b s ∈ Ioo (0 : ℝ) 1 := fun b s hs => by
    cases b <;> simp only [u, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith [hs.1, hs.2]
  refine ⟨hT0, fun b => ?_, fun b => by cases b <;> simp [halves], fun b s hs => ?_,
    fun b c s hs s' hs' h => ?_, ?_⟩
  · cases b
    · exact (W.cont d).comp (continuous_const.sub continuous_id)
    · exact (W.cont d).comp (continuous_const.add continuous_id)
  · rw [hu]; exact W.mem_K d (Ioo_subset_Icc_self (hum b s hs))
  · rw [hu, hu] at h
    rcases W.inj_mid (hum b s hs) (Ioo_subset_Icc_self (hum c s' hs')) h with ⟨-, h⟩ | ⟨h, -⟩
    · cases b <;> cases c <;> simp only [u, Bool.false_eq_true, if_false, if_true] at h
      · exact ⟨by linarith, fun _ => rfl⟩
      · exact ⟨by linarith [hs.1, hs'.1], fun h' => (h' (by linarith [hs.1, hs'.1])).elim⟩
      · exact ⟨by linarith [hs.1, hs'.1], fun h' => (h' (by linarith [hs.1, hs'.1])).elim⟩
      · exact ⟨by linarith, fun _ => rfl⟩
    · exact absurd h.symm (W.opp_ne d)
  · have cov : ∀ v, |v - t| < T → ∃ b, ∃ s ∈ Icc 0 T, W.halves d t b s = W.edge d v := fun v hv => by
      rw [abs_lt] at hv
      rcases le_total t v with h | h
      · exact ⟨true, v - t, ⟨by linarith, by linarith⟩, by simp [halves]⟩
      · exact ⟨false, t - v, ⟨by linarith, by linarith⟩, by simp [halves]⟩
    refine W.ev_K (fun e => ({v | |v - t| < T} ∩ {_v | e = d}) ∪
      ({v | |1 - v - t| < T} ∩ {_v | e = W.opp d}))
      (fun e => ((isOpen_lt (by fun_prop) continuous_const).inter isOpen_const).union
        ((isOpen_lt (by fun_prop) continuous_const).inter isOpen_const)) (fun e v hv h => ?_)
      fun e v hv h => ?_
    · rcases W.inj_mid ht hv h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨show |t - t| < T by simpa using hT0, rfl⟩
      · exact .inr ⟨show |1 - (1 - t) - t| < T by simpa using hT0, rfl⟩
    · rcases h with ⟨h, rfl : e = d⟩ | ⟨h, rfl : e = W.opp d⟩
      · exact cov v h
      · rw [W.edge_opp d v hv]; exact cov _ h

/-- The left side of `d` at `t`; at `t = 0` the corner on the left of `d`. -/
def sd (d : Δ) (t : ℝ) : Filter S := if t = 0 then lft W.K (W.crn d) 0 else lft W.K (W.edge d) t

lemma sd_zero (d : Δ) : W.sd d 0 = lft W.K (W.crn d) 0 := if_pos rfl
lemma sd_pos {d : Δ} {t : ℝ} (ht : 0 < t) : W.sd d t = lft W.K (W.edge d) t := if_neg ht.ne'

lemma sd_fan (x : W.Vert) (a : W.Out x) : W.sd a 0 = (W.vfan x).side a 0 := by
  rw [sd_zero, ← cut_fan, (W.vfan x).lft_eq a (W.vfan x).ε_mem]

/-- The local picture at an interior point of an edge. -/
structure Mid (d : Δ) (t : ℝ) : Prop where
  ex : ∃ L, IsLft W.K (W.edge d) t L
  uniq : Uniq W.K (W.edge d) t
  disj : Disjoint (lft W.K (W.edge d) t) (lft W.K (W.edge (W.opp d)) (1 - t))
  nbhd : ∀ M, M ∈ lft W.K (W.edge d) t → M ∈ lft W.K (W.edge (W.opp d)) (1 - t) →
    (∀ᶠ s in 𝓝 t, W.edge d s ∈ M) → M ∈ 𝓝 (W.edge d t)

lemma mid (d : Δ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : W.Mid d t := by
  have H := W.spokes_mid d ht
  obtain ⟨F⟩ := exists_fan H
  have hnx : ∀ b, F.R.nxt b = !b := fun b => Bool.eq_not_of_ne (F.R.nxt_ne b)

  have hT1 : F.ε < t := by
    have := (F.εlt true).trans_le (F.le true); linarith [min_le_left t (1 - t), ht.1]
  have hT2 : F.ε < 1 - t := by
    have := (F.εlt true).trans_le (F.le true); linarith [min_le_right t (1 - t), ht.2]
  have c1 : ∀ L, IsLft W.K (F.cut true) 0 L ↔ IsLft W.K (W.edge d) t L := fun L => by
    have := isLft_hsc (K := W.K) (γ := W.edge d) (γ' := F.cut true) (c := t) (t := 0) (L := L)
      one_pos (by
        filter_upwards with s
        rw [Fan.cut_eq, hnx]
        rcases le_total s 0 with h | h
        · rw [bend_nonpos _ _ h]; simp [halves]; ring_nf
        · rw [bend_nonneg (by simp [halves]) h]; simp [halves, add_comm])
    simpa using this
  have c2 : ∀ L, IsLft W.K (F.cut false) 0 L ↔ IsLft W.K (W.edge (W.opp d)) (1 - t) L := fun L => by
    have := isLft_hsc (K := W.K) (γ := W.edge (W.opp d)) (γ' := F.cut false) (c := 1 - t)
      (t := 0) (L := L) one_pos (by
        filter_upwards [Ioo_mem_nhds F.ε_mem.1 F.ε_mem.2] with s hs
        rw [Fan.cut_eq, hnx, W.edge_opp d _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        rcases le_total s 0 with h | h
        · rw [bend_nonpos _ _ h]; simp [halves]; ring_nf
        · rw [bend_nonneg (by simp [halves]) h]; simp [halves]; ring_nf)
    simpa using this
  have e1 : lft W.K (W.edge d) t = F.side true 0 := by
    rw [← lft_congr c1, F.lft_eq _ F.ε_mem]
  have e2 : lft W.K (W.edge (W.opp d)) (1 - t) = F.side false 0 := by
    rw [← lft_congr c2, F.lft_eq _ F.ε_mem]
  refine ⟨⟨_, (c1 _).1 (F.isLft true F.ε_mem)⟩, (F.uniq true F.ε_mem).congr c1, ?_, ?_⟩
  · rw [e1, e2]
    exact disjoint_of_mem (F.side_mem _ _) (F.side_mem _ _) (F.disjoint_sec (by decide))
  · intro M h1 h2 h3
    rw [e1] at h1; rw [e2] at h2
    have := F.mem_nhds' true false F.ε_mem (by simpa using F.ε_mem) (by decide) (fun s _ => by
        rw [Rays.cut, Rays.cut, hnx, hnx]
        rcases lt_trichotomy s 0 with h | rfl | h
        · rw [if_pos h.le, if_neg (by linarith)]; rfl
        · simp [F.R.zero]
        · rw [if_neg (not_le.2 h), if_pos (by linarith), neg_neg]; rfl) h1 (by rwa [neg_zero]) (by
      filter_upwards [(show Tendsto (fun s => t + s) (𝓝 0) (𝓝 t) by
        simpa using (continuous_const_add t).tendsto 0).eventually h3] with s hs
      rw [Fan.cut_eq, hnx]
      rcases le_total s 0 with h | h
      · rw [bend_nonpos _ _ h]; simpa [halves] using hs
      · rw [bend_nonneg (by simp [halves]) h]; simpa [halves] using hs)
    simpa [Fan.cut_eq, bend, halves] using this

end Web

end
end Fried.Invariance
