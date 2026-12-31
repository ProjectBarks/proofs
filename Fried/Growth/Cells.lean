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

public import Fried.Growth.Half

/-! Points of a realization of a gluing with half turns: descent, continuity, fibers. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Set Filter Topology Function HalfGluing

noncomputable section

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface}

lemma unturn_false (q : Q) (p : Plane) : unturn (q, false) p = (q, p) := rfl
lemma unturn_true (q : Q) (p : Plane) : unturn (q, true) p = (q, turnPt p) := rfl
lemma unturn_turn (x : Fr Q) (p : Plane) : unturn (halfTurn x) (turnPt p) = unturn x p := by
  obtain ⟨q, b⟩ := x; cases b <;> simp [unturn, halfTurn]
lemma unturn_mem (x : Fr Q) {p : Plane} (h : p ∈ unitSq) : (unturn x p).2 ∈ unitSq := by
  obtain ⟨q, b⟩ := x; cases b; exacts [h, turnPt_mem h]
lemma unturn_unturn (x : Fr Q) (p : Plane) : (unturn x (unturn x p).2).2 = p := by
  obtain ⟨q, b⟩ := x; cases b <;> simp [unturn]

/-- Invariance of a function on oriented cells under the identifications. -/
structure Inv (G : HalfGluing A B Q) {Y : Type} (g : Fr Q → Plane → Y) : Prop where
  turn : ∀ x, ∀ p ∈ unitSq, g (halfTurn x) (turnPt p) = g x p
  right : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, g x (1, y) = g (G.right x) (0, y)
  up : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, g x (s, 1) = g (G.up x) (s, 0)

lemma Inv.base {Y : Type} {g : Fr Q → Plane → Y} (hg : Inv G g) (x : Fr Q) {p : Plane}
    (hp : p ∈ unitSq) : g ((unturn x p).1, false) (unturn x p).2 = g x p := by
  obtain ⟨q, b⟩ := x
  cases b
  · rfl
  · exact hg.turn (q, true) p hp

lemma Inv.eqv {Y : Type} {g : Fr Q → Plane → Y} (hg : Inv G g) {a b : Q × Plane}
    (h : Relation.EqvGen G.Glue a b) : g (a.1, false) a.2 = g (b.1, false) b.2 := by
  induction h with
  | rel _ _ h =>
    cases h with
    | right x y hy => rw [hg.base x ⟨mem11, hy⟩, hg.base _ ⟨mem01, hy⟩]; exact hg.right x y hy
    | up x s hs => rw [hg.base x ⟨hs, mem11⟩, hg.base _ ⟨hs, mem01⟩]; exact hg.up x s hs
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (R : HalfRealization G S)

/-- The point `p` of `x` in the frame of axis `d`. -/
def P (d : Bool) (x : Fr Q) (p : Plane) : S := R.pt x (sw d p)

lemma P_false (x : Fr Q) (p : Plane) : P R false x p = R.pt x p := rfl
lemma P_true (x : Fr Q) (p : Plane) : P R true x p = R.pt x p.swap := rfl
lemma P_not (d : Bool) (x : Fr Q) (p : Plane) : P R (!d) x p = P R d x p.swap := by
  cases d <;> rfl
lemma pt_base (q : Q) (p : Plane) : R.pt (q, false) p = R.cell q p := rfl

@[simp] lemma P_turn (d : Bool) (x : Fr Q) (p : Plane) : P R d (halfTurn x) (turnPt p) = P R d x p := by
  rw [P, P, sw_turnPt, HalfRealization.pt, HalfRealization.pt, unturn_turn]; rfl

lemma P_turn' (d : Bool) (x : Fr Q) (p : Plane) : P R d (halfTurn x) p = P R d x (turnPt p) := by
  rw [← P_turn R d x, turnPt_turnPt]

lemma pt_right (x : Fr Q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : R.pt x (1, y) = R.pt (G.right x) (0, y) :=
  (R.eq_iff _ _ _ (unturn_mem x ⟨mem11, hy⟩) _ (unturn_mem _ ⟨mem01, hy⟩)).2
    (.rel _ _ (.right x y hy))
lemma pt_up (x : Fr Q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : R.pt x (s, 1) = R.pt (G.up x) (s, 0) :=
  (R.eq_iff _ _ _ (unturn_mem x ⟨hs, mem11⟩) _ (unturn_mem _ ⟨hs, mem01⟩)).2
    (.rel _ _ (.up x s hs))

lemma P_fwd (d : Bool) (x : Fr Q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    P R d x (1, y) = P R d (fwd G d x) (0, y) := by
  cases d; exacts [pt_right R x hy, pt_up R x hy]
lemma P_up (d : Bool) (x : Fr Q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P R d x (s, 1) = P R d (fwd G (!d) x) (s, 0) := by
  cases d; exacts [pt_up R x hs, pt_right R x hs]

/-- `P` extended continuously to the plane. -/
def Pc (d : Bool) (x : Fr Q) (p : Plane) : S := P R d x (clp p)

lemma continuousOn_pt (x : Fr Q) : ContinuousOn (R.pt x) unitSq := by
  obtain ⟨q, b⟩ := x
  cases b
  · exact R.continuousOn q
  · exact (R.continuousOn q).comp (f := turnPt) (by unfold turnPt; fun_prop) fun p hp => turnPt_mem hp

@[fun_prop] lemma continuous_Pc (d : Bool) (x : Fr Q) : Continuous (Pc R d x) :=
  (continuousOn_pt R x).comp_continuous (f := fun p => sw d (clp p)) (by fun_prop)
    fun p => sw_mem.2 (clp_mem p)

lemma Pc_eq (d : Bool) (x : Fr Q) {p : Plane} (h : p ∈ unitSq) : Pc R d x p = P R d x p := by
  rw [Pc, clp_eq h]

/-! ### Descent -/

def rep (s : S) : Q × Plane := ((R.surj s).choose, (R.surj s).choose_spec.choose)
lemma rep_mem (s : S) : (rep R s).2 ∈ unitSq := (R.surj s).choose_spec.choose_spec.1
lemma cell_rep (s : S) : R.cell (rep R s).1 (rep R s).2 = s := (R.surj s).choose_spec.choose_spec.2

lemma exists_P (d : Bool) (s : S) : ∃ x, ∃ p ∈ unitSq, P R d x p = s := by
  obtain ⟨q, p, hp, rfl⟩ := R.surj s
  exact ⟨(q, false), sw d p, sw_mem.2 hp, by rw [P, sw_sw]; rfl⟩

/-- Descent of an invariant function. -/
def desc {Y : Type} (g : Fr Q → Plane → Y) (s : S) : Y := g ((rep R s).1, false) (rep R s).2

variable {R}

lemma desc_pt {Y : Type} {g : Fr Q → Plane → Y} (hg : Inv G g) (x : Fr Q) {p : Plane}
    (hp : p ∈ unitSq) : desc R g (R.pt x p) = g x p := by
  rw [← hg.base x hp]
  exact hg.eqv (a := rep R _) (b := unturn x p)
    ((R.eq_iff _ _ _ (rep_mem R _) _ (unturn_mem x hp)).1 (cell_rep R _))

lemma Inv.eq {Y : Type} {g : Fr Q → Plane → Y} (hg : Inv G g) {x y : Fr Q} {p r : Plane}
    (hp : p ∈ unitSq) (hr : r ∈ unitSq) (h : R.pt x p = R.pt y r) : g x p = g y r := by
  rw [← desc_pt (R := R) hg x hp, h, desc_pt hg y hr]

/-- Invariance in the frame of axis `d`. -/
lemma Inv.of {Y : Type} (d : Bool) {g : Fr Q → Plane → Y}
    (turn : ∀ x, ∀ p ∈ unitSq, g (halfTurn x) (turnPt p) = g x p)
    (f : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, g x (1, y) = g (fwd G d x) (0, y))
    (u : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, g x (s, 1) = g (fwd G (!d) x) (s, 0)) :
    Inv G fun x p => g x (sw d p) := by
  cases d
  · exact ⟨turn, f, u⟩
  · exact ⟨fun x p hp => turn x p.swap ⟨hp.2, hp.1⟩, u, f⟩

lemma desc_P {Y : Type} (d : Bool) {g : Fr Q → Plane → Y} (hg : Inv G fun x p => g x (sw d p))
    (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) : desc R (fun x p => g x (sw d p)) (P R d x p) = g x p := by
  rw [P, desc_pt hg x (sw_mem.2 hp), sw_sw]

lemma eq_P {Y : Type} (d : Bool) {g : Fr Q → Plane → Y} (hg : Inv G fun x p => g x (sw d p))
    {x y : Fr Q} {p r : Plane} (hp : p ∈ unitSq) (hr : r ∈ unitSq) (h : P R d x p = P R d y r) :
    g x p = g y r := by
  rw [← desc_P d hg x hp, h, desc_P d hg y hr]

variable (R)

/-- The cells present `S` as a quotient. -/
lemma isOpen_of_cells {U : Set S} (h : ∀ q, ∃ V : Set Plane, IsOpen V ∧
    ∀ p ∈ unitSq, R.cell q p ∈ U ↔ p ∈ V) : IsOpen U := by
  have := G.finite
  choose V hV hU using h
  rw [← isClosed_compl_iff]
  have : Uᶜ = ⋃ q, R.cell q '' (unitSq \ V q) := by
    ext s
    simp only [mem_compl_iff, mem_iUnion, mem_image]
    constructor
    · intro hs
      obtain ⟨q, p, hp, rfl⟩ := R.surj s
      exact ⟨q, p, ⟨hp, fun h => hs ((hU q p hp).2 h)⟩, rfl⟩
    · rintro ⟨q, p, ⟨hp, hn⟩, rfl⟩ hs
      exact hn ((hU q p hp).1 hs)
  rw [this]
  exact isClosed_iUnion_of_finite fun q =>
    (((isCompact_Icc.prod isCompact_Icc).diff (hV q)).image_of_continuousOn
      ((R.continuousOn q).mono sdiff_subset)).isClosed

lemma continuous_param {T Y : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TopologicalSpace Y] {f : T × S → Y}
    (hf : ∀ q, Continuous fun z : T × Plane => f (z.1, Pc R false (q, false) z.2)) :
    Continuous f := by
  have := G.finite
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have : CompactSpace unitSq := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let m : T × Q × unitSq → T × S := fun z => (z.1, R.cell z.2.1 z.2.2)
  have c0 : Continuous fun z : Q × unitSq => R.cell z.1 z.2 :=
    continuous_prod_of_discrete_left.2 fun q => (R.continuousOn q).domRestrict
  have hm : IsQuotientMap m := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨t, x⟩; obtain ⟨q, p, hp, rfl⟩ := R.surj x; exact ⟨(t, q, ⟨p, hp⟩), rfl⟩)
    (continuous_fst.prodMk (c0.comp continuous_snd))
  rw [hm.continuous_iff]
  have : Continuous fun z : Q × T × unitSq => f (z.2.1, R.cell z.1 z.2.2) :=
    continuous_prod_of_discrete_left.2 fun q =>
      ((hf q).comp (f := fun z : T × unitSq => (z.1, (z.2 : Plane))) (by fun_prop)).congr
        fun z => by simp only [comp, Pc_eq R _ _ z.2.2]; rfl
  exact this.comp (f := fun z : T × Q × unitSq => (z.2.1, z.1, z.2.2)) (by fun_prop)

lemma continuous_of_cells {Y : Type} [TopologicalSpace Y] {f : S → Y}
    (hf : ∀ q, Continuous fun p => f (Pc R false (q, false) p)) : Continuous f :=
  (continuous_param R (T := Unit) (f := fun z => f z.2) fun q => (hf q).comp continuous_snd).comp
    (f := fun s => ((), s)) (by fun_prop)

/-! ### Fibers off the corners -/

/-- Distance of a coordinate to the middle. -/
def mid (t : ℝ) : ℝ := |t - 1 / 2|
@[simp] lemma mid_sub (t : ℝ) : mid (1 - t) = mid t := by
  rw [mid, mid, ← abs_neg]; congr 1; ring
@[simp] lemma mid_zero : mid 0 = 1 / 2 := by norm_num [mid]
@[simp] lemma mid_one : mid 1 = 1 / 2 := by norm_num [mid]
lemma mid_lt {t : ℝ} : mid t < 1 / 2 ↔ t ∈ Ioo (0 : ℝ) 1 := by
  rw [mid, abs_lt, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
lemma mid_le {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : mid t ≤ 1 / 2 := by
  rw [mid, abs_le]; constructor <;> linarith [h.1, h.2]
@[fun_prop] lemma continuous_mid : Continuous mid := by unfold mid; fun_prop

lemma inv_mid (d : Bool) : Inv G fun x p => (fun _ (p : Plane) => (mid p.1, mid p.2)) x (sw d p) :=
  Inv.of d (g := fun _ p => (mid p.1, mid p.2)) (fun _ _ _ => by simp [turnPt])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- Distances of the coordinates to the middles, in the frame of axis `d`. -/
def mids (d : Bool) : S → Plane := desc R fun _ p => (mid (sw d p).1, mid (sw d p).2)

lemma mids_P (d : Bool) (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) :
    mids R d (P R d x p) = (mid p.1, mid p.2) :=
  desc_P d (g := fun _ p => (mid p.1, mid p.2)) (inv_mid d) x hp

lemma continuous_mids (d : Bool) : Continuous (mids R d) :=
  continuous_of_cells R fun q => Continuous.congr (f := fun p => (mid (sw d (clp p)).1,
    mid (sw d (clp p)).2)) (by fun_prop) fun p => by
      exact (desc_pt (R := R) (inv_mid d) (q, false) (clp_mem p)).symm

open Classical in
/-- Push points on the far side to the next cell. -/
def nf (G : HalfGluing A B Q) (d : Bool) (x : Fr Q) (p : Plane) : Fr Q × Plane :=
  if p.1 = 1 then (fwd G d x, (0, p.2)) else (x, p)

lemma nf_one (d : Bool) (x : Fr Q) (y : ℝ) : nf G d x (1, y) = (fwd G d x, (0, y)) := by simp [nf]
lemma nf_of_ne (d : Bool) (x : Fr Q) {p : Plane} (h : p.1 ≠ 1) : nf G d x p = (x, p) := by simp [nf, h]

open Classical in
/-- The class of a point inside an open cylinder along `d`. -/
def cls (G : HalfGluing A B Q) (d : Bool) (x : Fr Q) (p : Plane) : Set (Fr Q × Plane) :=
  if p.2 ∈ Ioo (0 : ℝ) 1 then {nf G d x p, nf G d (halfTurn x) (turnPt p)} else ∅

lemma inv_cls (d : Bool) : Inv G fun x p => cls G d x (sw d p) := by
  refine Inv.of d (g := cls G d) (fun x p _ => ?_) (fun x y _ => ?_) (fun x s _ => ?_)
  · have : (turnPt p).2 ∈ Ioo (0 : ℝ) 1 ↔ p.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨fun h => by simpa [turnPt] using one_sub_mem' h, one_sub_mem'⟩
    simp only [cls, this, halfTurn_halfTurn, turnPt_turnPt]
    rw [pair_comm]
  · have e1 : turnPt ((1 : ℝ), y) = (0, 1 - y) := by simp [turnPt]
    have e2 : turnPt ((0 : ℝ), y) = (1, 1 - y) := by simp [turnPt]
    simp only [cls, e1, e2, nf_one, nf_of_ne d _ (show ((0 : ℝ), y).1 ≠ 1 from zero_ne_one),
      nf_of_ne d _ (show ((0 : ℝ), 1 - y).1 ≠ 1 from zero_ne_one), fwd_turn,
      Equiv.symm_apply_apply]
  · simp [cls]

variable {R}

lemma P_nf (d : Bool) (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) :
    P R d (nf G d x p).1 (nf G d x p).2 = P R d x p := by
  obtain ⟨a, b⟩ := p
  by_cases h : a = 1
  · subst h; rw [nf_one, P_fwd R d x hp.2]
  · rw [nf_of_ne d x h]

/-- Two names of one point inside an open cylinder. -/
lemma nf_eq_of_P_eq (d : Bool) {x y : Fr Q} {p r : Plane} (hp : p ∈ unitSq) (hr : r ∈ unitSq)
    (h2 : p.2 ∈ Ioo (0 : ℝ) 1) (h : P R d x p = P R d y r) :
    r.2 ∈ Ioo (0 : ℝ) 1 ∧ (nf G d y r = nf G d x p ∨ nf G d y r = nf G d (halfTurn x) (turnPt p)) := by
  have e := eq_P d (inv_cls d) hp hr h
  have hr2 : r.2 ∈ Ioo (0 : ℝ) 1 := by
    have := congrArg Prod.snd ((mids_P R d x hp).symm.trans (h ▸ mids_P R d y hr))
    simp only at this
    rw [← mid_lt, ← this, mid_lt]; exact h2
  refine ⟨hr2, ?_⟩
  have : nf G d y r ∈ cls G d y r := by simp [cls, hr2]
  rw [← e] at this
  simpa [cls, h2] using this

lemma nf_of_open (d : Bool) (x : Fr Q) {p : Plane} (hp : p ∈ openSq) : nf G d x p = (x, p) :=
  nf_of_ne d x hp.1.2.ne

lemma nf_cases (d : Bool) (y : Fr Q) (r : Plane) :
    (r.1 ≠ 1 ∧ nf G d y r = (y, r)) ∨ (r.1 = 1 ∧ nf G d y r = (fwd G d y, (0, r.2))) := by
  by_cases h : r.1 = 1
  · exact .inr ⟨h, by simp [nf, h]⟩
  · exact .inl ⟨h, nf_of_ne d y h⟩

/-- Interior points have one name up to turning. -/
lemma eq_of_P_eq_open (d : Bool) {x y : Fr Q} {p r : Plane} (hp : p ∈ openSq) (hr : r ∈ unitSq)
    (h : P R d x p = P R d y r) : (y = x ∧ r = p) ∨ (y = halfTurn x ∧ r = turnPt p) := by
  have hp' : turnPt p ∈ openSq := ⟨one_sub_mem' hp.1, one_sub_mem' hp.2⟩
  obtain ⟨-, e⟩ := nf_eq_of_P_eq d (sq_sub hp) hr hp.2 h
  rw [nf_of_open d x hp, nf_of_open d _ hp'] at e
  rcases nf_cases (G := G) d y r with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at e
  · simpa using e
  · rcases e with e | e <;> simp only [Prod.mk.injEq] at e
    · exact absurd (e.2 ▸ hp.1.1) (lt_irrefl _)
    · exact absurd (e.2 ▸ hp'.1.1) (lt_irrefl _)

end
end Fried.Growth
