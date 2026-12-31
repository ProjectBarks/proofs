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

public import Fried.Stretch.Patch
public import Fried.Final.Tiling

/-! Cutting a finite cover by overlapping flat rectangles into a tiling. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Stretch

open Set Filter Topology Metric
open Fried.Invariance Fried.Final

noncomputable section

/-! ### Gaps of a finite set -/

/-- `u < v` are consecutive elements of `X`. -/
def Gap (X : Set ℝ) (u v : ℝ) : Prop := u ∈ X ∧ v ∈ X ∧ u < v ∧ ∀ t ∈ X, t ≤ u ∨ v ≤ t

lemma exists_gap_le {X : Set ℝ} (hX : X.Finite) {a b t : ℝ} (ha : a ∈ X) (hb : b ∈ X)
    (hat : a ≤ t) (htb : t < b) : ∃ u v, Gap X u v ∧ a ≤ u ∧ u ≤ t ∧ t < v ∧ v ≤ b := by
  obtain ⟨u, ⟨hu, hut⟩, hu'⟩ := exists_max_image {x ∈ X | x ≤ t} id (hX.subset fun _ h => h.1)
    ⟨a, ha, hat⟩
  obtain ⟨v, ⟨hv, htv⟩, hv'⟩ := exists_min_image {x ∈ X | t < x} id (hX.subset fun _ h => h.1)
    ⟨b, hb, htb⟩
  refine ⟨u, v, ⟨hu, hv, hut.trans_lt htv, fun x hx => ?_⟩, hu' a ⟨ha, hat⟩, hut, htv,
    hv' b ⟨hb, htb⟩⟩
  exact (le_or_gt x t).imp (fun h => hu' x ⟨hx, h⟩) fun h => hv' x ⟨hx, h⟩

lemma exists_gap {X : Set ℝ} (hX : X.Finite) {a b t : ℝ} (ha : a ∈ X) (hb : b ∈ X)
    (hab : a < b) (ht : t ∈ Icc a b) : ∃ u v, Gap X u v ∧ a ≤ u ∧ v ≤ b ∧ t ∈ Icc u v := by
  rcases ht.2.lt_or_eq with h | rfl
  · obtain ⟨u, v, g, h1, h2, h3, h4⟩ := exists_gap_le hX ha hb ht.1 h
    exact ⟨u, v, g, h1, h4, h2, h3.le⟩
  · obtain ⟨u, ⟨hu, hut⟩, hu'⟩ := exists_max_image {x ∈ X | x < t} id (hX.subset fun _ h => h.1)
      ⟨a, ha, hab⟩
    refine ⟨u, t, ⟨hu, hb, hut, fun x hx => (lt_or_ge x t).imp_left fun h => hu' x ⟨hx, h⟩⟩,
      hu' a ⟨ha, hab⟩, le_rfl, hut.le, le_rfl⟩

lemma Gap.eq {X : Set ℝ} {u v u' v' t : ℝ} (h : Gap X u v) (h' : Gap X u' v')
    (ht : t ∈ Ioo u v) (ht' : t ∈ Icc u' v') : u = u' ∧ v = v' := by
  obtain ⟨hu, hv, -, hg⟩ := h
  obtain ⟨hu', hv', hlt, hg'⟩ := h'
  have e1 : u = u' := by
    rcases hg u' hu' with a | a
    · rcases hg' u hu with b | b
      · exact le_antisymm b a
      · linarith [ht.1, ht'.2]
    · linarith [ht.2, ht'.1]
  subst e1
  refine ⟨rfl, ?_⟩
  rcases hg v' hv' with a | a
  · linarith
  rcases hg' v hv with b | b
  · linarith [ht.1, ht.2]
  exact le_antisymm a b

/-- An interval whose endpoints avoid the interior of a gap contains the gap or misses its
interior. -/
lemma Gap.sub {X : Set ℝ} {u v a b t : ℝ} (h : Gap X u v) (ha : a ∈ X) (hb : b ∈ X)
    (ht : t ∈ Ioo u v) (ht' : t ∈ Icc a b) : a ≤ u ∧ v ≤ b :=
  ⟨(h.2.2.2 a ha).resolve_right (by linarith [ht.2, ht'.1]),
    (h.2.2.2 b hb).resolve_left (by linarith [ht.1, ht'.2])⟩

/-! ### Families of patches -/

variable {S : Surface}

/-- A finite cover of the surface by overlapping embedded flat rectangles. Patches with
`cut i` are subdivided along the sides of the patches meeting them; `B i j` is the trace of
patch `j` in the coordinates of patch `i`. Earlier patches win. -/
structure Fam (F : FlatStructure S) (ι : Type) where
  fin : Finite ι
  g : ι → Plane → S
  A : ι → Box
  pos : ∀ i, (A i).Pos
  cont : ∀ i, ContinuousOn (g i) (A i).cl
  inj : ∀ i, InjOn (g i) (A i).cl
  flat : ∀ i, ∀ p ∈ (A i).cl, g i p ∉ F.sing → FlatAt F (g i) p
  cover : ∀ x, ∃ i, x ∈ g i '' (A i).cl
  cut : ι → Prop
  rank : ι → ℕ
  rank_cut : ∀ i j, i ≠ j → cut i → rank i ≠ rank j
  rank_lt : ∀ i j, ¬ cut i → cut j → rank i < rank j
  isOpen : ∀ i, IsOpen (g i '' (A i).op)
  B : ι → ι → Box
  trace : ∀ i j, cut i → i ≠ j → ∀ p ∈ (A i).cl, g i p ∈ g j '' (A j).cl ↔ p ∈ (B i j).cl
  reg : ∀ i, cut i → ∀ p ∈ (A i).cl, g i p ∉ F.sing
  corner : ∀ i, ∀ p ∈ (A i).cl, g i p ∈ F.sing →
    (p.1 = (A i).x0 ∨ p.1 = (A i).x1) ∧ (p.2 = (A i).y0 ∨ p.2 = (A i).y1)
  disj : ∀ i j, ¬ cut i → ¬ cut j → ∀ p ∈ (A i).op, ∀ q ∈ (A j).cl, g i p = g j q → i = j
  three : ∀ s ∈ F.sing, ∃ i j k, ¬ cut i ∧ ¬ cut j ∧ ¬ cut k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    s ∈ g i '' (A i).cl ∧ s ∈ g j '' (A j).cl ∧ s ∈ g k '' (A k).cl

namespace Fam
variable {F : FlatStructure S} {ι : Type} (P : Fam F ι)


/-- Image of a patch. -/
def img (i : ι) : Set S := P.g i '' (P.A i).cl

/-- Horizontal cuts. -/
def X (i : ι) : Set ℝ := {(P.A i).x0, (P.A i).x1} ∪
  ((fun j => (P.B i j).x0) '' {j | j ≠ i} ∪ (fun j => (P.B i j).x1) '' {j | j ≠ i})

/-- Vertical cuts. -/
def Y (i : ι) : Set ℝ := {(P.A i).y0, (P.A i).y1} ∪
  ((fun j => (P.B i j).y0) '' {j | j ≠ i} ∪ (fun j => (P.B i j).y1) '' {j | j ≠ i})

lemma finite_X (i : ι) : (P.X i).Finite :=
  have := P.fin
  (toFinite _).union (((toFinite _).image _).union ((toFinite _).image _))
lemma finite_Y (i : ι) : (P.Y i).Finite :=
  have := P.fin
  (toFinite _).union (((toFinite _).image _).union ((toFinite _).image _))

/-- `C` lies inside the box of patch `i`. -/
def Inside (i : ι) (C : Box) : Prop :=
  (P.A i).x0 ≤ C.x0 ∧ C.x1 ≤ (P.A i).x1 ∧ (P.A i).y0 ≤ C.y0 ∧ C.y1 ≤ (P.A i).y1

lemma Inside.sub {P : Fam F ι} {i : ι} {C : Box} (h : P.Inside i C) : C.cl ⊆ (P.A i).cl :=
  fun _ hp => by
    rw [Box.mem_cl] at hp ⊢
    obtain ⟨a, b, c, d⟩ := h
    exact ⟨a.trans hp.1, hp.2.1.trans b, c.trans hp.2.2.1, hp.2.2.2.trans d⟩

/-- `C` is a cell of the grid on patch `i`. -/
def Cell (i : ι) (C : Box) : Prop := Gap (P.X i) C.x0 C.x1 ∧ Gap (P.Y i) C.y0 C.y1 ∧ P.Inside i C

/-- The tiles. -/
def Keep (i : ι) (C : Box) : Prop :=
  (¬ P.cut i ∧ C = P.A i) ∨
    (P.cut i ∧ P.Cell i C ∧ ∀ j, P.rank j < P.rank i → C.mid ∉ (P.B i j).cl)

variable {P}

lemma ne_of_rank {i j : ι} (h : P.rank j < P.rank i) : i ≠ j := by rintro rfl; exact lt_irrefl _ h

lemma Cell.pos {i : ι} {C : Box} (h : P.Cell i C) : C.Pos := ⟨h.1.2.2.1, h.2.1.2.2.1⟩

lemma Keep.pos {i : ι} {C : Box} (h : P.Keep i C) : C.Pos := by
  rcases h with ⟨-, rfl⟩ | ⟨-, h, -⟩
  exacts [P.pos i, h.pos]

lemma Keep.sub {i : ι} {C : Box} (h : P.Keep i C) : C.cl ⊆ (P.A i).cl := by
  rcases h with ⟨-, rfl⟩ | ⟨-, h, -⟩
  exacts [subset_rfl, h.2.2.sub]

lemma Cell.sub_B {i j : ι} {C : Box} (h : P.Cell i C) (hij : i ≠ j) {p : Plane} (hp : p ∈ C.op)
    (hB : p ∈ (P.B i j).cl) : C.cl ⊆ (P.B i j).cl := by
  rw [Box.mem_op] at hp; rw [Box.mem_cl] at hB
  obtain ⟨a, b⟩ := h.1.sub (Or.inr (Or.inl ⟨j, hij.symm, rfl⟩))
    (Or.inr (Or.inr ⟨j, hij.symm, rfl⟩)) ⟨hp.1, hp.2.1⟩ ⟨hB.1, hB.2.1⟩
  obtain ⟨c, d⟩ := h.2.1.sub (Or.inr (Or.inl ⟨j, hij.symm, rfl⟩))
    (Or.inr (Or.inr ⟨j, hij.symm, rfl⟩)) hp.2.2 hB.2.2
  intro q hq
  rw [Box.mem_cl] at hq ⊢
  exact ⟨a.trans hq.1, hq.2.1.trans b, c.trans hq.2.2.1, hq.2.2.2.trans d⟩

variable (P)

lemma exists_cell {i : ι} {p : Plane} (hp : p ∈ (P.A i).cl) : ∃ C, P.Cell i C ∧ p ∈ C.cl := by
  obtain ⟨u, v, gx, a, b, c⟩ := exists_gap (P.finite_X i) (Or.inl (Or.inl rfl))
    (Or.inl (Or.inr rfl)) (P.pos i).1 hp.1
  obtain ⟨u', v', gy, a', b', c'⟩ := exists_gap (P.finite_Y i) (Or.inl (Or.inl rfl))
    (Or.inl (Or.inr rfl)) (P.pos i).2 hp.2
  exact ⟨⟨u, v, u', v'⟩, ⟨gx, gy, a, b, a', b'⟩, c, c'⟩

lemma exists_keep (x : S) : ∃ i C, P.Keep i C ∧ x ∈ P.g i '' C.cl := by
  classical
  have hex : ∃ n, ∃ i, P.rank i = n ∧ x ∈ P.img i := by
    obtain ⟨i, hi⟩ := P.cover x; exact ⟨_, i, rfl, hi⟩
  obtain ⟨i, hi, p, hp, rfl⟩ := Nat.find_spec hex
  by_cases hc : P.cut i
  · obtain ⟨C, hC, hpC⟩ := P.exists_cell hp
    refine ⟨i, C, Or.inr ⟨hc, hC, fun j hj hm => ?_⟩, p, hpC, rfl⟩
    have := (P.trace i j hc (ne_of_rank hj) p hp).2 (hC.sub_B (ne_of_rank hj) (Box.mid_mem hC.pos) hm hpC)
    exact Nat.find_min hex (hi ▸ hj) ⟨j, rfl, this⟩
  · exact ⟨i, _, Or.inl ⟨hc, rfl⟩, p, hp, rfl⟩

variable {P}

/-- The interior of a kept cell misses the earlier patches. -/
lemma Keep.notMem {i j : ι} {C : Box} (h : P.Keep i C) (hj : P.rank j < P.rank i) {p : Plane}
    (hp : p ∈ C.op) : P.g i p ∉ P.img j := by
  rcases h with ⟨hc, rfl⟩ | ⟨hc, hC, hk⟩
  · rintro ⟨q, hq, e⟩
    by_cases hcj : P.cut j
    · exact absurd (P.rank_lt i j hc hcj) (lt_asymm hj)
    · exact ne_of_rank hj (P.disj i j hc hcj p hp q hq e.symm)
  intro hm
  have hB := (P.trace i j hc (ne_of_rank hj) p (hC.2.2.sub (C.op_sub hp))).1 hm
  exact hk j hj (hC.sub_B (ne_of_rank hj) hp hB (C.op_sub (Box.mid_mem hC.pos)))

lemma Inside.op_sub {i : ι} {C : Box} (h : P.Inside i C) : C.op ⊆ (P.A i).op := fun _ hp => by
  rw [Box.mem_op] at hp ⊢
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨a.trans_lt hp.1, hp.2.1.trans_le b, c.trans_lt hp.2.2.1, hp.2.2.2.trans_le d⟩

lemma Keep.op_sub {i : ι} {C : Box} (h : P.Keep i C) : C.op ⊆ (P.A i).op := by
  rcases h with ⟨-, rfl⟩ | ⟨-, h, -⟩
  exacts [subset_rfl, h.2.2.op_sub]

lemma keep_disj {i j : ι} {C C' : Box} (h : P.Keep i C) (h' : P.Keep j C') {p q : Plane}
    (hp : p ∈ C.op) (hq : q ∈ C'.cl) (e : P.g i p = P.g j q) : i = j ∧ C = C' := by
  by_cases hij : i = j
  · subst hij
    obtain rfl := P.inj i (h.sub (C.op_sub hp)) (h'.sub hq) e
    refine ⟨rfl, ?_⟩
    rcases h with ⟨hc, rfl⟩ | ⟨hc, hC, -⟩ <;> rcases h' with ⟨hc', rfl⟩ | ⟨hc', hC', -⟩
    · rfl
    · exact absurd hc' hc
    · exact absurd hc hc'
    obtain ⟨a, b⟩ := hC.1.eq hC'.1 hp.1 hq.1
    obtain ⟨c, d⟩ := hC.2.1.eq hC'.2.1 hp.2 hq.2
    cases C; cases C'; simp_all
  exfalso
  by_cases hc : P.cut i ∨ P.cut j
  · have hne : P.rank i ≠ P.rank j := by
      rcases hc with hc | hc
      exacts [P.rank_cut i j hij hc, (P.rank_cut j i (Ne.symm hij) hc).symm]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- some interior point of `C'` lies over the interior of patch `i`
      have hcl : q ∈ closure C'.op := by rwa [Box.closure_op h'.pos]
      have hev : ∀ᶠ r in 𝓝[C'.cl] q, P.g j r ∈ P.g i '' (P.A i).op :=
        ((P.cont j).mono h'.sub q hq).eventually
          ((P.isOpen i).mem_nhds (show P.g j q ∈ _ from ⟨p, h.op_sub hp, e⟩))
      have := mem_closure_iff_nhdsWithin_neBot.1 hcl
      obtain ⟨r, hr, hr'⟩ := ((hev.filter_mono (nhdsWithin_mono _ C'.op_sub)).and
        self_mem_nhdsWithin).exists
      exact h'.notMem hlt hr' (image_mono (P.A i).op_sub hr)
    · exact h.notMem hlt hp ⟨q, h'.sub hq, e.symm⟩
  · rw [not_or] at hc
    exact hij (P.disj i j hc.1 hc.2 p (h.op_sub hp) q (h'.sub hq) e)

lemma finite_keep (i : ι) : {C | P.Keep i C}.Finite := by
  let f : ℝ × ℝ × ℝ × ℝ → Box := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  refine ((finite_singleton (P.A i)).union (((P.finite_X i).prod ((P.finite_X i).prod
    ((P.finite_Y i).prod (P.finite_Y i)))).image f)).subset ?_
  rintro C (⟨-, rfl⟩ | ⟨-, hC, -⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨(C.x0, C.x1, C.y0, C.y1), ⟨hC.1.1, hC.1.2.1, hC.2.1.1, hC.2.1.2.1⟩, rfl⟩

end Fam

/-! ### Exporting a tiling -/

/-- Lower left corner. -/
def Box.lo (C : Box) : Plane := (C.x0, C.y0)

/-- Side lengths. -/
def Box.sz (C : Box) : Plane := (C.x1 - C.x0, C.y1 - C.y0)

/-- The translation taking `rect C.sz` to `C`. -/
def Box.sh (C : Box) : Mot := ⟨false, C.lo⟩

lemma Box.sh_ap (C : Box) (p : Plane) : C.sh.ap p = (p.1 + C.x0, p.2 + C.y0) := by
  ext <;> simp [Box.sh, Box.lo, Mot.ap]

lemma Box.mem_rect (C : Box) (p : Plane) : C.sh.ap p ∈ C.cl ↔ p ∈ rect C.sz := by
  rw [Box.sh_ap, Box.mem_cl]
  change _ ↔ (0 ≤ p.1 ∧ p.1 ≤ C.x1 - C.x0) ∧ (0 ≤ p.2 ∧ p.2 ≤ C.y1 - C.y0)
  simp only
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma Box.mem_orect (C : Box) (p : Plane) : C.sh.ap p ∈ C.op ↔ p ∈ orect C.sz := by
  rw [Box.sh_ap, Box.mem_op]
  change _ ↔ (0 < p.1 ∧ p.1 < C.x1 - C.x0) ∧ (0 < p.2 ∧ p.2 < C.y1 - C.y0)
  simp only
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma Box.image_rect {X : Type} (C : Box) (g : Plane → X) :
    (fun p => g (C.sh.ap p)) '' rect C.sz = g '' C.cl := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, (C.mem_rect p).2 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨C.sh.inv.ap q, (C.mem_rect _).1 (by rwa [Mot.ap_inv]), by simp⟩

namespace Fam
variable {F : FlatStructure S} {ι : Type} (P : Fam F ι)

/-- The index type of the tiles. -/
def Idx : Type := {t : ι × Box // P.Keep t.1 t.2}

/-- The tiling cut out of the family. -/
def tiling : Tiling F P.Idx where
  finite := by
    have := P.fin
    have : {t : ι × Box | P.Keep t.1 t.2}.Finite := by
      refine (finite_iUnion fun i => (finite_keep (P := P) i).image (Prod.mk i)).subset ?_
      rintro ⟨i, C⟩ h; exact mem_iUnion.2 ⟨i, C, h, rfl⟩
    exact this.to_subtype
  sz t := t.1.2.sz
  pos t := ⟨sub_pos.2 t.2.pos.1, sub_pos.2 t.2.pos.2⟩
  g t p := P.g t.1.1 (t.1.2.sh.ap p)
  cont t := (P.cont _).comp t.1.2.sh.continuous_ap.continuousOn fun p hp =>
    t.2.sub ((t.1.2.mem_rect p).2 hp)
  inj t p hp q hq e := t.1.2.sh.inj (P.inj _ (t.2.sub ((t.1.2.mem_rect p).2 hp))
    (t.2.sub ((t.1.2.mem_rect q).2 hq)) e)
  cover x := by
    obtain ⟨i, C, hC, hx⟩ := P.exists_keep x
    rw [← C.image_rect] at hx
    exact ⟨⟨(i, C), hC⟩, hx⟩
  disj t t' p hp q hq e := by
    obtain ⟨⟨i, C⟩, h⟩ := t; obtain ⟨⟨j, C'⟩, h'⟩ := t'
    obtain ⟨rfl, rfl⟩ := keep_disj h h' ((C.mem_orect p).2 hp) ((C'.mem_rect q).2 hq) e
    rfl
  sing t p hp hs := by
    have hp' := t.2.sub ((t.1.2.mem_rect p).2 hp)
    obtain ⟨⟨i, C⟩, h⟩ := t
    dsimp only at *
    rcases h with ⟨-, e⟩ | ⟨hc, -⟩
    · have := P.corner i _ hp' hs
      change C = P.A i at e
      rw [← e] at this
      simp only [Box.sh_ap] at this
      unfold Final.IsCorner; simp only [Box.sz]
      refine ⟨this.1.imp (fun e => by linarith) fun e => by linarith,
        this.2.imp (fun e => by linarith) fun e => by linarith⟩
    · exact absurd hs (P.reg i hc _ hp')
  flat t p hp hs := by
    obtain ⟨c, hc, m, hm⟩ := (P.flat _ _ (t.2.sub ((t.1.2.mem_rect p).2 hp)) hs).comp t.1.2.sh rfl
    refine ⟨c, hc, hm.self_of_nhds.1, sgn m.b, m.c, ?_,
      (hm.filter_mono nhdsWithin_le_nhds).mono fun q hq => hq.2⟩
    cases m.b <;> simp
  three s hs := by
    obtain ⟨i, j, k, hi, hj, hk, a, b, c, a', b', c'⟩ := P.three s hs
    have mem : ∀ i, s ∈ P.g i '' (P.A i).cl →
        s ∈ (fun p => P.g i ((P.A i).sh.ap p)) '' rect (P.A i).sz := fun i h => by
      rwa [Box.image_rect]
    exact ⟨⟨(i, P.A i), Or.inl ⟨hi, rfl⟩⟩, ⟨(j, P.A j), Or.inl ⟨hj, rfl⟩⟩,
      ⟨(k, P.A k), Or.inl ⟨hk, rfl⟩⟩, fun e => a (congrArg (fun t : P.Idx => t.1.1) e),
      fun e => b (congrArg (fun t : P.Idx => t.1.1) e),
      fun e => c (congrArg (fun t : P.Idx => t.1.1) e), mem i a', mem j b', mem k c'⟩

end Fam
end
end Fried.Stretch
