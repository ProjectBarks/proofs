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

public import Fried.Final.Patch
public import Fried.Final.IntSol

/-! A system of rectangles glued along pieces of their sides, and the grid of unit cells
obtained from it by giving every piece a positive integer weight. Axes are those of the
resulting gluing. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Final

open Function Finset Fried.Growth

noncomputable section

open Classical

/-- A side of tile `σ.1`: leaving through it moves along axis `σ.2.1`, forward if `σ.2.2`. -/
abbrev Side (ι : Type) := ι × Bool × Bool

/-- Rectangles glued in pairs along pieces of their sides. -/
structure Seams (ι E : Type) [Fintype E] where
  len : ι → Bool → ℝ
  len_pos : ∀ i d, 0 < len i d
  side : E → Side ι
  lo : E → ℝ
  hi : E → ℝ
  lt : ∀ e, lo e < hi e
  sep : ∀ e e', side e = side e' → e ≠ e' → hi e ≤ lo e' ∨ hi e' ≤ lo e
  sum : ∀ σ : Side ι, ∑ e with side e = σ, (hi e - lo e) = len σ.1 (!σ.2.1)
  mt : E → E
  mt_mt : ∀ e, mt (mt e) = e
  mt_ax : ∀ e, (side (mt e)).2.1 = (side e).2.1
  mt_ne : ∀ e, (side (mt e)).1 ≠ (side e).1
  fl : E → Bool
  fl_mt : ∀ e, fl (mt e) = fl e
  mt_len : ∀ e, hi (mt e) - lo (mt e) = hi e - lo e
  mt_hi : ∀ e, (side (mt e)).2.2 = xor (!(side e).2.2) (fl e)
  conn : ∀ i j : ι, Relation.EqvGen (fun i j => ∃ e, (side e).1 = i ∧ (side (mt e)).1 = j) i j
  nonempty : Nonempty ι

namespace Seams
variable {ι E : Type} [Fintype E] (Z : Seams ι E)

/-- The pieces on side `σ`. -/
def pcs (σ : Side ι) : Finset E := univ.filter fun e => Z.side e = σ

@[simp] lemma mem_pcs {σ : Side ι} {e : E} : e ∈ Z.pcs σ ↔ Z.side e = σ := by simp [pcs]

lemma pcs_nonempty (σ : Side ι) : (Z.pcs σ).Nonempty := by
  rw [← nonempty_iff_ne_empty.symm]
  intro h
  have := Z.sum σ
  rw [← pcs, h, sum_empty] at this
  exact (Z.len_pos _ _).ne this

/-- `t` is an extreme end of the side: no piece lies beyond the end `t` of `e`. -/
def Ext (e : E) (t : Bool) : Prop :=
  ∀ e', Z.side e' = Z.side e → if t then Z.lo e' ≤ Z.lo e else Z.lo e ≤ Z.lo e'

/-- The end `t` of `e` (across axis `false`) and the end `t'` of `f` (across axis `true`) are
the same corner of one tile. -/
def Meet (e : E) (t : Bool) (f : E) (t' : Bool) : Prop :=
  (Z.side e).1 = (Z.side f).1 ∧ (Z.side e).2.1 = false ∧ (Z.side f).2.1 = true ∧
    (Z.side f).2.2 = t ∧ (Z.side e).2.2 = t' ∧ Z.Ext e t ∧ Z.Ext f t'

/-- No corner is shared by two tiles along both of its sides. -/
def NoBigon : Prop :=
  ∀ e t f t', Z.Meet e t f t' → ¬ Z.Meet (Z.mt e) (xor t (Z.fl e)) (Z.mt f) (xor t' (Z.fl f))

lemma lo_inj {e e' : E} (h : Z.side e = Z.side e') (h' : Z.lo e = Z.lo e') : e = e' := by
  by_contra hne
  have := Z.lt e; have := Z.lt e'
  rcases Z.sep e e' h hne with h1 | h1 <;> linarith

/-! ### Weights -/

/-- Coefficient of `e` in the balance of tile `i` across axis `d`. -/
def coef (i : ι) (d : Bool) (e : E) : ℤ :=
  if (Z.side e).1 = i ∧ (Z.side e).2.1 = d then (if (Z.side e).2.2 then 1 else -1) else 0

lemma sum_coef {R : Type} [CommRing R] (v : E → R) (i : ι) (d : Bool) :
    ∑ e, (Z.coef i d e : R) * v e = ∑ e ∈ Z.pcs (i, d, true), v e - ∑ e ∈ Z.pcs (i, d, false), v e := by
  rw [pcs, pcs, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold coef
  rcases Z.side e with ⟨j, d', s⟩
  by_cases h : j = i <;> by_cases h' : d' = d <;> cases s <;> simp [h, h']

lemma exists_wt [Fintype ι] : ∃ w : E → ℕ, (∀ e, 0 < w e) ∧ (∀ e, w (Z.mt e) = w e) ∧
    ∀ i d, ∑ e ∈ Z.pcs (i, d, true), w e = ∑ e ∈ Z.pcs (i, d, false), w e := by
  let M : E ⊕ (ι × Bool) → E → ℤ := fun r e => match r with
    | .inl e' => (if e = e' then 1 else 0) - (if e = Z.mt e' then 1 else 0)
    | .inr (i, d) => Z.coef i d e
  have hM : ∀ {R : Type} [CommRing R] (v : E → R) (e' : E),
      ∑ e, (M (.inl e') e : R) * v e = v e' - v (Z.mt e') := fun v e' => by
    simp [M, sub_mul, sum_sub_distrib]
  obtain ⟨w, hw, h⟩ := exists_pos_nat_sol M (fun e => Z.hi e - Z.lo e)
    (fun e => sub_pos.2 (Z.lt e)) fun r => by
      rcases r with e' | ⟨i, d⟩
      · rw [hM, Z.mt_len, sub_self]
      · change ∑ e, (Z.coef i d e : ℝ) * _ = 0
        rw [sum_coef, pcs, pcs, Z.sum, Z.sum, sub_self]
  refine ⟨w, hw, fun e => ?_, fun i d => ?_⟩
  · have := hM (fun e => (w e : ℤ)) e
    simp only [Int.cast_id] at this
    have h3 := h (.inl e)
    rw [this] at h3
    omega
  · have := h (.inr (i, d))
    change ∑ e, Z.coef i d e * (w e : ℤ) = 0 at this
    have h3 := Z.sum_coef (fun e => (w e : ℤ)) i d
    simp only [Int.cast_id] at h3
    rw [h3, sub_eq_zero] at this
    exact_mod_cast this

end Seams

variable {ι E : Type} [Fintype E]

/-- Balanced positive integer weights on the pieces. -/
structure Wt (Z : Seams ι E) where
  w : E → ℕ
  pos : ∀ e, 0 < w e
  mt : ∀ e, w (Z.mt e) = w e
  bal : ∀ i d, ∑ e ∈ Z.pcs (i, d, true), w e = ∑ e ∈ Z.pcs (i, d, false), w e

lemma Seams.nonempty_wt [Fintype ι] (Z : Seams ι E) : Nonempty (Wt Z) :=
  let ⟨w, a, b, c⟩ := Z.exists_wt; ⟨⟨w, a, b, c⟩⟩

/-- Coordinate `d` of a pair. -/
def co {α : Type} (d : Bool) (p : α × α) : α := if d then p.2 else p.1
/-- The pair with coordinate `a` along `d` and `b` across. -/
def mk2 {α : Type} (d : Bool) (a b : α) : α × α := if d then (b, a) else (a, b)
@[simp] lemma co_mk2 {α : Type} (d : Bool) (a b : α) : co d (mk2 d a b) = a := by cases d <;> rfl
@[simp] lemma co_mk2' {α : Type} (d : Bool) (a b : α) : co (!d) (mk2 d a b) = b := by
  cases d <;> rfl
@[simp] lemma co_mk2_f {α : Type} (a b : α) : co false (mk2 true a b) = b := rfl
@[simp] lemma mk2_co {α : Type} (d : Bool) (p : α × α) : mk2 d (co d p) (co (!d) p) = p := by
  cases d <;> rfl
lemma mk2_swap {α : Type} (d : Bool) (a b : α) : mk2 (!d) b a = mk2 d a b := by cases d <;> rfl
lemma ext2 {α : Type} (d : Bool) {p q : α × α} (h : co d p = co d q) (h' : co (!d) p = co (!d) q) :
    p = q := by rw [← mk2_co d p, h, h', mk2_co]

/-- A raw cell. -/
abbrev RC (ι : Type) := ι × ℕ × ℕ

namespace Wt
variable {Z : Seams ι E} (W : Wt Z)

/-- Total weight of a side. -/
def tot (σ : Side ι) : ℕ := ∑ e ∈ Z.pcs σ, W.w e

/-- Number of cells of tile `i` along axis `d`. -/
def n (i : ι) (d : Bool) : ℕ := W.tot (i, !d, false)

lemma tot_eq (i : ι) (d s : Bool) : W.tot (i, d, s) = W.n i (!d) := by
  cases s
  · simp [n]
  · simpa [n, tot] using W.bal i d

lemma n_pos (i : ι) (d : Bool) : 0 < W.n i d :=
  sum_pos (fun e _ => W.pos e) (Z.pcs_nonempty _)

/-- Offset of piece `e` along its side. -/
def off (e : E) : ℕ := ∑ e' ∈ (Z.pcs (Z.side e)).filter fun e' => Z.lo e' < Z.lo e, W.w e'

lemma off_add_le {e e' : E} (h : Z.side e = Z.side e') (hl : Z.lo e < Z.lo e') :
    W.off e + W.w e ≤ W.off e' := by
  rw [off, add_comm, ← sum_insert (by simp)]
  refine sum_le_sum_of_subset fun f hf => ?_
  simp only [mem_insert, mem_filter, Seams.mem_pcs] at hf ⊢
  rcases hf with rfl | ⟨h1, h2⟩
  exacts [⟨h, hl⟩, ⟨h1.trans h, h2.trans hl⟩]

lemma off_add_le_tot (e : E) : W.off e + W.w e ≤ W.tot (Z.side e) := by
  rw [off, add_comm, ← sum_insert (by simp)]
  refine sum_le_sum_of_subset fun f hf => ?_
  simp only [mem_insert, mem_filter, Seams.mem_pcs] at hf ⊢
  rcases hf with rfl | ⟨h1, -⟩
  exacts [rfl, h1]

lemma off_add_le_n (e : E) : W.off e + W.w e ≤ W.n (Z.side e).1 (!(Z.side e).2.1) := by
  rw [← W.tot_eq _ _ (Z.side e).2.2]; exact W.off_add_le_tot e

lemma off_eq_zero {e : E} : W.off e = 0 ↔ Z.Ext e false := by
  constructor
  · intro h e' he
    by_contra hl
    have := W.off_add_le he (not_le.1 hl)
    have := W.pos e'
    omega
  · intro h
    exact sum_eq_zero fun e' he' => by
      simp only [mem_filter, Seams.mem_pcs] at he'
      exact absurd (h e' he'.1) (not_le.2 he'.2)

lemma off_add_eq {e : E} : W.off e + W.w e = W.tot (Z.side e) ↔ Z.Ext e true := by
  constructor
  · intro h e' he
    by_contra hl
    have := W.off_add_le he.symm (not_le.1 hl)
    have := W.off_add_le_tot e'
    have := W.pos e'
    rw [he] at *
    omega
  · intro h
    rw [off, tot, add_comm, ← sum_insert (by simp)]
    congr 1
    ext f
    simp only [mem_insert, mem_filter, Seams.mem_pcs]
    refine ⟨fun hf => hf.elim (fun e' => e' ▸ rfl) And.left, fun hf => ?_⟩
    rcases (h f hf).eq_or_lt with e' | e'
    · exact .inl (Z.lo_inj hf e')
    · exact .inr ⟨hf, e'⟩

/-- The grid index `k` along the side lies in `e`. -/
def In (e : E) (k : ℕ) : Prop := W.off e ≤ k ∧ k < W.off e + W.w e

lemma in_unique {e e' : E} {k : ℕ} (h : Z.side e = Z.side e') (h1 : W.In e k) (h2 : W.In e' k) :
    e = e' := by
  unfold In at *
  rcases lt_trichotomy (Z.lo e) (Z.lo e') with hl | hl | hl
  · have := W.off_add_le h hl; omega
  · exact Z.lo_inj h hl
  · have := W.off_add_le h.symm hl; omega

lemma exists_in {σ : Side ι} {k : ℕ} (hk : k < W.tot σ) : ∃ e, Z.side e = σ ∧ W.In e k := by
  have hne : ((Z.pcs σ).filter fun e => W.off e ≤ k).Nonempty := by
    obtain ⟨e, he, hmin⟩ := exists_min_image _ Z.lo (Z.pcs_nonempty σ)
    refine ⟨e, mem_filter.2 ⟨he, ?_⟩⟩
    rw [W.off_eq_zero.2 fun e' h => hmin e' (by rw [Z.mem_pcs, h]; exact Z.mem_pcs.1 he)]; exact Nat.zero_le _
  obtain ⟨e, he, hmax⟩ := exists_max_image _ Z.lo hne
  obtain ⟨he, hle⟩ := mem_filter.1 he
  rw [Seams.mem_pcs] at he
  refine ⟨e, he, hle, ?_⟩
  by_contra hc
  rw [not_lt] at hc
  have hne' : ((Z.pcs σ).filter fun f => Z.lo e < Z.lo f).Nonempty := by
    by_contra h0
    have : W.off e + W.w e = W.tot (Z.side e) := W.off_add_eq.2 fun f hf =>
      not_lt.1 fun hl => h0 ⟨f, mem_filter.2 ⟨(Z.mem_pcs).2 (hf.trans he), hl⟩⟩
    rw [he] at this; omega
  obtain ⟨f, hf, hmin⟩ := exists_min_image _ Z.lo hne'
  obtain ⟨hf, hlt⟩ := mem_filter.1 hf
  rw [Seams.mem_pcs] at hf
  have : W.off f = W.off e + W.w e := by
    rw [off, off, add_comm, ← sum_insert (by simp)]
    congr 1
    ext g
    simp only [mem_insert, mem_filter, Seams.mem_pcs, he, hf]
    constructor
    · rintro ⟨hg, hgl⟩
      rcases lt_trichotomy (Z.lo g) (Z.lo e) with h | h | h
      · exact .inr ⟨hg, h⟩
      · exact .inl (Z.lo_inj (hg.trans he.symm) h)
      · exact absurd (hmin g (mem_filter.2 ⟨(Z.mem_pcs).2 hg, h⟩)) (not_le.2 hgl)
    · rintro (rfl | ⟨hg, hgl⟩)
      exacts [⟨he, hlt⟩, ⟨hg, hgl.trans hlt⟩]
  have := hmax f (mem_filter.2 ⟨(Z.mem_pcs).2 hf, by omega⟩)
  linarith

/-- The piece of side `σ` containing grid index `k`. -/
def at' (σ : Side ι) (k : ℕ) : E :=
  if h : ∃ e, Z.side e = σ ∧ W.In e k then h.choose else (Z.pcs_nonempty σ).choose

lemma at'_spec {σ : Side ι} {k : ℕ} (hk : k < W.tot σ) :
    Z.side (W.at' σ k) = σ ∧ W.In (W.at' σ k) k := by
  rw [at', dite_eq_left (W.exists_in hk)]; exact (W.exists_in hk).choose_spec

lemma at'_eq {e : E} {k : ℕ} (h : W.In e k) : W.at' (Z.side e) k = e := by
  have := W.at'_spec (σ := Z.side e) (k := k) (h.2.trans_le (W.off_add_le_tot e))
  exact W.in_unique this.1 this.2 h

/-- The cell index across `e` matching index `k`. -/
def cross (e : E) (k : ℕ) : ℕ :=
  W.off (Z.mt e) + if Z.fl e then W.w e - 1 - (k - W.off e) else k - W.off e

/-- The vertex index across `e` matching vertex index `k`. -/
def crossV (e : E) (k : ℕ) : ℕ :=
  W.off (Z.mt e) + if Z.fl e then W.w e - (k - W.off e) else k - W.off e

lemma in_cross {e : E} {k : ℕ} (h : W.In e k) : W.In (Z.mt e) (W.cross e k) := by
  unfold In cross at *; rw [W.mt]; split_ifs <;> omega

lemma cross_cross {e : E} {k : ℕ} (h : W.In e k) : W.cross (Z.mt e) (W.cross e k) = k := by
  unfold In cross at *; rw [W.mt, Z.mt_mt, Z.fl_mt]; split_ifs <;> omega

/-! ### Steps -/

/-- `c` is a cell of the grid. -/
def Ok (c : RC ι) : Prop := c.2.1 < W.n c.1 false ∧ c.2.2 < W.n c.1 true

lemma ok_mk2 (i : ι) (d : Bool) (a b : ℕ) :
    W.Ok (i, mk2 d a b) ↔ a < W.n i d ∧ b < W.n i (!d) := by
  cases d; exacts [Iff.rfl, and_comm]

lemma ok_co {c : RC ι} (h : W.Ok c) (d : Bool) : co d c.2 < W.n c.1 d := by
  cases d; exacts [h.1, h.2]

/-- The index next to the side `s`. -/
def near (i : ι) (d s : Bool) : ℕ := if s then W.n i d - 1 else 0

lemma near_lt (i : ι) (d s : Bool) : W.near i d s < W.n i d := by
  have := W.n_pos i d; unfold near; split_ifs <;> omega

/-- One step forward along `d`. -/
def stp (d : Bool) (x : Fr (RC ι)) : Fr (RC ι) :=
  let i := x.1.1
  let a := co d x.1.2
  let b := co (!d) x.1.2
  if a = W.near i d (!x.2) then
    let e := W.at' (i, d, !x.2) b
    (((Z.side (Z.mt e)).1, mk2 d (W.near (Z.side (Z.mt e)).1 d (Z.side (Z.mt e)).2.2)
      (W.cross e b)), xor x.2 (Z.fl e))
  else ((i, mk2 d (if x.2 then a - 1 else a + 1) b), x.2)

lemma stp_in (d : Bool) {i : ι} {a b : ℕ} {s : Bool} (h : a ≠ W.near i d (!s)) :
    W.stp d ((i, mk2 d a b), s) = ((i, mk2 d (if s then a - 1 else a + 1) b), s) := by
  simp only [stp, co_mk2, co_mk2', ite_eq_right h]

lemma stp_out {e : E} {s : Bool} {b : ℕ} (hs : (Z.side e).2.2 = !s) (hb : W.In e b) :
    W.stp (Z.side e).2.1 (((Z.side e).1, mk2 (Z.side e).2.1 (W.near (Z.side e).1 (Z.side e).2.1
      (!s)) b), s) =
      (((Z.side (Z.mt e)).1, mk2 (Z.side e).2.1
        (W.near (Z.side (Z.mt e)).1 (Z.side e).2.1 (Z.side (Z.mt e)).2.2)
        (W.cross e b)), xor s (Z.fl e)) := by
  have : W.at' ((Z.side e).1, (Z.side e).2.1, !s) b = e := by rw [← hs]; exact W.at'_eq hb
  simp only [stp, co_mk2, co_mk2', ite_true, this]

/-- Case analysis for a step. -/
lemma stp_cases (d : Bool) {x : Fr (RC ι)} (hx : W.Ok x.1) {P : Fr (RC ι) → Fr (RC ι) → Prop}
    (hin : ∀ i a b s, a < W.n i d → b < W.n i (!d) → a ≠ W.near i d (!s) →
      P ((i, mk2 d a b), s) ((i, mk2 d (if s then a - 1 else a + 1) b), s))
    (hout : ∀ e b s, (Z.side e).2.1 = d → (Z.side e).2.2 = !s → W.In e b →
      P (((Z.side e).1, mk2 d (W.near (Z.side e).1 d (!s)) b), s)
        (((Z.side (Z.mt e)).1, mk2 d
          (W.near (Z.side (Z.mt e)).1 d (Z.side (Z.mt e)).2.2) (W.cross e b)), xor s (Z.fl e))) :
    P x (W.stp d x) := by
  obtain ⟨⟨i, p⟩, s⟩ := x
  rw [← mk2_co d p] at hx ⊢
  obtain ⟨ha, hb⟩ := (W.ok_mk2 i d _ _).1 hx
  by_cases h : co d p = W.near i d (!s)
  · rw [h]
    obtain ⟨e, he, hin'⟩ := W.exists_in (σ := (i, d, !s)) (k := co (!d) p) (by rwa [tot_eq])
    have h1 := W.stp_out (s := s) (by rw [he]) hin'
    have h2 := hout e _ s (by rw [he]) (by rw [he]) hin'
    rw [he] at h1 h2
    rwa [h1]
  · rw [W.stp_in d h]; exact hin _ _ _ _ ha hb h

lemma stp_ok (d : Bool) {x : Fr (RC ι)} (hx : W.Ok x.1) : W.Ok (W.stp d x).1 := by
  refine W.stp_cases d hx (P := fun _ y => W.Ok y.1) (fun i a b s ha hb h => ?_)
    fun e b s hd _ hb => ?_
  · rw [ok_mk2]; refine ⟨?_, hb⟩
    unfold near at h; cases s <;> simp at h ⊢ <;> omega
  · rw [ok_mk2]; refine ⟨W.near_lt _ _ _, ?_⟩
    have := (W.in_cross hb).2.trans_le (W.off_add_le_n _)
    rwa [Z.mt_ax, hd] at this

lemma stp_turn (d : Bool) {x : Fr (RC ι)} (hx : W.Ok x.1) :
    W.stp d (halfTurn (W.stp d x)) = halfTurn x := by
  refine W.stp_cases d hx (P := fun x y => W.stp d (halfTurn y) = halfTurn x)
    (fun i a b s ha hb h => ?_) fun e b s hd hs hb => ?_
  · simp only [halfTurn]
    unfold near at h
    cases s
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h ⊢
      rw [W.stp_in d (by simp [near])]; simp
    · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at h ⊢
      rw [W.stp_in d (by simp [near]; omega)]; simp; congr 2; omega
  · subst hd
    have h1 : (Z.side (Z.mt e)).2.2 = !(!xor s (Z.fl e)) := by
      rw [Z.mt_hi, hs]; cases s <;> cases Z.fl e <;> rfl
    have h2 := W.stp_out h1 (W.in_cross hb)
    rw [Z.mt_ax, W.cross_cross hb, Z.mt_mt, Z.fl_mt, hs] at h2
    simp only [halfTurn]
    rw [h1, h2]
    congr 1; cases s <;> cases Z.fl e <;> rfl

lemma stp_ne (d : Bool) {x : Fr (RC ι)} (hx : W.Ok x.1) : W.stp d x ≠ halfTurn x := by
  refine W.stp_cases d hx (P := fun x y => y ≠ halfTurn x) (fun i a b s _ _ _ h => ?_)
    fun e b s _ _ _ h => Z.mt_ne e (congrArg (fun y => y.1.1) h)
  have := congrArg Prod.snd h
  simp [halfTurn] at this

/-! ### The gluing -/

/-- The cells. -/
abbrev Cell := {c : RC ι // W.Ok c}

instance [Finite ι] : Finite W.Cell := by
  have : Finite (Σ i : ι, Fin (W.n i false) × Fin (W.n i true)) := inferInstance
  exact Finite.of_injective (β := Σ i : ι, Fin (W.n i false) × Fin (W.n i true))
    (fun c => ⟨c.1.1, ⟨c.1.2.1, c.2.1⟩, ⟨c.1.2.2, c.2.2⟩⟩) fun c c' h => by
      obtain ⟨⟨i, a, b⟩, _⟩ := c; obtain ⟨⟨i', a', b'⟩, _⟩ := c'
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [heq_eq_eq, Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl

/-- Forget validity. -/
def raw (x : Fr W.Cell) : Fr (RC ι) := (x.1.1, x.2)

lemma raw_inj : Injective W.raw := fun x y h => by
  simp only [raw, Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) h.2

@[simp] lemma raw_turn (x : Fr W.Cell) : W.raw (halfTurn x) = halfTurn (W.raw x) := rfl

def stpC (d : Bool) (x : Fr W.Cell) : Fr W.Cell :=
  (⟨(W.stp d (W.raw x)).1, W.stp_ok d x.1.2⟩, (W.stp d (W.raw x)).2)

lemma stpC_turn (d : Bool) (x : Fr W.Cell) : W.stpC d (halfTurn (W.stpC d x)) = halfTurn x :=
  W.raw_inj (W.stp_turn d x.1.2)

def perm (d : Bool) : Equiv.Perm (Fr W.Cell) where
  toFun := W.stpC d
  invFun x := halfTurn (W.stpC d (halfTurn x))
  left_inv x := by simp [stpC_turn]
  right_inv x := by simpa using W.stpC_turn d (halfTurn x)

/-- The frame of a raw cell, if valid. -/
def cell [Nonempty W.Cell] (c : RC ι) : W.Cell :=
  if h : W.Ok c then ⟨c, h⟩ else Classical.arbitrary _

lemma cell_val [Nonempty W.Cell] {c : RC ι} (h : W.Ok c) : (W.cell c).1 = c := by
  rw [cell, dite_eq_left h]

instance : Nonempty W.Cell :=
  let ⟨i⟩ := Z.nonempty; ⟨⟨(i, 0, 0), W.n_pos i _, W.n_pos i _⟩⟩

lemma perm_in (d : Bool) (i : ι) {a b : ℕ} (ha : a + 1 < W.n i d) (hb : b < W.n i (!d)) :
    W.perm d (W.cell (i, mk2 d a b), false) = (W.cell (i, mk2 d (a + 1) b), false) := by
  apply W.raw_inj
  change W.stp d ((W.cell _).1, false) = ((W.cell _).1, false)
  rw [W.cell_val ((W.ok_mk2 _ _ _ _).2 ⟨by omega, hb⟩), W.cell_val ((W.ok_mk2 _ _ _ _).2 ⟨ha, hb⟩),
    W.stp_in d (by simp [near]; omega)]
  rfl

lemma perm_in' (d : Bool) (i : ι) {a b : ℕ} (ha : a + 1 < W.n i d) (hb : b < W.n i (!d)) :
    W.perm d (W.cell (i, mk2 d (a + 1) b), true) = (W.cell (i, mk2 d a b), true) := by
  have := W.stpC_turn d (W.cell (i, mk2 d a b), false)
  rwa [show W.stpC d (W.cell (i, mk2 d a b), false) = _ from W.perm_in d i ha hb] at this

end Wt
end
end Fried.Final
