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

public import Fried.Final.Grid

/-! The gluing of the grid, transports across seams, and forward walks through tiles. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Final

open Function Finset Fried.Growth

noncomputable section

open Classical

variable {ι E : Type} [Fintype E] {Z : Seams ι E}

namespace Wt
variable (W : Wt Z)

lemma perm_turn (d : Bool) (x : Fr W.Cell) :
    W.perm d (halfTurn x) = halfTurn ((W.perm d).symm x) := (halfTurn_halfTurn _).symm

lemma perm_ne (d : Bool) (x : Fr W.Cell) : W.perm d x ≠ halfTurn x :=
  fun h => W.stp_ne d x.1.2 (congrArg W.raw h)

lemma ext_of_in_near {e : E} {t : Bool}
    (h : W.In e (W.near (Z.side e).1 (!(Z.side e).2.1) t)) : Z.Ext e t := by
  cases t
  · exact W.off_eq_zero.1 (by simpa [In, near] using h.1)
  · refine W.off_add_eq.1 (le_antisymm (W.off_add_le_tot e) ?_)
    have := W.n_pos (Z.side e).1 (!(Z.side e).2.1)
    rw [W.tot_eq (Z.side e).1 (Z.side e).2.1 (Z.side e).2.2]
    simp only [In, near, ite_true] at h
    omega

lemma stp_out_of {e : E} {i : ι} {d s o : Bool} {b : ℕ} (he : Z.side e = (i, d, s))
    (hs : s = !o) (hb : W.In e b) :
    W.stp d ((i, mk2 d (W.near i d s) b), o) =
      (((Z.side (Z.mt e)).1, mk2 d
        (W.near (Z.side (Z.mt e)).1 d (Z.side (Z.mt e)).2.2) (W.cross e b)), xor o (Z.fl e)) := by
  subst hs
  have := W.stp_out (s := o) (by rw [he]) hb
  rwa [he] at this

lemma stp_out_cases (d : Bool) {x : Fr (RC ι)} (hx : W.Ok x.1) (h : (W.stp d x).1.1 ≠ x.1.1) :
    ∃ e, Z.side e = (x.1.1, d, !x.2) ∧ co d x.1.2 = W.near x.1.1 d (!x.2) ∧
      W.In e (co (!d) x.1.2) := by
  refine W.stp_cases d hx (P := fun x y => y.1.1 ≠ x.1.1 → ∃ e, Z.side e = (x.1.1, d, !x.2) ∧
    co d x.1.2 = W.near x.1.1 d (!x.2) ∧ W.In e (co (!d) x.1.2))
    (fun _ _ _ _ _ _ _ h => absurd rfl h) (fun e b s hd hs hb _ => ⟨e, ?_, ?_, ?_⟩) h
  · rw [← hd, ← hs]
  · simp
  · simpa using hb

lemma stp_in_spec (d : Bool) {x : Fr (RC ι)} (hx : W.Ok x.1) (h : (W.stp d x).1.1 = x.1.1) :
    co d (W.stp d x).1.2 ≠ co d x.1.2 ∧ co (!d) (W.stp d x).1.2 = co (!d) x.1.2 := by
  refine W.stp_cases d hx (P := fun x y => y.1.1 = x.1.1 →
    co d y.1.2 ≠ co d x.1.2 ∧ co (!d) y.1.2 = co (!d) x.1.2) (fun i a b s ha _ hne _ => ?_)
    (fun e _ _ _ _ _ h => absurd h (Z.mt_ne e)) h
  simp only [co_mk2, co_mk2', and_true]
  unfold near at hne; cases s <;> simp at hne ⊢ <;> omega

lemma side_eq {e : E} {i : ι} {d s : Bool} (h1 : (Z.side e).1 = i) (h2 : (Z.side e).2.1 = d)
    (h3 : (Z.side e).2.2 = s) : Z.side e = (i, d, s) := by rw [← h1, ← h2, ← h3]

lemma ext_of_in_near' {e : E} {i : ι} {d t : Bool} {s : Bool} (he : Z.side e = (i, d, s))
    (h : W.In e (W.near i (!d) t)) : Z.Ext e t := W.ext_of_in_near (by rwa [he])

lemma xor_aux : ∀ {s f g : Bool}, xor (xor s f) g = !s → g = !f := by decide
lemma xor_aux' : ∀ s f : Bool, xor (!!xor s f) (!f) = !s := by decide

lemma no_bigon (hb : Z.NoBigon) {x : Fr (RC ι)} (hx : W.Ok x.1) :
    W.stp true (W.stp false x) ≠ halfTurn x := by
  intro h
  have hy := W.stp_ok false hx
  have h1 : (W.stp false x).1.1 ≠ x.1.1 := fun h1 => by
    obtain ⟨h2, h3⟩ := W.stp_in_spec false hx h1
    obtain ⟨h4, h5⟩ := W.stp_in_spec true  hy (by rw [h]; exact h1.symm)
    rw [h] at h4 h5
    exact h2 h5.symm
  have h1' : (W.stp true (W.stp false x)).1.1 ≠ (W.stp false x).1.1 := by
    rw [h]; exact h1.symm
  obtain ⟨e, he, ha, hin⟩ := W.stp_out_cases false hx h1
  obtain ⟨⟨i, a, b⟩, s⟩ := x
  change Z.side e = (i, false, !s) at he
  change a = W.near i false (!s) at ha
  change W.In e b at hin
  subst ha
  have h2 : W.stp false ((i, W.near i false (!s), b), s) = _ := W.stp_out_of he rfl hin
  rw [h2] at h h1' hy h1
  have hs' : (Z.side (Z.mt e)).2.2 = xor s (Z.fl e) := by rw [Z.mt_hi, he]; simp
  have hme : Z.side (Z.mt e) = ((Z.side (Z.mt e)).1, false, xor s (Z.fl e)) :=
    side_eq rfl (by rw [Z.mt_ax, he]) hs'
  rw [hs'] at h h1' hy
  generalize (Z.side (Z.mt e)).1 = j at h h1' hy hme
  generalize hb1 : W.cross e b = b1 at h h1' hy
  obtain ⟨f, hf, hb', hin2⟩ := W.stp_out_cases true
    (x := ((j, W.near j false (xor s (Z.fl e)), b1), xor s (Z.fl e))) hy h1'
  change Z.side f = (j, true, !xor s (Z.fl e)) at hf
  change b1 = W.near j true (!xor s (Z.fl e)) at hb'
  change W.In f (W.near j false (xor s (Z.fl e))) at hin2
  subst hb'
  have h3 : W.stp true ((j, W.near j false (xor s (Z.fl e)), W.near j true (!xor s (Z.fl e))),
      xor s (Z.fl e)) = _ := W.stp_out_of hf rfl hin2
  replace h := h3.symm.trans h
  simp only [mk2, ite_true, halfTurn, Prod.mk.injEq] at h
  obtain ⟨⟨hi, ha2, hb2⟩, ho⟩ := h
  have hfl2 : Z.fl f = !Z.fl e := by
    exact xor_aux ho
  have hmf : Z.side (Z.mt f) = (i, true, !s) := by
    refine side_eq hi (by rw [Z.mt_ax, hf]) ?_
    rw [Z.mt_hi, hf, hfl2]
    exact xor_aux' _ _
  have hin' := W.in_cross hin
  rw [hb1] at hin'
  have hin2' := W.in_cross hin2
  rw [ha2] at hin2'
  refine hb e (!s) (Z.mt f) (!s) ⟨by rw [he, hmf], by rw [he], by rw [hmf], by rw [hmf],
    by rw [he], W.ext_of_in_near' he ?_, W.ext_of_in_near' hmf hin2'⟩ ?_
  · rw [hmf] at hb2
    subst hb2
    exact hin
  · rw [Z.mt_mt, Z.fl_mt, hfl2]
    refine ⟨by rw [hme, hf], by rw [hme], by rw [hf], by rw [hf]; exact (Bool.not_xor _ _).symm, by rw [hme]; simp,
      W.ext_of_in_near' hme (by rw [Bool.not_xor]; exact hin'), W.ext_of_in_near' hf ?_⟩
    rw [Bool.not_xor, Bool.xor_not, Bool.not_not]; exact hin2

lemma perm_noBigon (hb : Z.NoBigon) (x : Fr W.Cell) :
    halfTurn ((W.perm true).symm ((W.perm false).symm x)) ≠ x := fun h => by
  have := congrArg W.raw h
  change halfTurn (halfTurn (W.stp true (halfTurn (halfTurn (W.stp false
    (halfTurn (W.raw x))))))) = W.raw x at this
  simp only [halfTurn_halfTurn] at this
  exact W.no_bigon hb (x := halfTurn (W.raw x)) x.1.2 (by rw [this, halfTurn_halfTurn])

/-! ### Connectedness -/

/-- Adjacency of cells. -/
def Adj (a b : W.Cell) : Prop :=
  (W.perm false (a, false)).1 = b ∨ (W.perm false (a, true)).1 = b ∨
    (W.perm true (a, false)).1 = b ∨ (W.perm true (a, true)).1 = b

lemma adj_of (d : Bool) (x : Fr W.Cell) : Relation.EqvGen W.Adj x.1 (W.perm d x).1 := by
  refine .rel _ _ ?_
  obtain ⟨q, s⟩ := x
  cases d <;> cases s <;> simp [Adj]

lemma adj_in (d : Bool) (i : ι) {b : ℕ} (hb : b < W.n i (!d)) :
    ∀ a < W.n i d, Relation.EqvGen W.Adj (W.cell (i, mk2 d 0 b)) (W.cell (i, mk2 d a b))
  | 0, _ => .refl _
  | a + 1, ha => .trans _ _ _ (adj_in d i hb a (by omega)) (by
      have := W.adj_of d (W.cell (i, mk2 d a b), false)
      rwa [W.perm_in d i ha hb] at this)

lemma adj_tile {i : ι} {a b : ℕ} (h : W.Ok (i, a, b)) :
    Relation.EqvGen W.Adj (W.cell (i, 0, 0)) (W.cell (i, a, b)) :=
  .trans _ _ _ (W.adj_in false i (W.n_pos i true) a h.1) (W.adj_in true i h.1 b h.2)

lemma in_off (e : E) : W.In e (W.off e) := ⟨le_rfl, by have := W.pos e; omega⟩

lemma ok_near (e : E) {k : ℕ} (hk : W.In e k) :
    W.Ok ((Z.side e).1, mk2 (Z.side e).2.1 (W.near (Z.side e).1 (Z.side e).2.1 (Z.side e).2.2) k) :=
  (W.ok_mk2 _ _ _ _).2 ⟨W.near_lt _ _ _, hk.2.trans_le (W.off_add_le_n e)⟩

lemma ok_near' (e : E) {k : ℕ} (hk : W.In e k) :
    W.Ok ((Z.side (Z.mt e)).1, mk2 (Z.side e).2.1
      (W.near (Z.side (Z.mt e)).1 (Z.side e).2.1 (Z.side (Z.mt e)).2.2) (W.cross e k)) := by
  have := W.ok_near _ (W.in_cross hk)
  rwa [Z.mt_ax] at this

/-- The frame crossing `e` outward at `k`. -/
def frOut (e : E) (k : ℕ) : Fr W.Cell :=
  (W.cell ((Z.side e).1, mk2 (Z.side e).2.1
    (W.near (Z.side e).1 (Z.side e).2.1 (Z.side e).2.2) k), !(Z.side e).2.2)

/-- The frame reached across `e` at `k`. -/
def frIn (e : E) (k : ℕ) : Fr W.Cell :=
  (W.cell ((Z.side (Z.mt e)).1, mk2 (Z.side e).2.1
    (W.near (Z.side (Z.mt e)).1 (Z.side e).2.1 (Z.side (Z.mt e)).2.2) (W.cross e k)),
    xor (!(Z.side e).2.2) (Z.fl e))

lemma perm_out (e : E) {k : ℕ} (hk : W.In e k) :
    W.perm (Z.side e).2.1 (W.frOut e k) = W.frIn e k := by
  apply W.raw_inj
  change W.stp _ ((W.cell _).1, _) = ((W.cell _).1, _)
  rw [W.cell_val (W.ok_near e hk), W.cell_val (W.ok_near' e hk)]
  exact W.stp_out_of rfl (Bool.not_not _).symm hk

lemma adj_raw {c : RC ι} (h : W.Ok c) : Relation.EqvGen W.Adj (W.cell (c.1, 0, 0)) (W.cell c) :=
  W.adj_tile h

lemma connected (q q' : W.Cell) : Relation.EqvGen W.Adj q q' := by
  have key : ∀ i j, Relation.EqvGen W.Adj (W.cell (i, 0, 0)) (W.cell (j, 0, 0)) := fun i j => by
    induction Z.conn i j with
    | rel _ _ h =>
      obtain ⟨e, rfl, rfl⟩ := h
      have hk := W.in_off e
      exact .trans _ _ _ (W.adj_raw (W.ok_near e hk)) (.trans _ _ _
        (by have := W.adj_of (Z.side e).2.1 (W.frOut e (W.off e))
            rwa [W.perm_out e hk] at this) (.symm _ _ (W.adj_raw (W.ok_near' e hk))))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hq : ∀ q : W.Cell, Relation.EqvGen W.Adj (W.cell (q.1.1, 0, 0)) q := fun q => by
    have := W.adj_raw q.2
    rwa [show W.cell q.1 = q from Subtype.ext (W.cell_val q.2)] at this
  exact .trans _ _ _ (.symm _ _ (hq q)) (.trans _ _ _ (key _ _) (hq q'))

variable [Finite ι]

/-- The gluing of the grid. -/
def G (hb : Z.NoBigon) :=
  mkGluing (W.perm false) (W.perm true) (W.perm_turn false) (W.perm_turn true)
    (W.perm_ne false) (W.perm_ne true) W.connected (W.perm_noBigon hb)

lemma fwd_G (hb : Z.NoBigon) (d : Bool) : fwd (W.G hb) d = W.perm d := by cases d <;> rfl

end Wt
end
end Fried.Final
