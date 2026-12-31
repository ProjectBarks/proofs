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

public import Fried.Full.Geo
public import Fried.Surface.Build

/-! The gluing of the fibre: a `4m`-fold cyclic pattern of rows and columns. -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Full.Cover

open Equiv Function Fried.Surface

noncomputable section

lemma mix_inj {K a a' c c' : ℕ} (hc : c < K) (hc' : c' < K) (h : a * K + c = a' * K + c') :
    a = a' ∧ c = c' := by
  have hK : 0 < K := by omega
  have e1 := congrArg (· / K) h
  have e2 := congrArg (· % K) h
  simp only [mul_comm _ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hc',
    add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at e1 e2
  exact ⟨e1, e2⟩

variable (d : Datum)

instance : Fintype {t : Term // t.2.2 ∈ d.D} :=
  Fintype.ofEquiv (Bool × Bool × d.D)
    ⟨fun x => ⟨(x.1, x.2.1, x.2.2), x.2.2.2⟩, fun t => (t.1.1, t.1.2.1, ⟨t.1.2.2, t.2⟩),
      fun _ => rfl, fun _ => rfl⟩

/-- The position of `l` in `D`. -/
def rank (l : ℤ) : ℕ := (d.D.filter (· < l)).card

lemma rank_lt {l l' : ℤ} (hl : l ∈ d.D) (h : l < l') : rank d l < rank d l' :=
  Finset.card_lt_card ⟨fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩,
    fun hs => lt_irrefl l (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨hl, h⟩))).2⟩

lemma rank_lt_card {l : ℤ} (hl : l ∈ d.D) : rank d l < d.D.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨l, hl, lt_irrefl l⟩)

lemma rank_inj {l l' : ℤ} (hl : l ∈ d.D) (hl' : l' ∈ d.D) (h : rank d l = rank d l') : l = l' := by
  rcases lt_trichotomy l l' with e | e | e
  · exact absurd h (rank_lt d hl e).ne
  · exact e
  · exact absurd h (rank_lt d hl' e).ne'

/-- A bound on the counts. -/
def bound : ℕ := (Finset.univ.sup fun c : d.Cell => (c.2 : ℕ)) + 1

lemma lt_bound (c : d.Cell) : (c.2 : ℕ) < bound d :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun c : d.Cell => (c.2 : ℕ)) (Finset.mem_univ c))

/-- Order `(l, j, c)` along rows. -/
def rowKey (c : d.Cell) : ℕ := (rank d c.l * 2 + c.j.toNat) * bound d + c.2
/-- Order `(i, l, c)` along columns. -/
def colKey (c : d.Cell) : ℕ := (c.i.toNat * d.D.card + rank d c.l) * bound d + c.2

variable {d}

lemma mem (c : d.Cell) : c.l ∈ d.D := c.1.2

lemma cell_ext {c c' : d.Cell} (hi : c.i = c'.i) (hj : c.j = c'.j) (hl : c.l = c'.l)
    (hc : (c.2 : ℕ) = c'.2) : c = c' := by
  obtain ⟨⟨⟨i, j, l⟩, h⟩, k⟩ := c
  obtain ⟨⟨⟨i', j', l'⟩, h'⟩, k'⟩ := c'
  simp only [Datum.Cell.i, Datum.Cell.j, Datum.Cell.l] at hi hj hl hc
  subst hi hj hl
  exact congrArg _ (Fin.ext hc)

lemma toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

lemma rowKey_inj {c c' : d.Cell} (hi : c.i = c'.i) (h : rowKey d c = rowKey d c') : c = c' := by
  obtain ⟨h1, h2⟩ := mix_inj (lt_bound d c) (lt_bound d c') h
  obtain ⟨h3, h4⟩ := mix_inj (by have := Bool.toNat_le c.j; omega)
    (by have := Bool.toNat_le c'.j; omega) h1
  exact cell_ext hi (toNat_inj h4) (rank_inj d (mem c) (mem c') h3) h2

lemma colKey_inj {c c' : d.Cell} (hj : c.j = c'.j) (h : colKey d c = colKey d c') : c = c' := by
  obtain ⟨h1, h2⟩ := mix_inj (lt_bound d c) (lt_bound d c') h
  obtain ⟨h3, h4⟩ := mix_inj (rank_lt_card d (mem c)) (rank_lt_card d (mem c')) h1
  exact cell_ext (toNat_inj h3) hj (rank_inj d (mem c) (mem c') h4) h2

/-- The first cell of block `(i, j, l)`. -/
def cell0 (i j : Bool) (l : ℤ) (hl : l ∈ d.D) : d.Cell :=
  ⟨⟨(i, j, l), hl⟩, ⟨0, by have := d.two_le i j l hl; dsimp; omega⟩⟩

variable (d) (m : ℕ) [NeZero (4 * m)]

lemma row_inj (t t' : Tile d m) (h : t.row = t'.row) (e : rowKey d t.1 = rowKey d t'.1) :
    t = t' := by
  obtain ⟨c, q⟩ := t; obtain ⟨c', q'⟩ := t'
  simp only [Tile.row, Prod.mk.injEq] at h
  obtain rfl := rowKey_inj h.1 e
  rw [add_right_cancel h.2]

lemma col_inj (t t' : Tile d m) (h : t.col = t'.col) (e : colKey d t.1 = colKey d t'.1) :
    t = t' := by
  obtain ⟨c, q⟩ := t; obtain ⟨c', q'⟩ := t'
  simp only [Tile.col, Prod.mk.injEq] at h
  rw [colKey_inj h.1 e, h.2]

/-- The tiling of the fibre. -/
def tiling : Tiling (Tile d m) (Cyl m) (Cyl m) where
  right := cycPerm Tile.row (fun t => rowKey d t.1) (row_inj d m)
  up := cycPerm Tile.col (fun t => colKey d t.1) (col_inj d m)
  row := Tile.row
  col := Tile.col
  row_iff := cycPerm_sameCycle _
  col_iff := cycPerm_sameCycle _

variable {d m}

/-- The tile of block `(i, j, l)` at deck `q`. -/
def tile0 (i j : Bool) (l : ℤ) (hl : l ∈ d.D) (q : ZMod (4 * m)) : Tile d m := (cell0 i j l hl, q)

lemma row_tile0 (i j : Bool) (l : ℤ) (hl : l ∈ d.D) (q : ZMod (4 * m)) :
    (tile0 i j l hl q).row = (i, q + l) := rfl
lemma col_tile0 (i j : Bool) (l : ℤ) (hl : l ∈ d.D) (q : ZMod (4 * m)) :
    (tile0 i j l hl q).col = (j, q) := rfl

lemma exists_row (a : Cyl m) : ∃ t : Tile d m, t.row = a :=
  ⟨tile0 a.1 false 0 d.zero_mem a.2, by simp [row_tile0]⟩
lemma exists_col (b : Cyl m) : ∃ t : Tile d m, t.col = b := ⟨tile0 false b.1 0 d.zero_mem b.2, rfl⟩

instance : Nonempty (Tile d m) := ⟨tile0 false false 0 d.zero_mem 0⟩

variable (d m)

theorem tiling_connected : (tiling d m).Connected := by
  refine (tiling d m).connected fun a a' => ?_
  let R : Cyl m → Cyl m → Prop := fun a a' =>
    ∃ q r, (tiling d m).row q = a ∧ (tiling d m).row r = a' ∧ (tiling d m).col q = (tiling d m).col r
  have s0 : ∀ i i' q, R (i, q) (i', q) := fun i i' q =>
    ⟨tile0 i false 0 d.zero_mem q, tile0 i' false 0 d.zero_mem q, by simp [tiling, row_tile0],
      by simp [tiling, row_tile0], rfl⟩
  have s1 : ∀ q, R (false, q) (false, q + 1) := fun q =>
    ⟨tile0 false false 0 d.zero_mem q, tile0 false false 1 d.one_mem q,
      by simp [tiling, row_tile0], by simp [tiling, row_tile0], rfl⟩
  have up : ∀ (n : ℕ) q, Relation.ReflTransGen R (false, q) (false, q + n) := fun n q => by
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact ih.tail (s1 _)
  have h := up (a'.2 - a.2).val a.2
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
  exact ((Relation.ReflTransGen.single (s0 a.1 false a.2)).trans h).tail (s0 false a'.1 a'.2)

/-- The gluing of the fibre. -/
def glue : Fried.Gluing (Cyl m) (Cyl m) (Tile d m) :=
  (tiling d m).glue exists_row exists_col (tiling_connected d m)

/-- The deck shift as a permutation. -/
def shift : Perm (Tile d m) where
  toFun := Tile.shift
  invFun t := (t.1, t.2 - 1)
  left_inv t := by simp [Tile.shift]
  right_inv t := by simp [Tile.shift]

theorem aut : (Fried.Surface.comb (glue d m)).Aut (shift d m) := by
  have inj : Injective fun v : Cyl m => (v.1, v.2 + 1) := fun v w h => by
    simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
  exact ⟨cycPerm_comm (row_inj d m) _ _ inj (fun t => by
      change (t.1.i, t.2 + 1 + (t.1.l : ZMod (4 * m))) = (t.1.i, t.2 + (t.1.l : ZMod (4 * m)) + 1); rw [add_right_comm]) (fun _ => rfl),
    cycPerm_comm (col_inj d m) _ _ inj (fun _ => rfl) (fun _ => rfl)⟩

end
end Fried.Full.Cover
