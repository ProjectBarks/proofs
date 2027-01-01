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

public import GapLabelling.Shared.Model

@[expose] public section

section
noncomputable section

namespace GapLabelling.Arith.Dat

open GapLabelling.Shared GapLabelling.Oper Function

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ### Cycles -/

lemma per_pos {α : Type*} {f : α → α} {x : α} (h : ∃ k, 0 < k ∧ f^[k] x = x) :
    0 < minimalPeriod f x := by
  obtain ⟨k, hk, e⟩ := h
  exact IsPeriodicPt.minimalPeriod_pos hk e

/-- `y` lies on the forward orbit of `x`. -/
def Reach {α : Type*} (f : α → α) (x y : α) : Prop := ∃ n, f^[n] x = y

lemma Reach.refl {α : Type*} (f : α → α) (x : α) : Reach f x x := ⟨0, rfl⟩

lemma Reach.trans {α : Type*} {f : α → α} {x y z : α} (h : Reach f x y) (h' : Reach f y z) :
    Reach f x z := by
  obtain ⟨n, rfl⟩ := h; obtain ⟨m, rfl⟩ := h'
  exact ⟨m + n, iterate_add_apply _ _ _ _⟩

lemma Reach.symm {α : Type*} {f : α → α} {x y : α} (hx : ∃ k, 0 < k ∧ f^[k] x = x)
    (h : Reach f x y) : Reach f y x := by
  obtain ⟨k, hk, e⟩ := hx
  obtain ⟨n, rfl⟩ := h
  have hle : n ≤ k * n := Nat.le_mul_of_pos_left _ hk
  refine ⟨k * n - n, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel hle]
  exact (IsPeriodicPt.mul_const e n).eq

lemma reach_congr {α : Type*} {f : α → α} (hf : ∀ x, ∃ k, 0 < k ∧ f^[k] x = x) {x y : α}
    (h : Reach f x y) (z : α) : Reach f y z ↔ Reach f x z :=
  ⟨h.trans, (h.symm (hf x)).trans⟩

/-! ### Bare navigation -/

/-- The three moves of a rotation system, without laws. -/
structure Nav (D : Type) where
  nx : D → D
  pv : D → D
  tw : D → D

def navOf {D : Type} (R : RSys D) : Nav D := ⟨R.next, R.prev, R.twin⟩

/-- The squares of the darts in `ds` satisfying `P`. -/
def grid {D : Type} [DecidableEq D] (ds : Finset D) (P : Fin 4 → Fin 4 → Prop)
    [∀ i j, Decidable (P i j)] : Finset (Cell D) :=
  (ds ×ˢ (Finset.univ : Finset (Fin 4 × Fin 4))).filter fun c => P c.2.1 c.2.2

lemma mem_grid {D : Type} [DecidableEq D] {ds : Finset D} {P : Fin 4 → Fin 4 → Prop}
    [∀ i j, Decidable (P i j)] {c : Cell D} : c ∈ grid ds P ↔ c.1 ∈ ds ∧ P c.2.1 c.2.2 := by
  simp [grid]

lemma card_grid {D : Type} [DecidableEq D] (ds : Finset D) (P : Fin 4 → Fin 4 → Prop)
    [∀ i j, Decidable (P i j)] :
    (grid ds P).card = ds.card * (Finset.univ.filter fun c : Fin 4 × Fin 4 => P c.1 c.2).card := by
  rw [← Finset.card_product]
  congr 1
  ext ⟨d, i, j⟩
  simp [grid]

/-- The cycle of `d` under `f`. -/
def cyc {D : Type} [DecidableEq D] (f : D → D) (d : D) : Finset D :=
  (Finset.range (minimalPeriod f d)).image fun i => f^[i] d

lemma card_cyc {D : Type} [DecidableEq D] (f : D → D) (d : D) :
    (cyc f d).card = minimalPeriod f d := by
  rw [cyc, Finset.card_image_of_injOn]
  · simp
  · simpa using iterate_injOn_Iio_minimalPeriod (f := f) (x := d)

lemma mem_cyc {D : Type} [DecidableEq D] {f : D → D} {d e : D} (hx : 0 < minimalPeriod f d) :
    e ∈ cyc f d ↔ Reach f d e := by
  simp only [cyc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i % _, Nat.mod_lt _ hx, by
    rw [iterate_mod_minimalPeriod_eq, h]⟩⟩

/-- Where the base of a patch sits relative to a dart. -/
inductive Stp | here | back | rinv
  deriving DecidableEq

namespace Nav
variable {D : Type} (V : Nav D)

def rot (d : D) : D := V.nx (V.tw d)
def rinv (d : D) : D := V.tw (V.pv d)

def nb : Cell D → Fin 4 → Cell D × Fin 4
  | (d, i, j), s =>
    if s = 0 then (if j = 0 then ((V.rot d, 0, i), 3) else ((d, i, j - 1), 2))
    else if s = 1 then (if i = 3 then ((V.nx d, j, 3), 2) else ((d, i + 1, j), 3))
    else if s = 2 then (if j = 3 then ((V.pv d, 3, i), 1) else ((d, i, j + 1), 0))
    else (if i = 0 then ((V.rinv d, j, 0), 0) else ((d, i - 1, j), 1))

def go : Stp → D → D
  | .here, d => d
  | .back, d => V.pv d
  | .rinv, d => V.rinv d

variable [DecidableEq D]

/-- The squares of a patch. -/
def cells : Kind → D → Finset (Cell D)
  | .N, d => grid (cyc V.rot d) inN
  | .F, d => grid (cyc V.nx d) inF
  | .E, d => grid {d, V.tw d} inE ∪ grid {V.nx d, V.nx (V.tw d)} inE'
  | .NE, d => grid {d} (fun i j => inN i j ∧ inE i j) ∪
      grid {V.rot d} (fun i j => inN i j ∧ inE' i j)
  | .EF, d => grid {d} (fun i j => inF i j ∧ inE i j) ∪
      grid {V.nx d} (fun i j => inF i j ∧ inE' i j)
  | .NF, d => grid {d} fun i j => inN i j ∧ inF i j
  | .T, d => grid {d} fun i j => inN i j ∧ inF i j ∧ inE i j
  | .U, d => grid {d} fun i j => inN i j ∧ inF i j ∧ inE' i j

end Nav

/-- The patch occupying slot `s` of level `l` at the square `(i, j)`. -/
def slot (l s : Fin 3) (i j : Fin 4) : Option (Kind × Stp) :=
  if l = 0 then
    if s = 0 then (if inN i j then some (.N, .here) else none)
    else if s = 1 then (if inE i j then some (.E, .here)
      else if inE' i j then some (.E, .back) else none)
    else (if inF i j then some (.F, .here) else none)
  else if l = 1 then
    if s = 0 then (if inN i j ∧ inE i j then some (.NE, .here)
      else if inN i j ∧ inE' i j then some (.NE, .rinv) else none)
    else if s = 1 then (if inF i j ∧ inE i j then some (.EF, .here)
      else if inF i j ∧ inE' i j then some (.EF, .back) else none)
    else (if inN i j ∧ inF i j then some (.NF, .here) else none)
  else
    if s = 0 then (if inN i j ∧ inF i j ∧ inE i j then some (.T, .here)
      else if inN i j ∧ inF i j ∧ inE' i j then some (.U, .here) else none)
    else none

/-- Whether the slot is occupied. -/
def act (l s : Fin 3) (i j : Fin 4) : Bool := (slot l s i j).isSome

/-- The patch occupying slot `s` of level `l` at `c`, empty if none. -/
def Nav.pat {D : Type} [DecidableEq D] (V : Nav D) (l s : Fin 3) (c : Cell D) :
    Finset (Cell D) :=
  match slot l s c.2.1 c.2.2 with
  | some (k, t) => V.cells k (V.go t c.1)
  | none => ∅

section Laws
variable {D : Type} [DecidableEq D] (R : RSys D)

lemma rot_per' (d : D) : ∃ k, 0 < k ∧ R.rot^[k] d = d := R.rot_per d

@[simp] lemma rot_rinv (d : D) : R.rot (R.rotInv d) = d := by
  simp [RSys.rot, RSys.rotInv, R.twin_twin, R.next_prev]
@[simp] lemma rinv_rot (d : D) : R.rotInv (R.rot d) = d := by
  simp [RSys.rot, RSys.rotInv, R.twin_twin, R.prev_next]

lemma reach_rot_rinv (d e : D) : Reach R.rot (R.rotInv d) e ↔ Reach R.rot d e :=
  (reach_congr (rot_per' R) ⟨1, rot_rinv R d⟩ e).symm
lemma reach_rot_rot (d e : D) : Reach R.rot (R.rot d) e ↔ Reach R.rot d e :=
  reach_congr (rot_per' R) ⟨1, rfl⟩ e
lemma reach_nx_nx (d e : D) : Reach R.next (R.next d) e ↔ Reach R.next d e :=
  reach_congr R.next_per ⟨1, rfl⟩ e
lemma reach_nx_pv (d e : D) : Reach R.next (R.prev d) e ↔ Reach R.next d e :=
  (reach_congr R.next_per ⟨1, R.next_prev d⟩ e).symm

lemma nb_eq : (navOf R).nb = R.nbr := rfl

lemma mem_cells (k : Kind) (d : D) (c : Cell D) : c ∈ (navOf R).cells k d ↔ R.Mem k d c := by
  obtain ⟨e, i, j⟩ := c
  have h1 : ∀ d, e ∈ cyc (navOf R).rot d ↔ ∃ n, R.rot^[n] d = e := fun d =>
    mem_cyc (per_pos (rot_per' R d))
  have h2 : ∀ d, e ∈ cyc (navOf R).nx d ↔ ∃ n, R.next^[n] d = e := fun d =>
    mem_cyc (per_pos (R.next_per d))
  cases k <;> simp only [Nav.cells, RSys.Mem, mem_grid, Finset.mem_union, h1, h2,
    Finset.mem_insert, Finset.mem_singleton]
  all_goals (dsimp only [navOf, Nav.rot]; try tauto)

/-- The patch at a slot. -/
abbrev pat (l s : Fin 3) (c : Cell D) : Finset (Cell D) := (navOf R).pat l s c

lemma pat_some {l s : Fin 3} {c : Cell D} {k : Kind} {t : Stp}
    (h : slot l s c.2.1 c.2.2 = some (k, t)) (c' : Cell D) :
    c' ∈ pat R l s c ↔ R.Mem k ((navOf R).go t c.1) c' := by
  simp only [pat, Nav.pat, h, mem_cells]

lemma pat_none {l s : Fin 3} {c : Cell D} (h : slot l s c.2.1 c.2.2 = none) :
    pat R l s c = ∅ := by simp [pat, Nav.pat, h]

/-- Canonical description of co-membership. -/
def Same (l s : Fin 3) : Cell D → Cell D → Prop
  | (d, i, j), (e, i', j') =>
    match slot l s i j with
    | some (k, t) => R.Mem k ((navOf R).go t d) (e, i', j')
    | none => False

lemma mem_pat (l s : Fin 3) (c c' : Cell D) : c' ∈ pat R l s c ↔ Same R l s c c' := by
  obtain ⟨d, i, j⟩ := c
  obtain ⟨e, i', j'⟩ := c'
  simp only [pat, Nav.pat, Same]
  rcases slot l s i j with _ | ⟨k, t⟩
  · simp
  · exact mem_cells R _ _ _

end Laws

/-! ### Local geometry -/

/-- The family in slot `X` of level `0`. -/
def fam : Fin 3 → Fam3 := ![.node, .edge, .face]

/-- First family of a pair. -/
def pa : Fin 3 → Fin 3 := ![0, 1, 0]
/-- Second family of a pair. -/
def pb : Fin 3 → Fin 3 := ![1, 2, 2]
/-- The family outside a pair. -/
def po : Fin 3 → Fin 3 := ![2, 0, 1]

/-- Family `X` occurs in slot `s` of level `l`. -/
def has (l s X : Fin 3) : Bool :=
  if l = 0 then s = X else if l = 1 then (pa s = X || pb s = X) else true

/-- The cutoff of `X` does not vanish on side `t` of `(i, j)`. -/
def nz (X : Fin 3) (i j t : Fin 4) : Bool :=
  ownerAt i j (sideLo t) = fam X || ownerAt i j (sideHi t) = fam X

/-- Moves between neighbouring darts. -/
inductive Mv | h | rot | nx | pv | ri
  deriving DecidableEq

/-- Local form of the adjacency. -/
def loc (i j t : Fin 4) : Mv × (Fin 4 × Fin 4) × Fin 4 :=
  if t = 0 then (if j = 0 then (.rot, (0, i), 3) else (.h, (i, j - 1), 2))
  else if t = 1 then (if i = 3 then (.nx, (j, 3), 2) else (.h, (i + 1, j), 3))
  else if t = 2 then (if j = 3 then (.pv, (3, i), 1) else (.h, (i, j + 1), 0))
  else (if i = 0 then (.ri, (j, 0), 0) else (.h, (i - 1, j), 1))

def Mv.ap {D : Type} (R : RSys D) : Mv → D → D
  | .h, d => d
  | .rot, d => R.rot d
  | .nx, d => R.next d
  | .pv, d => R.prev d
  | .ri, d => R.rotInv d

lemma nbr_loc {D : Type} (R : RSys D) (d : D) (i j t : Fin 4) :
    R.nbr (d, i, j) t = (((loc i j t).1.ap R d, (loc i j t).2.1), (loc i j t).2.2) := by
  simp only [RSys.nbr, loc]
  split_ifs <;> rfl

/-- Whether the neighbour across side `t` lies in the same patch of family `X`. -/
def adj0 (X : Fin 3) (i j t : Fin 4) : Bool :=
  act 0 X i j && act 0 X (loc i j t).2.1.1 (loc i j t).2.1.2

/-- Whether the neighbour across side `t` lies in the same patch. -/
def adj (l s : Fin 3) (i j t : Fin 4) : Bool :=
  act l s i j && (List.finRange 3).all fun X => !has l s X || adj0 X i j t


lemma act_iff : ∀ (l s : Fin 3) (i j : Fin 4),
    act l s i j = true ↔ (l = 2 → s = 0) ∧ ∀ X, has l s X = true → act 0 X i j = true := by
  decide +kernel

lemma act0_iff : ∀ (X : Fin 3) (i j : Fin 4), act 0 X i j = true ↔ (fam X).mem i j := by
  decide +kernel

lemma adj_loc : ∀ (X : Fin 3) (i j t : Fin 4), adj0 X i j t = true →
    (X = 0 → (loc i j t).1 ≠ .nx ∧ (loc i j t).1 ≠ .pv) ∧
    (X = 2 → (loc i j t).1 ≠ .rot ∧ (loc i j t).1 ≠ .ri) ∧
    (X = 1 → ((loc i j t).1 = .h → (inE i j ↔ inE (loc i j t).2.1.1 (loc i j t).2.1.2)) ∧
      ((loc i j t).1 ≠ .h → (inE i j ↔ ((loc i j t).1 = .rot ∨ (loc i j t).1 = .nx)) ∧
        (inE (loc i j t).2.1.1 (loc i j t).2.1.2 ↔ ((loc i j t).1 = .ri ∨ (loc i j t).1 = .pv)))) := by
  decide +kernel

lemma nz_adj : ∀ (X : Fin 3) (i j t : Fin 4), nz X i j t = true → adj0 X i j t = true := by
  decide +kernel

lemma own_loc : ∀ (i j t : Fin 4),
    ownerAt (loc i j t).2.1.1 (loc i j t).2.1.2 (sideLo (loc i j t).2.2) = ownerAt i j (sideLo t) ∧
    ownerAt (loc i j t).2.1.1 (loc i j t).2.1.2 (sideHi (loc i j t).2.2) = ownerAt i j (sideHi t) := by
  decide +kernel


lemma slot_cases : ∀ (l s : Fin 3) (i j : Fin 4), slot l s i j =
    if act l s i j then
      some (if l = 0 then
        (if s = 0 then (.N, .here) else if s = 1 then (.E, if inE i j then .here else .back)
          else (.F, .here))
      else if l = 1 then
        (if s = 0 then (.NE, if inE i j then .here else .rinv)
          else if s = 1 then (.EF, if inE i j then .here else .back) else (.NF, .here))
      else (if inE i j then (.T, .here) else (.U, .here)))
    else none := by
  decide +kernel

section Laws2
variable {D : Type} [DecidableEq D] (R : RSys D)

/-- The dart whose edge is nearest to `(d, i, j)`. -/
def eb (d : D) (i j : Fin 4) : D := if inE i j then d else R.prev d

/-- The base of the pair `NE` at `(d, i, j)`. -/
def nb' (d : D) (i j : Fin 4) : D := if inE i j then d else R.rotInv d

/-- The orbit of `a` as a key. -/
def ok {D : Type} (f : D → D) (a : D) : Set D := {e | Reach f a e}

/-- Keys of slots. -/
def Key (l s : Fin 3) (c : Cell D) : Set D × Bool :=
  if l = 0 then
    (if s = 0 then (ok R.rot c.1, true)
     else if s = 1 then ({eb R c.1 c.2.1 c.2.2, R.twin (eb R c.1 c.2.1 c.2.2)}, true)
     else (ok R.next c.1, true))
  else if l = 1 then
    (if s = 0 then ({nb' R c.1 c.2.1 c.2.2}, true)
     else if s = 1 then ({eb R c.1 c.2.1 c.2.2}, true) else ({c.1}, true))
  else ({c.1}, decide (inE c.2.1 c.2.2))

lemma pair_eq_iff (a b : D) : ({a, R.twin a} : Set D) = {b, R.twin b} ↔ a = b ∨ a = R.twin b := by
  constructor
  · intro h
    have : a ∈ ({b, R.twin b} : Set D) := h ▸ Set.mem_insert _ _
    simpa using this
  · rintro (rfl | rfl)
    · rfl
    · rw [R.twin_twin, Set.pair_comm]

lemma orbkey_eq_iff {f : D → D} (hf : ∀ x, ∃ k, 0 < k ∧ f^[k] x = x) (a b : D) :
    ok f a = ok f b ↔ ∃ n, f^[n] b = a := by
  constructor
  · intro h
    have : a ∈ ok f b := h ▸ Reach.refl f a
    exact this
  · intro h; unfold ok; ext e; exact reach_congr hf h e

lemma eq_pv (a b : D) : R.prev a = b ↔ a = R.next b :=
  ⟨fun h => by rw [← h, R.next_prev], fun h => by rw [h, R.prev_next]⟩
lemma eq_ri (a b : D) : R.rotInv a = b ↔ a = R.rot b :=
  ⟨fun h => by rw [← h, rot_rinv], fun h => by rw [h, rinv_rot]⟩

lemma inE'_of2 : ∀ i j : Fin 4, act 2 0 i j = true →
    (inE' i j ↔ ¬ inE i j) ∧ inN i j ∧ inF i j := by decide +kernel
lemma act_NF : ∀ i j : Fin 4, act 1 2 i j = true ↔ inN i j ∧ inF i j := by decide +kernel
lemma act_N : ∀ i j : Fin 4, act 0 0 i j = true ↔ inN i j := by decide +kernel
lemma act_F : ∀ i j : Fin 4, act 0 2 i j = true ↔ inF i j := by decide +kernel
lemma act_E : ∀ i j : Fin 4, act 0 1 i j = true ↔ inE i j ∨ inE' i j := by decide +kernel
lemma act_NE : ∀ i j : Fin 4, act 1 0 i j = true ↔ inN i j ∧ (inE i j ∨ inE' i j) := by
  decide +kernel
lemma act_EF : ∀ i j : Fin 4, act 1 1 i j = true ↔ inF i j ∧ (inE i j ∨ inE' i j) := by
  decide +kernel
lemma act_T : ∀ i j : Fin 4, act 2 0 i j = true ↔ inN i j ∧ inF i j ∧ (inE i j ∨ inE' i j) := by
  decide +kernel
lemma not_both : ∀ i j : Fin 4, inE i j → ¬ inE' i j := by decide +kernel

lemma fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

/-- Co-membership is equality of keys. -/
lemma same_iff (l s : Fin 3) (c c' : Cell D) :
    Same R l s c c' ↔ act l s c.2.1 c.2.2 = true ∧ act l s c'.2.1 c'.2.2 = true ∧
      Key R l s c' = Key R l s c := by
  obtain ⟨d, i, j⟩ := c
  obtain ⟨e, i', j'⟩ := c'
  simp only [Same, slot_cases l s i j]
  by_cases hc : act l s i j = true
  swap
  · simp [hc]
  simp only [hc, if_true, true_and, Key]
  have hne := not_both i' j'
  rcases fin3 l with rfl | rfl | rfl <;> rcases fin3 s with rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, Prod.mk.injEq, and_true]
  · simp [Nav.go, RSys.Mem, orbkey_eq_iff (rot_per' R), act_N, and_comm]
  · have : (navOf R).go (if inE i j then .here else .back) d = eb R d i j := by
      unfold eb; split_ifs <;> rfl
    simp only [this, RSys.Mem, pair_eq_iff, act_E]
    by_cases h : inE i' j'
    · simp [eb, h, hne h]
    · simp [eb, h, eq_pv]; tauto
  · simp [Nav.go, RSys.Mem, orbkey_eq_iff R.next_per, act_F, and_comm]
  · have : (navOf R).go (if inE i j then .here else .rinv) d = nb' R d i j := by
      unfold nb'; split_ifs <;> rfl
    simp only [this, RSys.Mem, act_NE, Set.singleton_eq_singleton_iff]
    by_cases h : inE i' j'
    · simp [nb', h, hne h]
    · simp [nb', h, eq_ri]; tauto
  · have : (navOf R).go (if inE i j then .here else .back) d = eb R d i j := by
      unfold eb; split_ifs <;> rfl
    simp only [this, RSys.Mem, act_EF, Set.singleton_eq_singleton_iff]
    by_cases h : inE i' j'
    · simp [eb, h, hne h]
    · simp [eb, h, eq_pv]; tauto
  · simp [Nav.go, RSys.Mem, act_NF, and_comm]
  · have h2 := (inE'_of2 i j hc).1
    by_cases h : inE i j
    · by_cases h' : inE i' j' <;> simp [Nav.go, RSys.Mem, act_T, h, h', hne] <;> tauto
    · by_cases h' : inE i' j' <;> simp [Nav.go, RSys.Mem, act_T, h, h', hne] <;> tauto
  · exact absurd ((act_iff 2 1 i j).1 hc).1 (by simp)
  · exact absurd ((act_iff 2 2 i j).1 hc).1 (by simp)

end Laws2


lemma adj_iff : ∀ (l s : Fin 3) (i j t : Fin 4), adj l s i j t = true ↔
    act l s i j = true ∧ ∀ X, has l s X = true → adj0 X i j t = true := by
  decide +kernel

lemma adj0_iff (X : Fin 3) (i j t : Fin 4) : adj0 X i j t = true ↔
    act 0 X i j = true ∧ act 0 X (loc i j t).2.1.1 (loc i j t).2.1.2 = true := by
  simp [adj0]

lemma adj_one : ∀ (s : Fin 3) (i j t : Fin 4), adj 1 s i j t = true →
    (loc i j t).1 = .h ∨ (s = 0 ∧ ((loc i j t).1 = .rot ∨ (loc i j t).1 = .ri)) ∨
      (s = 1 ∧ ((loc i j t).1 = .nx ∨ (loc i j t).1 = .pv)) := by
  decide +kernel

lemma adj_two : ∀ (s : Fin 3) (i j t : Fin 4), adj 2 s i j t = false := by decide +kernel

section Laws3
variable {D : Type} [DecidableEq D] (R : RSys D)

lemma self_mem_pat (l s : Fin 3) (c : Cell D) :
    c ∈ pat R l s c ↔ act l s c.2.1 c.2.2 = true := by
  rw [mem_pat, same_iff]; simp

lemma pat_eq {l s : Fin 3} {c c' : Cell D} (h : c' ∈ pat R l s c) : pat R l s c' = pat R l s c := by
  rw [mem_pat, same_iff] at h
  ext x
  simp only [mem_pat, same_iff, h.1, h.2.1, h.2.2]

lemma pat_empty {l s : Fin 3} {c : Cell D} (h : ¬ act l s c.2.1 c.2.2 = true) :
    pat R l s c = ∅ := by
  ext x; simp [mem_pat, same_iff, h]

lemma exists_kind {l s : Fin 3} {c : Cell D} (h : act l s c.2.1 c.2.2 = true) :
    ∃ k d, ∀ x, x ∈ pat R l s c ↔ R.Mem k d x := by
  unfold act at h
  obtain ⟨⟨k, t⟩, e⟩ := Option.isSome_iff_exists.1 h
  exact ⟨k, _, pat_some R e⟩

lemma key0 (X : Fin 3) (d : D) (i j : Fin 4) : Key R 0 X (d, i, j) =
    if X = 0 then (ok R.rot d, true)
    else if X = 1 then ({eb R d i j, R.twin (eb R d i j)}, true)
    else (ok R.next d, true) := rfl

lemma key1 (s : Fin 3) (d : D) (i j : Fin 4) : Key R 1 s (d, i, j) =
    if s = 0 then ({nb' R d i j}, true)
    else if s = 1 then ({eb R d i j}, true) else ({d}, true) := rfl

lemma rotkey_eq {a b : D} (h : Reach R.rot b a) : ok R.rot a = ok R.rot b :=
  (orbkey_eq_iff (rot_per' R) a b).2 h
lemma nxkey_eq {a b : D} (h : Reach R.next b a) :
    ok R.next a = ok R.next b := (orbkey_eq_iff R.next_per a b).2 h

lemma reach_nb' (d : D) (i j : Fin 4) : Reach R.rot (nb' R d i j) d := by
  unfold nb'; split_ifs
  · exact Reach.refl _ _
  · exact ⟨1, rot_rinv R d⟩
lemma reach_eb (d : D) (i j : Fin 4) : Reach R.next (eb R d i j) d := by
  unfold eb; split_ifs
  · exact Reach.refl _ _
  · exact ⟨1, R.next_prev d⟩

@[simp] lemma pv_rot (d : D) : R.prev (R.rot d) = R.twin d := R.prev_next _
@[simp] lemma ri_nx (d : D) : R.rotInv (R.next d) = R.twin d := by simp [RSys.rotInv, R.prev_next]

lemma eb_nb' (d : D) (i j : Fin 4) :
    ({eb R d i j, R.twin (eb R d i j)} : Set D) = {nb' R d i j, R.twin (nb' R d i j)} := by
  unfold eb nb'; split_ifs
  · rfl
  · exact (pair_eq_iff R _ _).2 (Or.inr (R.twin_twin _).symm)

/-- Nesting of keys. -/
lemma key_nest (l s X : Fin 3) (c c' : Cell D) (hX : has l s X = true)
    (h : Key R l s c' = Key R l s c) : Key R 0 X c' = Key R 0 X c := by
  obtain ⟨d, i, j⟩ := c
  obtain ⟨e, i', j'⟩ := c'
  rcases fin3 l with rfl | rfl | rfl
  · have : s = X := by simpa [has] using hX
    rwa [← this]
  · rw [key1, key1] at h
    rw [key0, key0]
    rcases fin3 s with rfl | rfl | rfl <;> rcases fin3 X with rfl | rfl | rfl <;>
      simp [has, pa, pb] at hX h ⊢
    · rw [rotkey_eq R (reach_nb' R e i' j'), rotkey_eq R (reach_nb' R d i j), h]
    · rw [eb_nb', eb_nb' R d, h]
    · rw [h]
    · rw [nxkey_eq R (reach_eb R e i' j'), nxkey_eq R (reach_eb R d i j), h]
    · rw [h]
    · rw [h]
  · simp only [Key, Fin.reduceEq, if_false, Prod.mk.injEq, decide_eq_decide,
      Set.singleton_eq_singleton_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp [key0, eb, h]

lemma pat_nest {l s X : Fin 3} (hX : has l s X = true) {c c' : Cell D}
    (h : c' ∈ pat R l s c) : c' ∈ pat R 0 X c := by
  rw [mem_pat, same_iff] at h ⊢
  exact ⟨((act_iff _ _ _ _).1 h.1).2 X hX, ((act_iff _ _ _ _).1 h.2.1).2 X hX,
    key_nest R l s X c c' hX h.2.2⟩

lemma pat_nest2 (s : Fin 3) {c c' : Cell D} (h : c' ∈ pat R 2 0 c) : c' ∈ pat R 1 s c := by
  rw [mem_pat, same_iff] at h ⊢
  have a1 : ∀ i j, act 2 0 i j = true → act 1 s i j = true := fun i j hi =>
    (act_iff 1 s i j).2 ⟨by simp, fun X _ => ((act_iff _ _ _ _).1 hi).2 X rfl⟩
  refine ⟨a1 _ _ h.1, a1 _ _ h.2.1, ?_⟩
  obtain ⟨d, i, j⟩ := c
  obtain ⟨e, i', j'⟩ := c'
  have h3 := h.2.2
  simp only [Key, Fin.reduceEq, if_false, Prod.mk.injEq, decide_eq_decide,
    Set.singleton_eq_singleton_iff] at h3
  obtain ⟨rfl, h3⟩ := h3
  simp only [key1, eb, nb', h3]

end Laws3


section Laws4
variable {D : Type} [DecidableEq D] (R : RSys D)

lemma adj0_key (X : Fin 3) (d : D) (i j t : Fin 4) (h : adj0 X i j t = true) :
    Key R 0 X (R.nbr (d, i, j) t).1 = Key R 0 X (d, i, j) := by
  obtain ⟨h0, h2, h1⟩ := adj_loc X i j t h
  rw [nbr_loc]
  generalize loc i j t = L at *
  obtain ⟨m, ⟨i', j'⟩, t'⟩ := L
  simp only at h0 h2 h1 ⊢
  rw [key0, key0]
  rcases fin3 X with rfl | rfl | rfl <;> simp only [Fin.reduceEq, if_true, if_false,
    Prod.mk.injEq, and_true]
  · obtain ⟨a, b⟩ := h0 rfl
    cases m
    · rfl
    · exact rotkey_eq R ⟨1, rfl⟩
    · exact absurd rfl a
    · exact absurd rfl b
    · exact (rotkey_eq R ⟨1, rot_rinv R d⟩).symm
  · obtain ⟨a, b⟩ := h1 rfl
    rw [pair_eq_iff]
    by_cases hm : m = .h
    · subst hm; left; simp only [eb, Mv.ap, a rfl]
    have b := b hm
    cases m <;> simp at b hm <;> simp [eb, Mv.ap, b, R.prev_next, RSys.rotInv]
  · obtain ⟨a, b⟩ := h2 rfl
    cases m
    · rfl
    · exact absurd rfl a
    · exact nxkey_eq R ⟨1, rfl⟩
    · exact (nxkey_eq R ⟨1, R.next_prev d⟩).symm
    · exact absurd rfl b

lemma mem_pat_nbr0 (X : Fin 3) (c : Cell D) (t : Fin 4) :
    (R.nbr c t).1 ∈ pat R 0 X c ↔ adj0 X c.2.1 c.2.2 t = true := by
  obtain ⟨d, i, j⟩ := c
  rw [mem_pat, same_iff]
  constructor
  · rintro ⟨a, b, -⟩
    rw [nbr_loc] at b
    exact (adj0_iff _ _ _ _).2 ⟨a, b⟩
  · intro h
    refine ⟨((adj0_iff _ _ _ _).1 h).1, ?_, adj0_key R X d i j t h⟩
    rw [nbr_loc]; exact ((adj0_iff _ _ _ _).1 h).2

lemma adj1_key (s : Fin 3) (d : D) (i j t : Fin 4) (h : adj 1 s i j t = true) :
    Key R 1 s (R.nbr (d, i, j) t).1 = Key R 1 s (d, i, j) := by
  have h' := adj_one s i j t h
  have hE : s ≠ 2 → adj0 1 i j t = true := fun hs => ((adj_iff _ _ _ _ _).1 h).2 1 (by
    rcases fin3 s with rfl | rfl | rfl <;> simp_all [has, pa, pb])
  rw [nbr_loc]
  by_cases hs : s = 2
  · subst hs
    have : (loc i j t).1 = .h := by simpa using h'
    simp only [key1, this, Mv.ap]; rfl
  obtain ⟨a, b⟩ := (adj_loc 1 i j t (hE hs)).2.2 rfl
  generalize loc i j t = L at *
  obtain ⟨m, ⟨i', j'⟩, t'⟩ := L
  simp only at h' a b ⊢
  rw [key1, key1]
  by_cases hm : m = .h
  · subst hm; simp only [eb, nb', Mv.ap, a rfl]
  have b := b hm
  simp only [hm, false_or] at h'
  rcases h' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    simp at b <;> simp [eb, nb', Mv.ap, b, R.prev_next]

lemma mem_pat_nbr (l s : Fin 3) (c : Cell D) (t : Fin 4) :
    (R.nbr c t).1 ∈ pat R l s c ↔ adj l s c.2.1 c.2.2 t = true := by
  rw [adj_iff]
  constructor
  · intro h
    exact ⟨((same_iff R l s c _).1 ((mem_pat R l s c _).1 h)).1,
      fun X hX => (mem_pat_nbr0 R X c t).1 (pat_nest R hX h)⟩
  · intro h
    have h' := (adj_iff _ _ _ _ _).2 h
    obtain ⟨d, i, j⟩ := c
    rcases fin3 l with rfl | rfl | rfl
    · exact (mem_pat_nbr0 R s _ t).2 (h.2 s (by simp [has]))
    · rw [mem_pat, same_iff]
      refine ⟨h.1, ?_, adj1_key R s d i j t h'⟩
      rw [nbr_loc]
      exact (act_iff 1 s _ _).2 ⟨by simp, fun X hX => ((adj0_iff _ _ _ _).1 (h.2 X hX)).2⟩
    · rw [adj_two] at h'; exact absurd h' (by simp)

end Laws4


lemma card_disj {D : Type} [DecidableEq D] (A B : Finset D) (P Q : Fin 4 → Fin 4 → Prop)
    [∀ i j, Decidable (P i j)] [∀ i j, Decidable (Q i j)] (h : ∀ i j, P i j → ¬ Q i j) :
    (grid A P ∪ grid B Q).card = A.card * (Finset.univ.filter fun c : Fin 4 × Fin 4 => P c.1 c.2).card
      + B.card * (Finset.univ.filter fun c : Fin 4 × Fin 4 => Q c.1 c.2).card := by
  rw [Finset.card_union_of_disjoint, card_grid, card_grid]
  rw [Finset.disjoint_left]
  intro c h1 h2
  exact h _ _ (mem_grid.1 h1).2 (mem_grid.1 h2).2

lemma cnt : (Finset.univ.filter fun c : Fin 4 × Fin 4 => inN c.1 c.2).card = 9 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inF c.1 c.2).card = 9 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inE c.1 c.2).card = 4 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inE' c.1 c.2).card = 4 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inN c.1 c.2 ∧ inE c.1 c.2).card = 2 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inN c.1 c.2 ∧ inE' c.1 c.2).card = 2 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inF c.1 c.2 ∧ inE c.1 c.2).card = 2 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inF c.1 c.2 ∧ inE' c.1 c.2).card = 2 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inN c.1 c.2 ∧ inF c.1 c.2).card = 4 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inN c.1 c.2 ∧ inF c.1 c.2 ∧ inE c.1 c.2).card = 1 ∧
    (Finset.univ.filter fun c : Fin 4 × Fin 4 => inN c.1 c.2 ∧ inF c.1 c.2 ∧ inE' c.1 c.2).card = 1 := by
  decide +kernel

lemma cnt_act (s : Fin 3) (r : ℝ) :
    (∑ c : Fin 4 × Fin 4, if act 0 s c.1 c.2 = true then r else 0) = (if s = 1 then 8 else 9) * r ∧
    (∑ c : Fin 4 × Fin 4, if act 1 s c.1 c.2 = true then r else 0) = 4 * r ∧
    (∑ c : Fin 4 × Fin 4, if act 2 s c.1 c.2 = true then r else 0) = (if s = 0 then 2 else 0) * r := by
  have h : ∀ l : Fin 3, (∑ c : Fin 4 × Fin 4, if act l s c.1 c.2 = true then r else 0) =
      (Finset.univ.filter fun c : Fin 4 × Fin 4 => act l s c.1 c.2 = true).card * r := by
    intro l; rw [← Finset.sum_filter]; simp
  have k : ∀ s : Fin 3,
      (Finset.univ.filter fun c : Fin 4 × Fin 4 => act 0 s c.1 c.2 = true).card = (if s = 1 then 8 else 9) ∧
      (Finset.univ.filter fun c : Fin 4 × Fin 4 => act 1 s c.1 c.2 = true).card = 4 ∧
      (Finset.univ.filter fun c : Fin 4 × Fin 4 => act 2 s c.1 c.2 = true).card = (if s = 0 then 2 else 0) := by
    decide +kernel
  rw [h, h, h, (k s).1, (k s).2.1, (k s).2.2]
  split_ifs <;> simp

section Card
variable {D : Type} [DecidableEq D] (R : RSys D)

/-- Size of the patches in slot `s` of level `l` near `d`. -/
def psize (l s : Fin 3) (d : D) : ℕ :=
  if l = 0 then (if s = 0 then minimalPeriod R.rot d * 9 else if s = 1 then 16
    else minimalPeriod R.next d * 9)
  else if l = 1 then 4 else 1

lemma card_pat (l s : Fin 3) (d : D) (i j : Fin 4) (hc : act l s i j = true) :
    (pat R l s (d, i, j)).card = psize R l s d := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := cnt
  simp only [pat, Nav.pat, slot_cases l s i j, hc, if_true, psize]
  rcases fin3 l with rfl | rfl | rfl <;> rcases fin3 s with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, if_true, if_false, Nav.cells]
  · rw [card_grid, c1, card_cyc]; rfl
  · rw [card_disj _ _ _ _ not_both, c3, c4]
    have : ∀ a : D, ({a, R.twin a} : Finset D).card = 2 ∧
        ({R.next a, R.next (R.twin a)} : Finset D).card = 2 := fun a =>
      ⟨Finset.card_pair (R.twin_ne a).symm, Finset.card_pair fun e =>
        R.twin_ne a (by simpa [R.prev_next] using (congrArg R.prev e).symm)⟩
    simp only [navOf, this]
  · rw [card_grid, c2, card_cyc]; rfl
  · rw [card_disj _ _ _ _ fun i j h h' => not_both i j h.2 h'.2, c5, c6]; simp
  · rw [card_disj _ _ _ _ fun i j h h' => not_both i j h.2 h'.2, c7, c8]; simp
  · rw [card_grid, c9]; simp
  · split_ifs <;> simp only [Nav.cells, card_grid, c10, c11] <;> simp
  · exact absurd ((act_iff 2 1 i j).1 hc).1 (by simp)
  · exact absurd ((act_iff 2 2 i j).1 hc).1 (by simp)

/-- The share of the patches of level `l` carried by `d`. -/
def share (l : Fin 3) (d : D) : ℝ :=
  ∑ c : Fin 4 × Fin 4, ∑ s : Fin 3, 1 / ((pat R l s (d, c)).card : ℝ)

lemma share_eq (l s : Fin 3) (d : D) :
    (∑ c : Fin 4 × Fin 4, 1 / ((pat R l s (d, c)).card : ℝ)) =
      ∑ c : Fin 4 × Fin 4, if act l s c.1 c.2 = true then 1 / (psize R l s d : ℝ) else 0 := by
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [card_pat R l s d c.1 c.2 h]
  · rw [pat_empty R h]; simp

lemma share_sum (d : D) : share R 0 d - share R 1 d + share R 2 d =
    1 / (minimalPeriod R.rot d : ℝ) + 1 / (minimalPeriod R.next d : ℝ) - 1 / 2 := by
  unfold share
  rw [Finset.sum_comm, Finset.sum_comm (f := fun c s => 1 / ((pat R 1 s (d, c)).card : ℝ)),
    Finset.sum_comm (f := fun c s => 1 / ((pat R 2 s (d, c)).card : ℝ))]
  simp only [share_eq, Fin.sum_univ_three, (cnt_act _ _).1, (cnt_act _ _).2.1, (cnt_act _ _).2.2,
    psize, Fin.reduceEq, if_true, if_false]
  push_cast
  ring

end Card

end GapLabelling.Arith.Dat
end
end
