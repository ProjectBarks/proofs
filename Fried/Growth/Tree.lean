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

public import Fried.Growth.Walk

/-! A combinatorial covering of the 1-skeleton modelled on the Bass–Serre tree of the splitting
along the horizontal cylinders. Positive walks travel along geodesics of this tree. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Function

noncomputable section

variable {A B Q : Type}

/-- A combinatorial covering of the 1-skeleton with fiber `U`. -/
structure Sys {A B Q : Type} (G : HalfGluing A B Q) (U : Type) where
  mv : Ed Q → Equiv.Perm U
  mv_rev : ∀ e u, mv (rev G e) (mv e u) = u
  sq : ∀ x u, mv (true, G.right x) (mv (false, x) u) = mv (false, G.up x) (mv (true, x) u)

/-- Run a walk. -/
def Sys.run {G : HalfGluing A B Q} {U : Type} (C : Sys G U) (l : List (Ed Q)) (u : U) : U :=
  l.foldl (fun u e => C.mv e u) u

section
variable {G : HalfGluing A B Q} {U : Type} (C : Sys G U)
@[simp] lemma Sys.run_nil (u : U) : C.run [] u = u := rfl
@[simp] lemma Sys.run_cons (e : Ed Q) (l : List (Ed Q)) (u : U) :
    C.run (e :: l) u = C.run l (C.mv e u) := rfl
@[simp] lemma Sys.run_append (l l' : List (Ed Q)) (u : U) :
    C.run (l ++ l') u = C.run l' (C.run l u) := List.foldl_append
end

/-- `l` is a positive walk from the lower left corner of `x` to that of `y`. -/
def Pos (G : HalfGluing A B Q) : Fr Q → List (Ed Q) → Fr Q → Prop
  | x, [], y => x = y
  | x, e :: l, y => e.2 = x ∧ Pos G (nxt G e) l y

variable {G : HalfGluing A B Q}

lemma Pos.append {x y z : Fr Q} {l l' : List (Ed Q)} (h : Pos G x l y) (h' : Pos G y l' z) :
    Pos G x (l ++ l') z := by
  induction l generalizing x with
  | nil => cases h; exact h'
  | cons e l ih => exact ⟨h.1, ih h.2⟩

lemma pos_range (d : Bool) (x : Fr Q) (n : ℕ) :
    Pos G x ((List.range n).map fun i => (d, (fwd G d)^[i] x)) ((fwd G d)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    exact ih.append ⟨rfl, by simp [Pos, nxt, iterate_succ_apply']⟩

lemma pos_lap (d : Bool) (x : Fr Q) : Pos G x (lap G d x) x := by
  simpa [lap, iterate_per'] using pos_range (G := G) d x (per' G d x)

lemma Pos.flatMap_tw {x y : Fr Q} {l : List (Ed Q)} (h : Pos G x l y) (v : A ⊕ B) :
    Pos G x (l.flatMap (tw G v)) y := by
  induction l generalizing x with
  | nil => exact h
  | cons e l ih =>
    obtain ⟨rfl, h⟩ := h
    rw [List.flatMap_cons]
    refine Pos.append ?_ (ih h)
    unfold tw; split_ifs
    · exact (pos_lap _ _).append ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-! ### Positions along horizontal edges -/

/-- Reverse of the horizontal edge. -/
def hr (G : HalfGluing A B Q) (x : Fr Q) : Fr Q := halfTurn (G.up.symm x)
/-- Reverse of the vertical edge. -/
def vr (G : HalfGluing A B Q) (x : Fr Q) : Fr Q := halfTurn (G.right.symm x)

@[simp] lemma hr_hr (x : Fr Q) : hr G (hr G x) = x := congrArg Prod.snd (rev_rev (G := G) (false, x))
@[simp] lemma vr_vr (x : Fr Q) : vr G (vr G x) = x := congrArg Prod.snd (rev_rev (G := G) (true, x))
lemma right_vr (x : Fr Q) : G.right (vr G x) = vr G (G.right.symm x) := by
  rw [vr, vr, G.right_turn]
lemma left_vr (x : Fr Q) : G.right.symm (vr G x) = vr G (G.right x) := by
  rw [Equiv.symm_apply_eq, right_vr, Equiv.symm_apply_apply]
lemma up_ne_vr (x : Fr Q) : G.up x ≠ vr G x := fun h => G.noBigon (G.up x) (by
  have h1 := left_vr (G := G) x
  have h2 := bwd_turn (G := G) true x
  simp only [fwd] at h2
  nth_rw 1 [h]; rw [h1, vr, Equiv.symm_apply_apply, h2, halfTurn_halfTurn])
lemma hr_left_vr (x : Fr Q) : hr G (G.right.symm (vr G x)) = G.up x := by
  rw [left_vr, vr, Equiv.symm_apply_apply, hr]
  have := bwd_turn (G := G) true x
  simp only [fwd] at this
  rw [this, halfTurn_halfTurn]

lemma right_ne_hr (x : Fr Q) : G.right x ≠ hr G x := fun h => G.noBigon (G.right x) (by
  rw [Equiv.symm_apply_apply]; exact h.symm)

/-- Reduced words in horizontal edges, the last edge first. -/
def Red (G : HalfGluing A B Q) (l : List (Fr Q)) : Prop := l.IsChain fun a b => hr G a ≠ b

open Classical in
def push (G : HalfGluing A B Q) (x : Fr Q) : List (Fr Q) → List (Fr Q)
  | [] => [x]
  | a :: l => if a = hr G x then l else x :: a :: l

lemma push_of_eq (x : Fr Q) (l : List (Fr Q)) : push G x (hr G x :: l) = l := by simp [push]
lemma push_of_ne {x : Fr Q} {l : List (Fr Q)} (h : l.head? ≠ some (hr G x)) :
    push G x l = x :: l := by
  rcases l with _ | ⟨a, l⟩
  · rfl
  · simp at h; simp [push, h]

lemma push_red (x : Fr Q) {l : List (Fr Q)} (h : Red G l) : Red G (push G x l) := by
  by_cases e : l.head? = some (hr G x)
  · obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 e
    rw [push_of_eq]; exact List.IsChain.tail h
  · rw [push_of_ne e]
    rcases l with _ | ⟨a, l⟩
    · exact .singleton _
    · exact List.IsChain.cons_cons (fun e' => e (by rw [e']; rfl)) h

lemma push_push (x : Fr Q) {l : List (Fr Q)} (h : Red G l) : push G (hr G x) (push G x l) = l := by
  by_cases e : l.head? = some (hr G x)
  · obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 e
    rw [push_of_eq, push_of_ne]
    rintro e'
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 e'
    exact (List.isChain_cons_cons.1 h).1 rfl
  · rw [push_of_ne e]
    simpa using push_of_eq (G := G) (hr G x) l

/-- A position in the tree of horizontal edges. -/
def Wd (G : HalfGluing A B Q) : Type := {l : List (Fr Q) // Red G l}

def wd0 (G : HalfGluing A B Q) : Wd G := ⟨[], List.isChain_nil⟩

/-- Move along the horizontal edge `x`. -/
def step (G : HalfGluing A B Q) (x : Fr Q) (l : Wd G) : Wd G := ⟨push G x l.1, push_red x l.2⟩

@[simp] lemma step_step (x : Fr Q) (l : Wd G) : step G (hr G x) (step G x l) = l :=
  Subtype.ext (push_push x l.2)
@[simp] lemma step_step' (x : Fr Q) (l : Wd G) : step G x (step G (hr G x) l) = l := by
  simpa using step_step (G := G) (hr G x) l

/-! ### Lines -/

/-- A place to cross upward inside one vertex of the tree. -/
abbrev Port (G : HalfGluing A B Q) := Wd G × Fr Q

variable (G) in
/-- Slide one cell to the right. -/
def sl : Equiv.Perm (Port G) where
  toFun p := (step G p.2 p.1, G.right p.2)
  invFun p := (step G (hr G (G.right.symm p.2)) p.1, G.right.symm p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] lemma sl_apply (p : Port G) : sl G p = (step G p.2 p.1, G.right p.2) := rfl
@[simp] lemma sl_symm_apply (p : Port G) :
    (sl G).symm p = (step G (hr G (G.right.symm p.2)) p.1, G.right.symm p.2) := rfl

lemma zpow_pred_apply {α : Type} (f : Equiv.Perm α) (k : ℤ) (a : α) :
    (f ^ (k - 1)) a = f.symm ((f ^ k) a) := by
  rw [eq_comm, Equiv.symm_apply_eq, ← zpow_succ_apply, sub_add_cancel]

lemma zpow_sl_snd (k : ℤ) (p : Port G) : ((sl G ^ k) p).2 = (G.right ^ k) p.2 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_succ_apply, zpow_succ_apply, sl_apply, ih]
  | pred k ih => rw [zpow_pred_apply, zpow_pred_apply, sl_symm_apply, ih]

/-- `Grows p`: sliding right from `p` lengthens the word. -/
def Grows (p : Port G) : Prop := p.1.1.head? ≠ some (hr G p.2)

lemma sl_grow {p : Port G} (h : Grows p) : (sl G p).1.1 = p.2 :: p.1.1 := push_of_ne h
lemma sl_shrink {p : Port G} (h : ¬ Grows p) : p.1.1 = hr G p.2 :: (sl G p).1.1 := by
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 (not_not.1 h)
  change _ = _ :: push G p.2 p.1.1
  rw [hl, push_of_eq]

lemma grows_sl {p : Port G} (h : Grows p) : Grows (sl G p) := by
  rw [Grows, sl_grow h]
  intro e
  have e' : p.2 = hr G (G.right p.2) := Option.some.inj e
  exact right_ne_hr p.2 (by rw [← hr_hr (G := G) (G.right p.2), ← e'])

lemma iterate_sl_ne {n : ℕ} (hn : 0 < n) (p : Port G) : ((sl G)^[n] p).1 ≠ p.1 := by
  intro e
  let q : ℕ → Port G := fun m => (sl G)^[m] p
  have hq : ∀ m, q (m + 1) = sl G (q m) := fun m => iterate_succ_apply' _ _ _
  have inv : ∀ m, ((q (m + 1)).1.1.length + (m + 1) = p.1.1.length ∧ (q (m + 1)).1.1 <:+ p.1.1 ∧
      ¬ ((q (m + 1)).2 :: (q (m + 1)).1.1) <:+ p.1.1) ∨
      (Grows (q (m + 1)) ∧ ¬ (q (m + 1)).1.1 <:+ p.1.1) := by
    have shrink : ∀ m, (q m).1.1 <:+ p.1.1 → (q m).1.1.length + m = p.1.1.length →
        ¬ Grows (q m) → (q (m + 1)).1.1.length + (m + 1) = p.1.1.length ∧
        (q (m + 1)).1.1 <:+ p.1.1 ∧ ¬ ((q (m + 1)).2 :: (q (m + 1)).1.1) <:+ p.1.1 := by
      intro m hs hl h
      have e := sl_shrink h
      rw [← hq] at e
      rw [e] at hs hl
      refine ⟨by simp at hl; omega, (List.suffix_cons _ _).trans hs, fun hs' => ?_⟩
      have := (List.suffix_of_suffix_length_le hs hs' le_rfl)
      have h5 := (List.cons.inj (this.eq_of_length rfl)).1
      rw [hq] at h5
      exact right_ne_hr _ h5.symm
    have grow : ∀ m, Grows (q m) → ¬ ((q m).2 :: (q m).1.1) <:+ p.1.1 →
        Grows (q (m + 1)) ∧ ¬ (q (m + 1)).1.1 <:+ p.1.1 := fun m h hs => by
      rw [hq, sl_grow h]; exact ⟨grows_sl h, hs⟩
    intro m
    induction m with
    | zero =>
      by_cases h : Grows (q 0)
      · exact .inr (grow 0 h fun hs => by have := hs.length_le; simp [q] at this)
      · exact .inl (shrink 0 (List.suffix_refl _) rfl h)
    | succ m ih =>
      rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · by_cases h : Grows (q (m + 1))
        exacts [.inr (grow _ h h3), .inl (shrink _ h2 h1 h)]
      · exact .inr (grow _ h1 fun hs => h2 ((List.suffix_cons _ _).trans hs))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hw : (q (m + 1)).1 = p.1 := e
  rcases inv m with ⟨h1, -⟩ | ⟨-, h2⟩ <;> rw [hw] at *
  · omega
  · exact h2 (List.suffix_refl _)

lemma zpow_sl_fst_inj {p : Port G} {k l : ℤ} (h : ((sl G ^ k) p).1 = ((sl G ^ l) p).1) : k = l := by
  have key : ∀ {k l : ℤ}, k < l → ((sl G ^ k) p).1 = ((sl G ^ l) p).1 → False :=
    fun {k l} hlt h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
    refine iterate_sl_ne (G := G) (n := n) (by omega) ((sl G ^ k) p) ?_
    rw [← zpow_nat_apply, ← zpow_add_apply, ← hn, sub_add_cancel, h]
  rcases lt_trichotomy k l with hlt | rfl | hlt
  exacts [(key hlt h).elim, rfl, (key hlt h.symm).elim]

lemma zpow_sl_inj {p : Port G} {k l : ℤ} (h : (sl G ^ k) p = (sl G ^ l) p) : k = l :=
  zpow_sl_fst_inj (congrArg Prod.fst h)

/-- A chosen origin on the line through `p`. -/
def rt (p : Port G) : Port G := (Quotient.mk (Equiv.Perm.SameCycle.setoid (sl G)) p).out

lemma rt_same (p : Port G) : (sl G).SameCycle (rt p) p :=
  Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid (sl G)) p
lemma rt_eq {p q : Port G} (h : (sl G).SameCycle p q) : rt p = rt q := by
  unfold rt; rw [Quotient.sound (s := Equiv.Perm.SameCycle.setoid (sl G)) h]
lemma rt_iff {p q : Port G} : rt p = rt q ↔ (sl G).SameCycle p q :=
  ⟨fun h => (rt_same p).symm.trans (h ▸ rt_same q), rt_eq⟩
@[simp] lemma rt_rt (p : Port G) : rt (rt p) = rt p := rt_eq (rt_same p)
@[simp] lemma rt_sl (p : Port G) : rt (sl G p) = rt p :=
  rt_eq (Equiv.Perm.sameCycle_apply_left.2 .rfl)

/-- Index of `p` on the line with origin `o`. -/
def ix (o p : Port G) : ℤ := Classical.epsilon fun k : ℤ => (sl G ^ k) o = p

@[simp] lemma ix_zpow (o : Port G) (k : ℤ) : ix o ((sl G ^ k) o) = k :=
  zpow_sl_inj (Classical.epsilon_spec (p := fun j : ℤ => (sl G ^ j) o = (sl G ^ k) o) ⟨k, rfl⟩)

/-- Carry the line through `o` to the line through `o'`, reversing direction. -/
def flip (o o' p : Port G) : Port G := (sl G ^ (-ix o p)) o'

@[simp] lemma flip_zpow (o o' : Port G) (k : ℤ) : flip o o' ((sl G ^ k) o) = (sl G ^ (-k)) o' := by
  rw [flip, ix_zpow]

/-- The entry of the child reached through the line with origin `o`. -/
def ent (o : Port G) : Port G := (o.1, vr G o.2)

lemma zpow_vr (k : ℤ) (x : Fr Q) : (G.right ^ k) (vr G x) = vr G ((G.right ^ (-k)) x) := by
  have := zpow_turn (G := G) false k (G.right.symm x)
  simp only [fwd] at this
  rw [vr, vr, this]
  congr 1
  rw [Equiv.eq_symm_apply, ← zpow_succ_apply, zpow_add_apply G.right (-k) 1, zpow_one]
  exact congrArg (G.right ^ (-k)) (G.right.apply_symm_apply x)

lemma down_snd {o p : Port G} (h : (sl G).SameCycle o p) : (flip o (ent o) p).2 = vr G p.2 := by
  obtain ⟨k, rfl⟩ := h
  rw [flip_zpow, zpow_sl_snd, zpow_sl_snd, ent, zpow_vr, neg_neg]
lemma up_snd {o p : Port G} (h : (sl G).SameCycle (ent o) p) : (flip (ent o) o p).2 = vr G p.2 := by
  obtain ⟨k, rfl⟩ := h
  rw [flip_zpow, zpow_sl_snd, zpow_sl_snd, ent, zpow_vr, vr_vr]

/-! ### The tree -/

/-- Crossing at `p` in the tree vertex `st` leads back to the parent. -/
def Back : List (Port G) → Port G → Prop
  | [], _ => False
  | o :: _, p => rt p = rt (ent o)

/-- Well-formed stacks. -/
def Good : List (Port G) → Prop
  | [] => True
  | o :: st => rt o = o ∧ ¬ Back st o ∧ Good st

open Classical in
/-- Cross at `p`. -/
def cross (st : List (Port G)) (p : Port G) : List (Port G) × Wd G :=
  match st with
  | [] => ([rt p], (flip (rt p) (ent (rt p)) p).1)
  | o :: st => if rt p = rt (ent o) then (st, (flip (ent o) o p).1)
    else (rt p :: o :: st, (flip (rt p) (ent (rt p)) p).1)

lemma cross_down {st : List (Port G)} {p : Port G} (h : ¬ Back st p) :
    cross st p = (rt p :: st, (flip (rt p) (ent (rt p)) p).1) := by
  rcases st with _ | ⟨o, st⟩
  · rfl
  · simp only [Back] at h; simp [cross, h]

lemma cross_up {o p : Port G} (st : List (Port G)) (h : rt p = rt (ent o)) :
    cross (o :: st) p = (st, (flip (ent o) o p).1) := by simp [cross, h]

lemma good_down {st : List (Port G)} {p : Port G} (hg : Good st) (h : ¬ Back st p) :
    Good (rt p :: st) :=
  ⟨rt_rt p, by rcases st with _ | ⟨o, st⟩; exacts [id, by simpa [Back] using h], hg⟩

lemma cross_good {st : List (Port G)} (hg : Good st) (p : Port G) : Good (cross st p).1 := by
  by_cases h : Back st p
  · rcases st with _ | ⟨o, st⟩
    · exact h.elim
    · rw [cross_up st h]; exact hg.2.2
  · rw [cross_down h]; exact good_down hg h

lemma cross_cross {st : List (Port G)} (hg : Good st) (p : Port G) :
    cross (cross st p).1 ((cross st p).2, vr G p.2) = (st, p.1) := by
  by_cases h : Back st p
  · rcases st with _ | ⟨o, st⟩
    · exact h.elim
    change rt p = rt (ent o) at h
    obtain ⟨k, rfl⟩ := (rt_iff.1 h).symm
    rw [cross_up st h]
    simp only [flip_zpow, zpow_sl_snd, ent, zpow_vr, vr_vr]
    have hr : rt ((sl G ^ (-k)) o) = o := (rt_eq ⟨-k, rfl⟩).symm.trans hg.1
    have hb : ¬ Back st ((sl G ^ (-k)) o) := by
      have := hg.2.1
      rcases st with _ | ⟨o', st⟩
      · exact id
      · change ¬ rt _ = _; rw [hr]; rwa [Back, hg.1] at this
    have e : ((sl G ^ (-k)) o).1 |> fun g => ((g, (G.right ^ (-k)) o.2) : Port G) =
      (sl G ^ (-k)) o := by rw [← zpow_sl_snd]
    rw [e, cross_down hb, hr, flip_zpow, neg_neg]; rfl
  · rw [cross_down h]
    obtain ⟨k, hk⟩ := rt_same p
    generalize rt p = o at hk ⊢
    subst hk
    rw [flip_zpow, zpow_sl_snd]
    have e : ((((sl G ^ (-k)) (ent o)).1, vr G ((G.right ^ k) o.2)) : Port G) =
      (sl G ^ (-k)) (ent o) := Prod.ext rfl (by rw [zpow_sl_snd, ent, zpow_vr, neg_neg])
    rw [e, cross_up st (rt_eq ⟨-k, rfl⟩).symm, flip_zpow, neg_neg]

/-- The square relation. -/
lemma cross_sq (st : List (Port G)) (p : Port G) :
    cross st (sl G p) = ((cross st p).1, step G (G.up p.2) (cross st p).2) := by
  have key : ∀ (o o' : Port G) (k : ℤ), (flip o o' (sl G ((sl G ^ k) o))).1 =
      step G (hr G (G.right.symm ((sl G ^ (-k)) o').2)) (flip o o' ((sl G ^ k) o)).1 := by
    intro o o' k
    rw [← zpow_succ_apply, flip_zpow, flip_zpow, neg_add, ← sub_eq_add_neg, zpow_pred_apply]; rfl
  by_cases h : Back st p
  · rcases st with _ | ⟨o, st⟩
    · exact h.elim
    change rt p = rt (ent o) at h
    rw [cross_up st h, cross_up st (by rwa [rt_sl])]
    have hs := up_snd (rt_iff.1 h).symm
    obtain ⟨k, rfl⟩ := (rt_iff.1 h).symm
    rw [key, ← flip_zpow (ent o), hs, hr_left_vr]
  · have h' : ¬ Back st (sl G p) := by
      rcases st with _ | ⟨o, st⟩; exacts [id, fun h' => h ((rt_sl p).symm.trans h')]
    rw [cross_down h, cross_down h', rt_sl]
    have hs := down_snd (rt_same p)
    obtain ⟨k, hk⟩ := rt_same p
    generalize rt p = o at hk hs ⊢
    subst hk
    rw [key, ← flip_zpow o, hs, hr_left_vr]

/-- The fiber of the covering. -/
def Fib (G : HalfGluing A B Q) : Type := {st : List (Port G) // Good st} × Wd G

def crossF (x : Fr Q) (u : Fib G) : Fib G :=
  (⟨(cross u.1.1 (u.2, x)).1, cross_good u.1.2 _⟩, (cross u.1.1 (u.2, x)).2)

lemma crossF_crossF (x : Fr Q) (u : Fib G) : crossF (vr G x) (crossF x u) = u := by
  have := cross_cross u.1.2 (u.2, x)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (congrArg Prod.snd this :)

def mvF : Ed Q → Fib G → Fib G
  | (false, x), u => (u.1, step G x u.2)
  | (true, x), u => crossF x u

lemma mvF_rev (e : Ed Q) (u : Fib G) : mvF (rev G e) (mvF e u) = u := by
  obtain ⟨_ | _, x⟩ := e
  · exact Prod.ext rfl (step_step x u.2)
  · exact crossF_crossF x u

variable (G) in
/-- The covering. -/
def tree : Sys G (Fib G) where
  mv e := ⟨mvF e, mvF (rev G e), mvF_rev e, fun u => by simpa using mvF_rev (rev G e) u⟩
  mv_rev := mvF_rev
  sq x u := Prod.ext (Subtype.ext (congrArg Prod.fst (cross_sq u.1.1 (u.2, x)) :))
    (congrArg Prod.snd (cross_sq u.1.1 (u.2, x)) :)

/-! ### Depth -/

lemma row_vr (x : Fr Q) : G.row (vr G x).1 = G.row x.1 :=
  Sum.inl.inj (lab_bwd (G := G) false x)

lemma row_rt (p : Port G) : G.row (rt p).2.1 = G.row p.2.1 := by
  obtain ⟨k, hk⟩ := rt_same p
  have := lab_zpow (G := G) false k (rt p).2
  have e : p.2 = (G.right ^ k) (rt p).2 := by rw [← zpow_sl_snd, hk]
  rw [e]
  exact (Sum.inl.inj this).symm

lemma row_of_rt {o p : Port G} (h : rt p = rt (ent o)) : G.row o.2.1 = G.row p.2.1 := by
  rw [← row_rt p, h, row_rt, ent, row_vr]

variable (wt : A → ℕ)

/-- Weighted depth. -/
def dep (u : Fib G) : ℕ := (u.1.1.map fun o => wt (G.row o.2.1)).sum

/-- Weight of an edge. -/
def ew (G : HalfGluing A B Q) (wt : A → ℕ) (e : Ed Q) : ℕ := if e.1 then wt (G.row e.2.1) else 0

/-- Weight of a walk. -/
def ww (G : HalfGluing A B Q) (wt : A → ℕ) (l : List (Ed Q)) : ℕ := (l.map (ew G wt)).sum

@[simp] lemma ww_nil : ww G wt [] = 0 := rfl
@[simp] lemma ww_cons (e : Ed Q) (l : List (Ed Q)) : ww G wt (e :: l) = ew G wt e + ww G wt l :=
  List.sum_cons
@[simp] lemma ww_append (l l' : List (Ed Q)) : ww G wt (l ++ l') = ww G wt l + ww G wt l' := by
  simp [ww]

lemma dep_down {x : Fr Q} {u : Fib G} (h : ¬ Back u.1.1 (u.2, x)) :
    dep wt (crossF x u) = dep wt u + wt (G.row x.1) := by
  simp only [dep, crossF, cross_down h, List.map_cons, List.sum_cons, row_rt, add_comm]

lemma dep_up {x : Fr Q} {u : Fib G} (h : Back u.1.1 (u.2, x)) :
    dep wt u = dep wt (crossF x u) + wt (G.row x.1) := by
  obtain ⟨⟨_ | ⟨o, st⟩, hg⟩, g⟩ := u
  · exact h.elim
  · change rt (g, x) = rt (ent o) at h
    simp only [dep, crossF, cross_up st h, List.map_cons, List.sum_cons, row_of_rt h, add_comm]

lemma dep_mv (e : Ed Q) (u : Fib G) :
    dep wt ((tree G).mv e u) ≤ dep wt u + ew G wt e ∧
      dep wt u ≤ dep wt ((tree G).mv e u) + ew G wt e := by
  obtain ⟨_ | _, x⟩ := e
  · exact ⟨le_rfl, le_rfl⟩
  change dep wt (crossF x u) ≤ dep wt u + wt (G.row x.1) ∧
    dep wt u ≤ dep wt (crossF x u) + wt (G.row x.1)
  by_cases h : Back u.1.1 (u.2, x)
  · rw [dep_up wt h]; omega
  · rw [dep_down wt h]; omega

lemma dep_run (l : List (Ed Q)) (u : Fib G) :
    dep wt ((tree G).run l u) ≤ dep wt u + ww G wt l ∧
      dep wt u ≤ dep wt ((tree G).run l u) + ww G wt l := by
  induction l generalizing u with
  | nil => simp
  | cons e l ih =>
    have := dep_mv wt e u; have := ih ((tree G).mv e u)
    rw [Sys.run_cons, ww_cons]; omega

lemma not_back_down {x : Fr Q} {u : Fib G} (h : ¬ Back u.1.1 (u.2, x)) :
    ¬ Back (crossF x u).1.1 ((crossF x u).2, G.up x) := by
  simp only [crossF, cross_down h]
  intro hb
  change rt _ = rt (ent (rt (u.2, x))) at hb
  obtain ⟨k, hk⟩ := rt_same ((u.2, x) : Port G)
  generalize rt ((u.2, x) : Port G) = o at hk hb
  have hx : x = (G.right ^ k) o.2 := by rw [← zpow_sl_snd, hk]
  rw [← hk, flip_zpow] at hb
  obtain ⟨j, hj⟩ := (rt_iff.1 hb).symm
  have h1 : ((sl G ^ (-k)) (ent o)).2 = vr G x := by rw [zpow_sl_snd, ent, zpow_vr, neg_neg, hx]
  have h2 := zpow_sl_fst_inj (p := (sl G ^ (-k)) (ent o)) (k := j + k) (l := 0) (by
    rw [← zpow_add_apply, add_neg_cancel_right, hj]; simp)
  rw [show j = -k by omega] at hj
  exact up_ne_vr x ((congrArg Prod.snd hj).symm.trans h1)

lemma not_back_sl {x : Fr Q} {u : Fib G} (h : ¬ Back u.1.1 (u.2, x)) :
    ¬ Back u.1.1 (step G x u.2, G.right x) := by
  obtain ⟨⟨_ | ⟨o, st⟩, hg⟩, g⟩ := u
  · exact id
  · exact fun h' => h ((rt_sl (g, x)).symm.trans h')

lemma dep_pos_down {x y : Fr Q} {l : List (Ed Q)} (hl : Pos G x l y) {u : Fib G}
    (h : ¬ Back u.1.1 (u.2, x)) : dep wt ((tree G).run l u) = dep wt u + ww G wt l := by
  induction l generalizing x u with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨rfl, hl⟩ := hl
    obtain ⟨_ | _, x⟩ := e
    · rw [Sys.run_cons, ww_cons, ih hl (u := (tree G).mv (false, x) u) (not_back_sl h)]
      change dep wt u + _ = _ + (0 + _); rw [zero_add]
    · rw [Sys.run_cons, ww_cons, ih hl (u := (tree G).mv (true, x) u) (not_back_down h)]
      change dep wt (crossF x u) + _ = _ + (wt (G.row x.1) + _)
      rw [dep_down wt h, add_assoc]

/-- The root of the tree. -/
def root (G : HalfGluing A B Q) : Fib G := (⟨[], trivial⟩, wd0 G)

lemma dep_pos {x y : Fr Q} {l : List (Ed Q)} (hl : Pos G x l y) :
    dep wt ((tree G).run l (root G)) = ww G wt l := by
  rw [dep_pos_down wt hl (u := root G) id]; simp [dep, root]

/-- `l` repeated `m` times. -/
def reps {E : Type} (l : List E) (m : ℕ) : List E := (List.replicate m l).flatten

lemma reps_succ {E : Type} (l : List E) (m : ℕ) : reps l (m + 1) = l ++ reps l m := by
  simp [reps, List.replicate_succ]

lemma ww_reps (l : List (Ed Q)) (m : ℕ) : ww G wt (reps l m) = m * ww G wt l := by
  induction m with
  | zero => simp [reps]
  | succ m ih => rw [reps_succ, ww_append, ih]; ring

lemma Pos.reps {x : Fr Q} {l : List (Ed Q)} (hl : Pos G x l x) (m : ℕ) : Pos G x (reps l m) x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [reps_succ]; exact hl.append ih

/-- A positive closed walk has least weight among walks with conjugate monodromy. -/
theorem ww_le_of_conj {x : Fr Q} {l l' b : List (Ed Q)} (hl : Pos G x l x)
    (h : ∀ u, (tree G).run l' ((tree G).run b u) = (tree G).run b ((tree G).run l u)) :
    ww G wt l ≤ ww G wt l' := by
  have hm : ∀ m u, (tree G).run (reps l' m) ((tree G).run b u) =
      (tree G).run b ((tree G).run (reps l m) u) := fun m => by
    induction m with
    | zero => simp [reps]
    | succ m ih => intro u; rw [reps_succ, reps_succ, Sys.run_append, Sys.run_append, h, ih]
  set m := 2 * ww G wt b + 1
  have h1 := dep_pos wt (hl.reps m)
  have h2 := (dep_run wt b ((tree G).run (reps l m) (root G))).2
  have h4 := (dep_run wt (reps l' m) ((tree G).run b (root G))).1
  have h5 := (dep_run wt b (root G)).1
  rw [hm] at h4
  rw [ww_reps] at h1 h4
  have h0 : dep wt (root G) = 0 := rfl
  by_contra hc
  have : m * (ww G wt l' + 1) ≤ m * ww G wt l := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add] at this
  omega

end
end Fried.Growth
