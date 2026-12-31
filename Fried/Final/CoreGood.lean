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

public import Fried.NormalForm.Reduce
public import Fried.NormalForm.Grid

/-! The deck transformation of a core curve has infinite order and generates a root-closed
cyclic group: two lines of tiles translated by a common deck transformation bound a flat
strip. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace Fried.Final.CG

open Set Function Fried.Growth Fried.Growth.Tile Fried.NormalForm
open Fried.Invariance (Cov Deck pr pr_smul exists_smul above pr_above smul_inj lift_unique)

noncomputable section
open Classical

/-! ### Words -/

section Words
variable {A B Q : Type} {H : HalfGluing A B Q}

lemma push_cases' (x : Fr Q) (w : List (Fr Q)) :
    (push H x w = x :: w ∧ w.head? ≠ some (hr H x)) ∨ w = hr H x :: push H x w := by
  by_cases h : w.head? = some (hr H x)
  · obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 h
    exact .inr (by rw [push_of_eq])
  · exact .inl ⟨push_of_ne h, h⟩

/-- Apply the moves `l` in order. -/
def runW (H : HalfGluing A B Q) (l : List (Fr Q)) (w : List (Fr Q)) : List (Fr Q) :=
  l.foldl (fun w x => push H x w) w

/-- Consecutive moves do not cancel. -/
def Fw (H : HalfGluing A B Q) (l : List (Fr Q)) : Prop := l.IsChain fun a b => hr H a ≠ b

lemma runW_grow {x : Fr Q} {l w : List (Fr Q)} (hl : Fw H (x :: l))
    (h : w.head? ≠ some (hr H x)) : (x :: w) <:+ runW H (x :: l) w := by
  induction l generalizing x w with
  | nil => simp [runW, push_of_ne h]
  | cons y l ih =>
    obtain ⟨hxy, hl⟩ := List.isChain_cons_cons.1 hl
    have h' : (x :: w).head? ≠ some (hr H y) := fun e => hxy (by
      rw [Option.some.inj e, hr_hr])
    have := ih (w := x :: w) hl h'
    change _ <:+ runW H (y :: l) (push H x w)
    rw [push_of_ne h]
    exact (List.suffix_cons _ _).trans this

lemma runW_aux (l p w : List (Fr Q)) (hl : Fw H l) (hne : l ≠ [] ∨ p ≠ [])
    (hp : ∀ x ∈ l.head?, ∀ y ∈ p.head?, x ≠ y) : runW H l w ≠ p.reverse ++ w := by
  induction l generalizing p w with
  | nil => simpa [runW] using hne
  | cons x l ih =>
    rcases push_cases' (H := H) x w with ⟨e, h⟩ | e
    · have hs := runW_grow hl h
      intro e'
      rw [e'] at hs
      rcases p with _ | ⟨y, p⟩
      · have := hs.length_le; simp at this
      · rw [List.reverse_cons, List.append_assoc] at hs
        have h2 : (y :: w) <:+ p.reverse ++ y :: w := List.suffix_append _ _
        exact hp x rfl y rfl (List.cons.inj ((List.suffix_of_suffix_length_le hs h2 le_rfl).eq_of_length rfl)).1
    · have := ih (hr H x :: p) (push H x w) hl.tail (by simp) fun y hy z hz => by
        cases hz; exact fun e => (List.isChain_cons.1 hl).1 y hy e.symm
      change runW H l (push H x w) ≠ _
      nth_rw 2 [e]
      simpa using this

/-- A nonempty reduced sequence of moves fixes no word. -/
lemma runW_ne {l w : List (Fr Q)} (hl : Fw H l) (hne : l ≠ []) : runW H l w ≠ w := by
  simpa using runW_aux l [] w hl (.inl hne) (by simp)

end Words

/-! ### The tree along either axis -/

section Axis
variable {A B Q : Type}

lemma noBigon_swap (G : HalfGluing A B Q) (x : Fr Q) :
    halfTurn (G.right.symm (G.up.symm x)) ≠ x := fun h => by
  have h1 : G.right.symm (G.up.symm x) = halfTurn x := by
    rw [← halfTurn_halfTurn (G.right.symm (G.up.symm x)), h]
  rw [G.right.symm_apply_eq, G.right_turn, G.up.symm_apply_eq, G.up_turn] at h1
  exact G.noBigon x h1.symm

/-- The gluing with rows and columns exchanged. -/
def swapG (G : HalfGluing A B Q) : HalfGluing B A Q where
  finite := G.finite
  row := G.col
  col := G.row
  right := G.up
  up := G.right
  right_turn := G.up_turn
  up_turn := G.right_turn
  right_ne := G.up_ne
  up_ne := G.right_ne
  sameCycle_right := G.sameCycle_up
  sameCycle_up := G.sameCycle_right
  row_surj := G.col_surj
  col_surj := G.row_surj
  nonempty := G.nonempty
  connected q q' := by
    have := G.connected q q'
    induction this with
    | rel a b h => exact .rel _ _ (by tauto)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  noBigon := noBigon_swap G

/-- The tree of the exchanged gluing. -/
def swapTree (G : HalfGluing A B Q) : Sys G (Fib (swapG G)) where
  mv e := (tree (swapG G)).mv (!e.1, e.2)
  mv_rev e u := by
    obtain ⟨_ | _, x⟩ := e
    exacts [(tree (swapG G)).mv_rev (true, x) u, (tree (swapG G)).mv_rev (false, x) u]
  sq x u := ((tree (swapG G)).sq x u).symm

/-- The tree `tree H` seen along axis `d` of `G`. -/
structure AxT (G : HalfGluing A B Q) (d : Bool) {A' B' : Type} (H : HalfGluing A' B' Q) where
  hr : H.right = fwd G d
  hu : H.up = fwd G (!d)
  C : Sys G (Fib H)
  mvh : ∀ x u, C.mv (d, x) u = mvF (false, x) u
  mvv : ∀ x u, C.mv (!d, x) u = mvF (true, x) u

end Axis

variable {A B Q A' B' : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}
  {H : HalfGluing A' B' Q}

/-! ### Walks along the axis -/

variable (R) in
/-- A walk along edges in direction `d`. -/
inductive HW (d : Bool) : Cov S → List (Fr Q) → Cov S → Prop
  | nil (a : Cov S) : HW d a [] a
  | cons' {a b c : Cov S} {l : List (Fr Q)} (T : Tile R) : c00 T = a → c10 d T = b →
      HW d b l c → HW d a (T.x :: l) c

variable (R) in
def HC (d : Bool) (a b : Cov S) : Prop := ∃ l, HW R d a l b

lemma c00_smul (γ : Deck S) (T : Tile R) : c00 (T.smul γ) = γ • c00 T := rfl
lemma c10_smul (d : Bool) (γ : Deck S) (T : Tile R) : c10 d (T.smul γ) = γ • c10 d T := rfl
lemma c01_smul (d : Bool) (γ : Deck S) (T : Tile R) : c01 d (T.smul γ) = γ • c01 d T := rfl

namespace HW
variable {d : Bool} {a b c : Cov S} {l l' : List (Fr Q)}

lemma cons {T : Tile R} (h : HW R d (c10 d T) l c) : HW R d (c00 T) (T.x :: l) c :=
  .cons' T rfl rfl h

lemma single (T : Tile R) : HW R d (c00 T) [T.x] (c10 d T) := .cons (.nil _)

lemma append (h : HW R d a l b) (h' : HW R d b l' c) : HW R d a (l ++ l') c := by
  induction h with
  | nil => exact h'
  | cons' T e1 e2 _ ih => exact .cons' T e1 e2 (ih h')

lemma symm (h : HW R d a l b) : HC R d b a := by
  induction h with
  | nil => exact ⟨[], .nil _⟩
  | cons' T e1 e2 _ ih =>
    subst e1 e2
    obtain ⟨l, hl⟩ := ih
    have := HW.single (d := d) (T.rv d)
    rw [c00_rv, c10_rv] at this
    exact ⟨_, hl.append this⟩

lemma smul (h : HW R d a l b) (γ : Deck S) : HW R d (γ • a) l (γ • b) := by
  induction h with
  | nil => exact .nil _
  | cons' T e1 e2 _ ih => subst e1 e2; exact .cons (T := T.smul γ) ih

end HW

lemma HC.refl {d : Bool} (a : Cov S) : HC R d a a := ⟨[], .nil _⟩
lemma HC.symm {d : Bool} {a b : Cov S} (h : HC R d a b) : HC R d b a := h.choose_spec.symm
lemma HC.trans {d : Bool} {a b c : Cov S} (h : HC R d a b) (h' : HC R d b c) : HC R d a c :=
  ⟨_, h.choose_spec.append h'.choose_spec⟩
lemma HC.smul {d : Bool} {a b : Cov S} (h : HC R d a b) (γ : Deck S) : HC R d (γ • a) (γ • b) :=
  ⟨_, h.choose_spec.smul γ⟩
lemma hc_step (d : Bool) (T : Tile R) : HC R d (c00 T) (c10 d T) := ⟨_, .single T⟩

lemma int_ind {P : ℤ → Prop} (h0 : P 0) (hs : ∀ k, P k ↔ P (k + 1)) (k : ℤ) : P k := by
  induction k using Int.induction_on with
  | zero => exact h0
  | succ k ih => exact (hs k).1 ih
  | pred k ih => exact (hs _).2 (by rwa [sub_add_cancel])

lemma hc_go (d : Bool) (k : ℤ) (T : Tile R) : HC R d (c00 T) (c00 (go d k T)) := by
  refine int_ind (P := fun k => HC R d (c00 T) (c00 (go d k T))) (by simpa using HC.refl _)
    (fun k => ?_) k
  have := hc_step d (go d k T)
  rw [c10_eq, ← go_succ] at this
  exact ⟨fun h => h.trans this, fun h => h.trans this.symm⟩

lemma rv_eq (d : Bool) (T : Tile R) : T.rv d = (T.pv (!d)).turn := rfl

lemma up_rv (d : Bool) (T : Tile R) : (T.nx (!d)).rv d = T.turn := rv_nx d T

lemma rvx {d : Bool} (X : AxT G d H) (T : Tile R) : (T.rv d).x = hr H T.x := by
  rw [rv_x, hr, X.hu]; rfl

/-! ### Labelings -/

variable (R H) in
/-- A labeling of the lifted vertices in the tree along `d`. -/
structure Lb (d : Bool) where
  X : AxT G d H
  Λ : Cov S → Fib H
  lab : Labels R X.C Λ

variable (R) in
def Lb.at {d : Bool} (X : AxT G d H) (T : Tile R) : Lb R H d :=
  ⟨X, (exists_labels X.C T (root H)).choose, (exists_labels X.C T (root H)).choose_spec.1⟩

lemma Lb.at_root {d : Bool} (X : AxT G d H) (T : Tile R) : (Lb.at R X T).Λ (c00 T) = root H :=
  (exists_labels X.C T (root H)).choose_spec.2

namespace Lb
variable {d : Bool} (L : Lb R H d)

def w (a : Cov S) : List (Fr Q) := (L.Λ a).2.1
def st (a : Cov S) : List (Port H) := (L.Λ a).1.1
def dp (a : Cov S) : ℕ := (L.st a).length
def prt (T : Tile R) : Port H := ((L.Λ (c00 T)).2, T.x)
/-- Crossing `T` upward leads toward the root. -/
def Bk (T : Tile R) : Prop := Back (L.st (c00 T)) (L.prt T)

lemma Λ_h (T : Tile R) : L.Λ (c10 d T) = ((L.Λ (c00 T)).1, step H T.x (L.Λ (c00 T)).2) := by
  rw [L.lab _ _ _ (lstep_c d T), L.X.mvh]; rfl

lemma Λ_v (T : Tile R) : L.Λ (c01 d T) = crossF T.x (L.Λ (c00 T)) := by
  have := L.lab _ _ _ (lstep_c (!d) T)
  rwa [L.X.mvv, c10_not] at this

lemma w_h (T : Tile R) : L.w (c10 d T) = push H T.x (L.w (c00 T)) := by rw [w, Λ_h]; rfl
lemma st_h (T : Tile R) : L.st (c10 d T) = L.st (c00 T) := by rw [st, Λ_h]; rfl

lemma run {a b : Cov S} {l : List (Fr Q)} (h : HW R d a l b) :
    L.st b = L.st a ∧ L.w b = runW H l (L.w a) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons' T e1 e2 _ ih =>
    subst e1 e2
    rw [ih.1, ih.2, st_h, w_h]; exact ⟨rfl, rfl⟩

lemma st_hc {a b : Cov S} (h : HC R d a b) : L.st b = L.st a := (L.run h.choose_spec).1
lemma dp_hc {a b : Cov S} (h : HC R d a b) : L.dp b = L.dp a := by rw [dp, dp, L.st_hc h]

lemma prt_nx (T : Tile R) : L.prt (T.nx d) = sl H (L.prt T) := by
  rw [prt, prt, ← c10_eq, Λ_h, nx_x, sl_apply, L.X.hr]

lemma prt_go (k : ℤ) (T : Tile R) : L.prt (go d k T) = (sl H ^ k) (L.prt T) := by
  refine int_ind (P := fun k => L.prt (go d k T) = (sl H ^ k) (L.prt T)) (by simp) (fun k => ?_) k
  rw [go_succ, prt_nx, zpow_succ_apply, (sl H).injective.eq_iff]

lemma st_go (k : ℤ) (T : Tile R) : L.st (c00 (go d k T)) = L.st (c00 T) := L.st_hc (hc_go d k T)

/-- Reduced walks exist. -/
lemma exists_red (L : Lb R H d) {a b : Cov S} (h : HC R d a b) : ∃ l, HW R d a l b ∧ Fw H l := by
  have hex : ∃ n, ∃ l, HW R d a l b ∧ l.length = n := ⟨_, _, h.choose_spec, rfl⟩
  obtain ⟨l, hl, hn⟩ := Nat.find_spec hex
  refine ⟨l, hl, ?_⟩
  have hmin : ∀ l', HW R d a l' b → l.length ≤ l'.length := fun l' h' =>
    hn ▸ Nat.find_min' hex ⟨l', h', rfl⟩
  clear hn hex h
  induction hl with
  | nil => exact .nil
  | @cons' a b c l T e1 e2 h ih =>
    subst e1 e2
    refine List.isChain_cons.2 ⟨fun y hy e => ?_, ih fun l' h' => by
      have := hmin _ (.cons h'); simpa using this⟩
    cases h with
    | nil => simp at hy
    | @cons' _ _ _ l T' e1 e2 h =>
      subst e2
      cases hy
      have : T' = T.rv d := Tile.ext' (by rw [rvx L.X, e]) (by
        change c00 T' = c00 (T.rv d); rw [c00_rv, e1])
      subst this
      rw [c10_rv] at h
      have := hmin _ h; simp at this

lemma inj {a b : Cov S} (h : HC R d a b) (e : L.w a = L.w b) : a = b := by
  obtain ⟨l, hl, hr⟩ := L.exists_red h
  by_cases hne : l = []
  · subst hne; cases hl; rfl
  · exact absurd ((L.run hl).2.symm.trans e.symm) (runW_ne hr hne)

lemma onL_of_cyc {T T' : Tile R} (h : HC R d (c00 T) (c00 T'))
    (hc : (sl H).SameCycle (L.prt T) (L.prt T')) : ∃ k, go d k T = T' := by
  obtain ⟨k, hk⟩ := hc
  rw [← prt_go] at hk
  refine ⟨k, Tile.ext' (p := (0, 0)) (congrArg Prod.snd hk) ?_⟩
  exact L.inj ((hc_go d k T).symm.trans h) (congrArg (fun p : Port H => p.1.1) hk)

lemma c00_go_inj (L : Lb R H d) {T : Tile R} {k l : ℤ} (h : c00 (go d k T) = c00 (go d l T)) :
    k = l :=
  zpow_sl_fst_inj (p := L.prt T) (by rw [← prt_go, ← prt_go]; simp only [prt, h])

/-! #### Crossing -/

lemma st_dn {T : Tile R} (h : ¬ L.Bk T) : L.st (c01 d T) = rt (L.prt T) :: L.st (c00 T) := by
  rw [st, Λ_v]; exact congrArg Prod.fst (cross_down (st := L.st (c00 T)) h)

lemma st_bk {T : Tile R} (h : L.Bk T) : ∃ o, L.st (c00 T) = o :: L.st (c01 d T) := by
  unfold Bk at h
  have e : L.st (c01 d T) = (cross (L.st (c00 T)) (L.prt T)).1 := by rw [st, Λ_v]; rfl
  rw [e]
  generalize L.st (c00 T) = s at h
  rcases s with _ | ⟨o, s⟩
  · exact h.elim
  · exact ⟨o, by rw [cross_up s h]⟩

lemma dp_dn {T : Tile R} (h : ¬ L.Bk T) : L.dp (c01 d T) = L.dp (c00 T) + 1 := by
  rw [dp, dp, L.st_dn h]; rfl
lemma dp_bk {T : Tile R} (h : L.Bk T) : L.dp (c00 T) = L.dp (c01 d T) + 1 := by
  obtain ⟨o, e⟩ := L.st_bk h; rw [dp, dp, e]; rfl

lemma bk_iff (T : Tile R) : L.Bk T ↔ L.dp (c01 d T) < L.dp (c00 T) := by
  by_cases h : L.Bk T
  · simp [h, L.dp_bk h]
  · simp [h, L.dp_dn h]

lemma bk_turn (T : Tile R) : L.Bk T.turn ↔ ¬ L.Bk T := by
  have e1 : L.dp (c00 T.turn) = L.dp (c01 d T) := by
    rw [c00_turn, c11_eq' d, c01_eq]; exact L.dp_hc (hc_step d _)
  have e2 : L.dp (c01 d T.turn) = L.dp (c00 T) := by
    rw [c01_turn]; exact L.dp_hc (hc_step d _)
  rw [bk_iff, bk_iff, e1, e2]
  by_cases h : L.Bk T
  · have := L.dp_bk h; omega
  · have := L.dp_dn h; omega

lemma onL_of_bk {T T' : Tile R} (h : HC R d (c00 T) (c00 T')) (h1 : L.Bk T) (h2 : L.Bk T') :
    ∃ k, go d k T = T' := by
  refine L.onL_of_cyc h (rt_iff.1 ?_)
  unfold Bk at h1 h2
  rw [L.st_hc h] at h2
  revert h1 h2
  cases L.st (c00 T) with
  | nil => exact fun h => h.elim
  | cons o s => exact fun h1 h2 => h1.trans h2.symm

end Lb

/-! ### Chains of crossings -/

lemma hc_top (d : Bool) (T : Tile R) : HC R d (c01 d T) (c00 T.turn) := by
  rw [c00_turn, c11_eq' d, c01_eq]; exact hc_step d _
lemma hc_go_top (d : Bool) (k : ℤ) (T : Tile R) : HC R d (c01 d T) (c01 d (go d k T)) := by
  have := hc_go d (-k) T.turn
  rw [go_turn, neg_neg] at this
  exact (hc_top d T).trans (this.trans (hc_top d _).symm)

lemma hc_bot (d : Bool) (T : Tile R) : HC R d (c00 T) (c01 d T.turn) := by
  rw [c01_turn]; exact hc_step d _

variable (R) in
/-- `b` is reached from `a` by `n` crossings. -/
inductive Chn (d : Bool) (a : Cov S) : ℕ → Cov S → Prop
  | nil {b} : HC R d a b → Chn d a 0 b
  | snoc {n b} (M : Tile R) : Chn d a n (c00 M) → HC R d (c01 d M) b → Chn d a (n + 1) b

lemma Chn.trans {d : Bool} {a b c : Cov S} {n : ℕ} (h : Chn R d a n b) (h' : HC R d b c) :
    Chn R d a n c := by
  cases h with
  | nil h => exact .nil (h.trans h')
  | snoc M h h2 => exact .snoc M h (h2.trans h')

lemma Chn.smul {d : Bool} {a b : Cov S} {n : ℕ} (h : Chn R d a n b) (γ : Deck S) :
    Chn R d (γ • a) n (γ • b) := by
  induction h with
  | nil h => exact .nil (h.smul γ)
  | snoc M _ h ih => exact .snoc (M.smul γ) ih (h.smul γ)

lemma Chn.pre {d : Bool} {a a' b : Cov S} {n : ℕ} (h0 : HC R d a' a) (h : Chn R d a n b) :
    Chn R d a' n b := by
  induction h with
  | nil h => exact .nil (h0.trans h)
  | snoc M _ h ih => exact .snoc M ih h

namespace Lb
variable {d : Bool} (L : Lb R H d)

lemma dp_le {a b : Cov S} {n : ℕ} (h : Chn R d a n b) : L.dp b ≤ L.dp a + n := by
  induction h with
  | nil h => rw [L.dp_hc h]; rfl
  | snoc M _ h ih =>
    rw [L.dp_hc h]
    by_cases hb : L.Bk M
    · have := L.dp_bk hb; omega
    · have := L.dp_dn hb; omega

lemma chn_step {a : Cov S} (ha : L.dp a = 0) (T : Tile R)
    (h : Chn R d a (L.dp (c00 T)) (c00 T)) : Chn R d a (L.dp (c01 d T)) (c01 d T) := by
  by_cases hb : L.Bk T
  · have hT := L.dp_bk hb
    rw [hT] at h
    generalize L.dp (c01 d T) = n at h hT
    cases h with
    | snoc M h1 h2 =>
      have hd := L.dp_le h1
      have hM : ¬ L.Bk M := fun hb' => by
        have := L.dp_bk hb'; have := L.dp_hc h2; omega
      obtain ⟨k, hk⟩ := L.onL_of_bk ((hc_top d M).symm.trans h2) ((L.bk_turn M).2 hM) hb
      subst hk
      exact h1.trans ((hc_bot d M).trans (hc_go_top d k _))
  · rw [L.dp_dn hb]; exact .snoc T h (.refl _)

lemma chn_of {a b c : Cov S} {l : List (Ed Q)} (ha : L.dp a = 0) (h : LW R b l c)
    (hb : Chn R d a (L.dp b) b) : Chn R d a (L.dp c) c := by
  induction h with
  | nil => exact hb
  | @cons _ _ _ e _ s _ ih =>
    obtain ⟨T, -, rfl, rfl⟩ := s
    obtain ⟨e, x⟩ := e
    apply ih
    rw [T.f_nx e]
    change Chn R d a (L.dp (c00 T)) (c00 T) at hb
    change Chn R d a (L.dp (c00 (T.nx e))) (c00 (T.nx e))
    by_cases he : e = d
    · subst he
      rw [← c10_eq, show L.dp (c10 e T) = L.dp (c00 T) from L.dp_hc (hc_step e T)]
      exact hb.trans (hc_step e T)
    · obtain rfl : e = !d := by cases e <;> cases d <;> simp_all
      rw [← c01_eq]; exact L.chn_step ha T hb

lemma chn (T T' : Tile R) (ha : L.dp (c00 T) = 0) :
    Chn R d (c00 T) (L.dp (c00 T')) (c00 T') :=
  L.chn_of ha (reach_all T T').choose_spec (by rw [show T.f (0, 0) = c00 T from rfl, ha]; exact .nil (.refl _))

end Lb

/-! ### Shifts along lines -/

/-- `g` shifts `T` by `s` steps along `d`. -/
def Sh (d : Bool) (g : Deck S) (s : ℤ) (T : Tile R) : Prop := T.smul g = go d s T

lemma Sh.mv {d : Bool} {g : Deck S} {s : ℤ} {T : Tile R} (h : Sh d g s T) (k : ℤ) :
    Sh d g s (go d k T) := by
  rw [Sh, ← go_smul, h, ← go_add, ← go_add, add_comm]

lemma Sh.turn {d : Bool} {g : Deck S} {s : ℤ} {T : Tile R} (h : Sh d g s T) :
    Sh d g (-s) T.turn := by
  rw [Sh, ← turn_smul, h, go_turn, neg_neg]

lemma Sh.inv {d : Bool} {g : Deck S} {s : ℤ} {T : Tile R} (h : Sh d g s T) :
    Sh d g⁻¹ (-s) T := by
  have := congrArg (fun U => (go d (-s) U).smul g⁻¹) h
  simp only [go_smul, smul_smul', inv_mul_cancel, smul_one', ← go_add, neg_add_cancel,
    go_zero] at this
  exact this.symm

lemma Sh.zpow {d : Bool} {g : Deck S} {s : ℤ} {T : Tile R} (h : Sh d g s T) (n : ℤ) :
    Sh d (g ^ n) (n * s) T := by
  have key : ∀ {g : Deck S} {s : ℤ}, Sh d g s T → ∀ n : ℕ, Sh d (g ^ n) (n * s) T := by
    intro g s h n
    induction n with
    | zero => simp [Sh, smul_one']
    | succ n ih =>
      rw [Sh, pow_succ, ← smul_smul', h, ← go_smul, ih, ← go_add]; congr 1; push_cast; ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using key h m
  · simpa using key h.inv m

lemma go_inj' {d : Bool} {T : Tile R} {k l : ℤ} (X : AxT G d H) (h : go d k T = go d l T) :
    k = l := (Lb.at R X T).c00_go_inj (congrArg c00 h)

/-! ### One component -/

/-- A path of edges along `d` without backtracking, shifted by `g`. -/
structure AxP (d : Bool) (g : Deck S) (s : ℤ) (e : ℤ → Tile R) : Prop where
  pos : 0 < s
  link : ∀ i, c10 d (e i) = c00 (e (i + 1))
  nb : ∀ i, e (i + 1) ≠ (e i).rv d
  sh : ∀ i, (e i).smul g = e (i + s)

lemma AxP.shift {d : Bool} {g : Deck S} {s : ℤ} {e : ℤ → Tile R} (h : AxP d g s e) (j : ℤ) :
    AxP d g s fun i => e (j + i) :=
  ⟨h.pos, fun i => by rw [← add_assoc]; exact h.link _, fun i => by rw [← add_assoc]; exact h.nb _,
    fun i => by rw [← add_assoc]; exact h.sh _⟩

lemma AxP.zpow {d : Bool} {g : Deck S} {s : ℤ} {e : ℤ → Tile R} (h : AxP d g s e) (n : ℤ)
    (i : ℤ) : (e i).smul (g ^ n) = e (i + n * s) := by
  refine int_ind (P := fun n => (e i).smul (g ^ n) = e (i + n * s)) (by simp [smul_one'])
    (fun k => ?_) n
  have e1 : (e i).smul (g ^ (k + 1)) = ((e i).smul (g ^ k)).smul g := by
    rw [smul_smul', ← zpow_one_add, add_comm]
  rw [e1, show i + (k + 1) * s = i + k * s + s by ring, ← h.sh]
  exact ⟨fun h => by rw [h], fun h => by
    simpa [smul_smul', smul_one'] using congrArg (Tile.smul g⁻¹) h⟩

lemma last_push {x : Fr Q} {w : List (Fr Q)} (h : 2 ≤ w.length) :
    (push H x w).getLast? = w.getLast? ∧ w.length ≤ (push H x w).length + 1 := by
  rcases push_cases' (H := H) x w with ⟨e, -⟩ | e
  · rw [e]; rcases w with _ | ⟨y, w⟩
    · simp at h
    · simp
  · generalize push H x w = v at e
    subst e
    rcases v with _ | ⟨y, v⟩
    · simp at h
    · simp [push_of_eq]

lemma last_run (l w : List (Fr Q)) (h : l.length < w.length) :
    (runW H l w).getLast? = w.getLast? := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := last_push (H := H) (x := x) (w := w) (by simp at h; omega)
    change (runW H l (push H x w)).getLast? = _
    rw [ih _ (by simp at h; omega), h1]

/-- The side of the first edge. -/
def Sd (x : Fr Q) (w : List (Fr Q)) : Prop := w.getLast? = some x

lemma sd_push {x y : Fr Q} {w : List (Fr Q)} (h : ¬ Sd x w) (h' : Sd x (push H y w)) :
    w = [] ∧ y = x := by
  rcases push_cases' (H := H) y w with ⟨e, -⟩ | e
  · rw [e] at h'
    rcases w with _ | ⟨z, w⟩
    · simpa [Sd] using h'
    · exact absurd (by simpa [Sd] using h') h
  · rw [e] at h
    generalize push H y w = v at e h h'
    rcases v with _ | ⟨z, v⟩
    · simp [Sd] at h'
    · exact absurd (by simpa [Sd] using h') h

/-- Along a growing walk from the root. -/
lemma grow_walk {d : Bool} (L : Lb R H d) (f : ℕ → Tile R)
    (hl : ∀ i, c10 d (f i) = c00 (f (i + 1))) (hn : ∀ i, f (i + 1) ≠ (f i).rv d)
    (h0 : L.w (c00 (f 0)) = []) (n : ℕ) :
    (L.w (c00 (f (n + 1)))).length = n + 1 ∧ (L.w (c00 (f (n + 1)))).head? = some (f n).x ∧
      (L.w (c00 (f (n + 1)))).getLast? = some (f 0).x := by
  induction n with
  | zero => rw [← hl, L.w_h, h0]; simp [push]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hne : (L.w (c00 (f (n + 1)))).head? ≠ some (hr H (f (n + 1)).x) := fun e => by
      rw [h2] at e
      refine hn n (Tile.ext' (p := (0, 0)) ?_ ?_)
      · rw [rvx L.X, Option.some.inj e, hr_hr]
      · change c00 _ = c00 _; rw [c00_rv, hl]
    rw [← hl, L.w_h, push_of_ne hne]
    refine ⟨by simp [h1], rfl, ?_⟩
    rw [List.getLast?_cons_of_ne_nil (by rintro e; rw [e] at h1; simp at h1), h3]

lemma exists_flip {P : ℤ → Prop} {a : ℤ} (n : ℕ) (ha : ¬ P a) (hb : P (a + n)) :
    ∃ k, ¬ P k ∧ P (k + 1) := by
  induction n with
  | zero => simp at hb; exact absurd hb ha
  | succ n ih =>
    by_cases h : P (a + n)
    · exact ih h
    · exact ⟨a + n, h, by rwa [add_assoc]⟩

/-- In one component, a line shifted by `g` runs along the edge `e 0` of the axis path. -/
lemma loc {d : Bool} (X : AxT G d H) {g : Deck S} {s t : ℤ} {e : ℤ → Tile R}
    (he : AxP d g s e) {T : Tile R} (hT : Sh d g t T) (ht : t ≠ 0)
    (hc : HC R d (c00 (e 0)) (c00 T)) :
    (0 < t ∧ ∃ k, go d k T = e 0) ∨ (t < 0 ∧ ∃ k, go d k T = (e 0).rv d) := by
  set L := Lb.at R X (e 0)
  have h0 : L.w (c00 (e 0)) = [] := by rw [Lb.w, Lb.at_root]; rfl
  obtain ⟨l, hl⟩ := hc
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ((l.length + 1 : ℕ) : ℤ) * s = j + 1 :=
    ⟨((l.length + 1) * s - 1).toNat, by
      have := he.pos
      have : ((l.length + 1 : ℕ) : ℤ) ≤ (l.length + 1 : ℕ) * s :=
        le_mul_of_one_le_right (by positivity) this
      push_cast at this ⊢; omega⟩
  have hjl : l.length < j + 1 := by
    have := he.pos
    have : ((l.length + 1 : ℕ) : ℤ) ≤ (l.length + 1 : ℕ) * s :=
      le_mul_of_one_le_right (by positivity) this
    omega
  set n : ℤ := ((l.length + 1 : ℕ) : ℤ)
  have fw := grow_walk L (fun i => e i) (fun i => by simpa using he.link i)
    (fun i => by simpa using he.nb i) h0 j
  have bw := grow_walk L (fun i => (e (-(i : ℤ) - 1)).rv d)
    (fun i => by
      rw [c10_rv, c00_rv, he.link]; congr 2; push_cast; ring)
    (fun i h => by
      rw [rv_rv] at h
      refine he.nb (-(i : ℤ) - 1 - 1) ?_
      rw [sub_add_cancel, ← h]; congr 2; push_cast; ring)
    (by rw [c00_rv, he.link]; simpa using h0) j
  simp only [Nat.cast_zero, zero_sub] at fw bw
  have hP : Sd (e 0).x (L.w (c00 (go d (n * t) T))) := by
    have h1 := hl.smul (g ^ n)
    rw [← c00_smul, ← c00_smul, he.zpow, hT.zpow, hj, zero_add] at h1
    rw [(L.run h1).2, Sd, last_run _ _ (by push_cast at fw; rw [fw.1]; omega)]
    push_cast at fw; exact fw.2.2
  have hN : ¬ Sd (e 0).x (L.w (c00 (go d (-n * t) T))) := by
    have h1 := hl.smul (g ^ (-n))
    rw [← c00_smul, ← c00_smul, he.zpow, hT.zpow, neg_mul, hj, zero_add] at h1
    have e1 : c00 ((e (-((j + 1 : ℕ) : ℤ) - 1)).rv d) = c00 (e (-((j : ℤ) + 1))) := by
      rw [c00_rv, he.link]; congr 2
    rw [e1] at bw
    rw [(L.run h1).2, Sd, last_run _ _ (by rw [bw.1]; omega), bw.2.2, rvx X]
    intro h2
    refine he.nb (-1) (Tile.ext' (p := (0, 0)) ?_ ?_)
    · rw [rvx X, neg_add_cancel]; exact (Option.some.inj h2).symm
    · change c00 _ = c00 _; rw [c00_rv, he.link]
  have key : ∀ U : Tile R, HC R d (c00 (e 0)) (c00 U) → ¬ Sd (e 0).x (L.w (c00 U)) →
      Sd (e 0).x (L.w (c10 d U)) → U = e 0 := fun U hU h1 h2 => by
    rw [L.w_h] at h2
    obtain ⟨h3, h4⟩ := sd_push h1 h2
    exact Tile.ext' (p := (0, 0)) h4 (L.inj hU (h0.trans h3.symm)).symm
  have hc' : ∀ k, HC R d (c00 (e 0)) (c00 (go d k T)) := fun k =>
    HC.trans ⟨l, hl⟩ (hc_go d k T)
  rcases ht.lt_or_gt with ht | ht
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n * t + m = -n * t :=
      ⟨(-2 * n * t).toNat, by
        have : 0 ≤ -2 * n * t := mul_nonneg_of_nonpos_of_nonpos (by omega) ht.le
        rw [Int.toNat_of_nonneg this]; ring⟩
    obtain ⟨k, k1, k2⟩ := exists_flip (P := fun k => ¬ Sd (e 0).x (L.w (c00 (go d k T)))) m
      (not_not.2 hP) (hm ▸ hN)
    refine .inr ⟨ht, k, ?_⟩
    rw [go_succ, ← c10_eq] at k2
    rw [← key ((go d k T).rv d) (by rw [c00_rv]; exact (hc' k).trans (hc_step d _))
      (by rwa [c00_rv]) (by rw [c10_rv]; exact not_not.1 k1), rv_rv]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -n * t + m = n * t :=
      ⟨(2 * n * t).toNat, by rw [Int.toNat_of_nonneg (by positivity)]; ring⟩
    obtain ⟨k, k1, k2⟩ := exists_flip (P := fun k => Sd (e 0).x (L.w (c00 (go d k T)))) m
      hN (hm ▸ hP)
    rw [go_succ, ← c10_eq] at k2
    exact .inl ⟨ht, k, key _ (hc' k) k1 k2⟩

/-! ### Flat strips -/

lemma Sh.eq {d : Bool} (X : AxT G d H) {g : Deck S} {s t : ℤ} {T : Tile R} (h : Sh d g s T)
    (h' : Sh d g t T) : s = t := go_inj' X (h.symm.trans h')

lemma Sh.smul {d : Bool} {g : Deck S} {s : ℤ} {T : Tile R} (h : Sh d g s T) (δ : Deck S) :
    Sh d (δ * g * δ⁻¹) s (T.smul δ) := by
  rw [Sh, go_smul, ← h, smul_smul', smul_smul', inv_mul_cancel_right]

lemma go_neg_go' (d : Bool) (k : ℤ) (T : Tile R) : go d (-k) (go d k T) = T := by
  rw [← go_add, neg_add_cancel, go_zero]

lemma loc' {d : Bool} (X : AxT G d H) {g : Deck S} {s t : ℤ} {e : ℤ → Tile R}
    (he : AxP d g s e) {T : Tile R} (hT : Sh d g t T) (ht : t ≠ 0)
    (hc : HC R d (c00 (e 0)) (c00 T)) (j : ℤ) :
    (0 < t ∧ ∃ k, go d k T = e j) ∨ (t < 0 ∧ ∃ k, go d k T = (e j).rv d) := by
  have hj : HC R d (c00 (e 0)) (c00 (e j)) := by
    refine int_ind (P := fun k => HC R d (c00 (e 0)) (c00 (e k))) (HC.refl _) (fun k => ?_) j
    have := hc_step d (e k)
    rw [he.link] at this
    exact ⟨fun h => h.trans this, fun h => h.trans this.symm⟩
  simpa using loc X (he.shift j) hT ht (by simpa using hj.symm.trans hc)

/-- A positively shifted line in the component of an axis path runs along it. -/
lemma align {d : Bool} (X : AxT G d H) {g : Deck S} {s t : ℤ} {e : ℤ → Tile R}
    (he : AxP d g s e) {T : Tile R} (hT : Sh d g t T) (ht : 0 < t)
    (hc : HC R d (c00 (e 0)) (c00 T)) : ∃ c, ∀ i, e i = go d (i + c) T := by
  have key : ∀ j, ∃ k, go d k T = e j := fun j =>
    (loc' X he hT ht.ne' hc j).resolve_right (fun h => ht.not_gt h.1) |>.2
  obtain ⟨c, hc0⟩ := key 0
  refine ⟨c, int_ind (by simpa using hc0.symm) fun i => ?_⟩
  have h1 := he.link i
  obtain ⟨k, hk⟩ := key i
  obtain ⟨l, hl⟩ := key (i + 1)
  rw [← hk, ← hl, c10_eq, ← go_succ] at h1
  obtain rfl := (Lb.at R X T).c00_go_inj h1
  rw [← hk, ← hl, add_right_comm]
  exact ⟨fun h => by rw [go_inj' X h], fun h => by rw [add_right_cancel (go_inj' X h)]⟩

/-- The tile `i` steps along `d` and then `j` steps across. -/
def gr (d : Bool) (A : Tile R) (i : ℤ) (j : ℕ) : Tile R := go (!d) j (go d i A)

lemma gr_zero (d : Bool) (A : Tile R) (i : ℤ) : gr d A i 0 = go d i A := go_zero _ _
lemma gr_succ (d : Bool) (A : Tile R) (i : ℤ) (j : ℕ) : gr d A i (j + 1) = (gr d A i j).nx (!d) := by
  rw [gr, Nat.cast_succ, go_succ]; rfl
lemma gr_smul (d : Bool) (δ : Deck S) (A : Tile R) (i : ℤ) (j : ℕ) :
    gr d (A.smul δ) i j = (gr d A i j).smul δ := by rw [gr, gr, go_smul, go_smul]

/-- Rows `0` to `k` of the grid are straight. -/
def Fl (d : Bool) (A : Tile R) (k : ℕ) : Prop :=
  ∀ j ≤ k, ∀ i, gr d A (i + 1) j = (gr d A i j).nx d

section Flat
variable {d : Bool} {A : Tile R} {k j : ℕ}

lemma fl_zero (d : Bool) (A : Tile R) : Fl d A 0 := fun j hj i => by
  obtain rfl : j = 0 := by omega
  rw [gr_zero, gr_zero, go_succ]

lemma Fl.mv (h : Fl d A k) (hj : j ≤ k) (i l : ℤ) : go d l (gr d A i j) = gr d A (l + i) j := by
  refine int_ind (P := fun l => go d l (gr d A i j) = gr d A (l + i) j) (by simp) (fun l => ?_) l
  rw [go_succ, add_right_comm, h j hj]
  exact (stp d).injective.eq_iff.symm

lemma Fl.smul (h : Fl d A k) (δ : Deck S) : Fl d (A.smul δ) k := fun j hj i => by
  rw [gr_smul, gr_smul, nx_smul, h j hj]

lemma Fl.gr_gr (h : Fl d A k) (c i : ℤ) (j : ℕ) : gr d (gr d A c k) i j = gr d A (i + c) (j + k) := by
  rw [gr, h.mv le_rfl, gr, gr, Nat.cast_add, go_add (!d)]

lemma Fl.add (h : Fl d A k) {c : ℤ} (h' : Fl d (gr d A c k) j) : Fl d A (j + k) := by
  intro l hl i
  rcases le_or_gt l k with hl' | hl'
  · exact h l hl' i
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl'.le
    have := h' l (by omega) (i - c)
    rwa [h.gr_gr, h.gr_gr, sub_add_cancel, add_right_comm, sub_add_cancel, add_comm l] at this

lemma Fl.sh {g : Deck S} {s : ℤ} (h : Fl d A k) (hA : Sh d g s A) (hj : j ≤ k) (i : ℤ) :
    Sh d g s (gr d A i j) := by
  rw [Sh, h.mv hj, gr, gr, ← go_smul, hA.mv i, ← go_add, add_comm]

lemma nx_ne_rv (X : AxT G d H) (T : Tile R) : T.nx d ≠ T.rv d := fun e => by
  have := congrArg (c10 d) e
  rw [c10_rv, c10_eq, ← go_one d T, ← go_succ] at this
  have := (Lb.at R X T).c00_go_inj (l := 0) (this.trans (by rw [go_zero]))
  omega

lemma top_ne (X : AxT G d H) (T : Tile R) : (T.nx d).nx (!d) ≠ T.turn := fun e => by
  have e1 : (T.nx d).turn = T.nx (!d) := by
    rw [← nx_pv (!d) (T.nx d), e, ← nx_turn, turn_turn]
  have e' : c01 d (go d 2 T) = c01 d T := by
    rw [show (2 : ℤ) = 1 + 1 from rfl, go_succ, go_one, ← c11_eq, ← c00_turn, c01_eq, e1]
  rw [← c10_turn, ← c10_turn, c10_eq, c10_eq, ← go_one d T.turn, ← go_one d (go d 2 T).turn,
    ← neg_neg 2, ← go_turn, ← go_add] at e'
  have := (Lb.at R X T.turn).c00_go_inj e'
  omega

lemma Fl.axp (X : AxT G d H) {g : Deck S} {s : ℤ} (h : Fl d A k) (hs : 0 < s)
    (hA : Sh d g s A) : AxP d g s fun i => gr d A i k :=
  ⟨hs, fun i => by rw [c10_eq, h k le_rfl], fun i => by rw [h k le_rfl]; exact nx_ne_rv X _,
    fun i => by rw [h.sh hA le_rfl i, h.mv le_rfl, add_comm]⟩

lemma Fl.axp_top (X : AxT G d H) {g : Deck S} {s : ℤ} (h : Fl d A k) (hs : 0 < s)
    (hA : Sh d g s A) : AxP d g s fun i => gr d A i (k + 1) := by
  refine ⟨hs, fun i => ?_, fun i e => ?_, fun i => ?_⟩
  · rw [gr_succ, gr_succ, h k le_rfl, ← c10_nx, c10_not, c01_eq]
  · rw [gr_succ, gr_succ, up_rv, h k le_rfl] at e
    exact top_ne X _ e
  · rw [gr_succ, gr_succ, ← nx_smul, h.sh hA le_rfl i, h.mv le_rfl, add_comm]

end Flat

lemma Lb.bk_go {d : Bool} (L : Lb R H d) (k : ℤ) (T : Tile R) : L.Bk (go d k T) ↔ L.Bk T := by
  rw [Lb.bk_iff, Lb.bk_iff, L.dp_hc (hc_go d k T), L.dp_hc (hc_go_top d k T)]

lemma Lb.dp_root {d : Bool} (X : AxT G d H) (T : Tile R) : (Lb.at R X T).dp (c00 T) = 0 := by
  rw [Lb.dp, Lb.st, Lb.at_root]; rfl

section Climb
variable {d : Bool} (X : AxT G d H) {A : Tile R} {k : ℕ} {g : Deck S} {s t : ℤ} {T : Tile R}

include X

lemma Fl.base (hs : 0 < s) (hA : Sh d g s A) (hT : Sh d g t T) (ht : 0 < t)
    (hc : HC R d (c00 A) (c00 T)) : ∃ i, T = gr d A i 0 := by
  obtain ⟨c, hc'⟩ := align X ((fl_zero d A).axp X hs hA) hT ht (by rwa [gr_zero, go_zero])
  exact ⟨-c, by rw [hc', neg_add_cancel, go_zero]⟩

lemma Fl.ext (h : Fl d A k) (hs : 0 < s) (hA : Sh d g s A) (hT : Sh d g t T) (ht : t ≠ 0)
    (hc : HC R d (c01 d (gr d A 0 k)) (c00 T)) :
    (Fl d A (k + 1) ∧ ∃ i, T = gr d A i (k + 1)) ∨ ∃ i, T = (gr d A i k).turn := by
  rw [c01_eq, ← gr_succ] at hc
  rcases ht.lt_or_gt with ht | ht
  · obtain ⟨l, hl⟩ := ((loc X (h.axp_top X hs hA) hT ht.ne hc).resolve_left
      fun h => ht.not_gt h.1).2
    rw [gr_succ, up_rv] at hl
    have := h.mv le_rfl 0 l
    rw [add_zero] at this
    exact .inr ⟨l, by rw [← this, ← neg_neg l, ← go_turn, ← hl, go_neg_go']⟩
  · obtain ⟨c, hc'⟩ := align X (h.axp_top X hs hA) hT ht hc
    refine .inl ⟨fun j hj i => ?_, -c, by rw [hc', neg_add_cancel, go_zero]⟩
    rcases Nat.lt_or_ge k j with hj' | hj'
    · obtain rfl : j = k + 1 := by omega
      rw [hc', hc', ← go_succ, add_right_comm]
    · exact h j hj' i

lemma Fl.dp (L : Lb R H d) (h0 : L.dp (c00 A) = 0) (h : Fl d A k) (hs : 0 < s)
    (hA : Sh d g s A) : ∀ j ≤ k, ∀ i, L.dp (c00 (gr d A i j)) = j ∧ ¬ L.Bk (gr d A i j) := by
  intro j
  induction j with
  | zero =>
    intro _ i
    rw [gr_zero]
    have : L.dp (c00 (go d i A)) = 0 := (L.dp_hc (hc_go d i A)).trans h0
    exact ⟨this, fun hb => by have := L.dp_bk hb; omega⟩
  | succ j ih =>
    intro hj i
    obtain ⟨h1, h2⟩ := ih (by omega) i
    have h3 := L.dp_dn h2
    rw [c01_eq, ← gr_succ] at h3
    refine ⟨by omega, fun hb => ?_⟩
    obtain ⟨l, hl⟩ := L.onL_of_bk (by rw [gr_succ, ← c01_eq]; exact hc_top d _) hb
      ((L.bk_turn _).2 h2)
    have h4 := (h.sh hA hj i).mv l
    rw [hl] at h4
    have := Sh.eq X h4 (h.sh hA (by omega) i).turn
    omega

/-- The last crossing toward a shifted tile is shifted. -/
lemma sh_last (L : Lb R H d) (h0 : L.dp (c00 A) = 0) (hs : 0 < s) (hA : Sh d g s A) {n : ℕ}
    {M : Tile R} (h1 : Chn R d (c00 A) n (c00 M)) (h2 : HC R d (c01 d M) (c00 T))
    (hn : L.dp (c00 T) = n + 1) (hT : Sh d g t T) :
    L.dp (c00 M) = n ∧ ¬ L.Bk M ∧ ∃ u, u ≠ 0 ∧ Sh d g u M := by
  have key : ∀ M : Tile R, Chn R d (c00 A) n (c00 M) → HC R d (c01 d M) (c00 T) →
      L.dp (c00 M) = n ∧ ¬ L.Bk M := fun M h1 h2 => by
    have := L.dp_le h1
    have := L.dp_hc h2
    have hb : ¬ L.Bk M := fun hb => by have := L.dp_bk hb; omega
    have := L.dp_dn hb
    exact ⟨by omega, hb⟩
  obtain ⟨h3, h4⟩ := key M h1 h2
  have hg : HC R d (c00 A) (g • c00 A) := by rw [← c00_smul, hA]; exact hc_go _ _ _
  have hg' : HC R d (g • c00 T) (c00 T) := by rw [← c00_smul, hT]; exact (hc_go _ _ _).symm
  obtain ⟨-, h5⟩ := key (M.smul g) ((h1.smul g).pre hg) ((h2.smul g).trans hg')
  obtain ⟨l, hl⟩ := L.onL_of_bk ((hc_top d M).symm.trans (h2.trans (hg'.symm.trans
    ((h2.smul g).symm.trans (hc_top d (M.smul g)))))) ((L.bk_turn _).2 h4) ((L.bk_turn _).2 h5)
  rw [go_turn, turn_smul] at hl
  have hl' : Sh d g (-l) M := (Function.Involutive.injective turn_turn hl).symm
  refine ⟨h3, h4, -l, fun e => ?_, hl'⟩
  rw [e, Sh, go_zero] at hl'
  obtain rfl : g = 1 := smul_inj' (hl'.trans (smul_one' M).symm)
  have := Sh.eq X hA (t := 0) (by rw [Sh, go_zero, smul_one'])
  omega

/-- `T` lies on a row of a flat strip based at `A` or at `A.turn`. -/
def OnS (d : Bool) (g : Deck S) (A T : Tile R) : Prop :=
  ∃ (F : Tile R) (g' : Deck S) (k : ℕ) (i : ℤ),
    ((F = A ∧ g' = g) ∨ (F = A.turn ∧ g' = g⁻¹)) ∧ Fl d F k ∧ T = gr d F i k

lemma climb (L : Lb R H d) (h0 : L.dp (c00 A) = 0) (hs : 0 < s) (hA : Sh d g s A) (n : ℕ) :
    ∀ (T : Tile R) (t : ℤ), L.dp (c00 T) = n → ¬ L.Bk T → Sh d g t T → t ≠ 0 → OnS d g A T := by
  induction n with
  | zero =>
    intro T t hn _ hT ht
    have hc := L.chn A T h0
    rw [hn] at hc
    cases hc with
    | nil hc =>
      rcases ht.lt_or_gt with ht | ht
      · have hA' : Sh d g⁻¹ s A.turn := by simpa using hA.turn.inv
        have hT' : Sh d g⁻¹ (-t) T := hT.inv
        rcases (fl_zero d A.turn).ext X hs hA' hT' (by omega) (by
          rw [gr_zero, go_zero]; exact (hc_bot d A).symm.trans hc) with ⟨hF, i, hi⟩ | ⟨i, hi⟩
        · exact ⟨_, _, 1, i, .inr ⟨rfl, rfl⟩, hF, hi⟩
        · rw [hi, gr_zero, go_turn, turn_turn] at hT'
          have := Sh.eq X hT' (hA.inv.mv _)
          omega
      · obtain ⟨i, hi⟩ := Fl.base X hs hA hT ht hc
        exact ⟨_, _, 0, i, .inl ⟨rfl, rfl⟩, fl_zero _ _, hi⟩
  | succ n ih =>
    intro T t hn hb hT ht
    have hc := L.chn A T h0
    rw [hn] at hc
    cases hc with
    | snoc M h1 h2 =>
      obtain ⟨h3, h4, u, hu, hM⟩ := sh_last X L h0 hs hA h1 h2 hn hT
      obtain ⟨F, g', k, i, hfr, hF, rfl⟩ := ih M u h3 h4 hM hu
      obtain ⟨hF', t', ht', hT'⟩ : Sh d g' s F ∧ ∃ t', t' ≠ 0 ∧ Sh d g' t' T := by
        rcases hfr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hA, t, ht, hT⟩
        · exact ⟨by simpa using hA.turn.inv, -t, by omega, hT.inv⟩
      have h5 : HC R d (c01 d (gr d F 0 k)) (c00 T) := by
        have := hc_go_top d i (gr d F 0 k)
        rw [hF.mv le_rfl, add_zero] at this
        exact this.trans h2
      rcases hF.ext X hs hF' hT' ht' h5 with ⟨hF2, i', hi'⟩ | ⟨i', rfl⟩
      · exact ⟨F, g', k + 1, i', hfr, hF2, hi'⟩
      · refine absurd ((L.bk_turn _).2 ?_) hb
        rw [← add_zero i, ← hF.mv le_rfl, L.bk_go] at h4
        rwa [← add_zero i', ← hF.mv le_rfl, L.bk_go]

end Climb

/-! ### Roots -/

lemma eq_one_of_fix {δ : Deck S} {u : Cov S} (h : δ • u = u) : δ = 1 :=
  smul_inj (h.trans (one_smul _ _).symm)

lemma half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num

/-- A deck transformation turning a tile onto itself or a neighbor is trivial. -/
lemma eq_one_of_turn (d : Bool) {δ : Deck S} {U : Tile R} {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : U.smul δ = (go (!d) b (go d a U)).turn) : δ = 1 := by
  have key : ∀ x y, δ • fp d U x y = fp d (go (!d) b (go d a U)) (1 - x) (1 - y) := fun x y => by
    rw [← fp_smul, h, fp_turn]
  interval_cases a <;> interval_cases b <;> simp only [Nat.cast_zero, Nat.cast_one, go_zero,
    go_one] at key
  · have := key (1 / 2) (1 / 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
    exact eq_one_of_fix this
  · have := key (1 / 2) 1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, ← fp_up _ _ half_mem] at this
    exact eq_one_of_fix this
  · have := key 1 (1 / 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, ← fp_nx _ _ half_mem] at this
    exact eq_one_of_fix this
  · have := key 1 1
    rw [sub_self, fp_11, fp_zero] at this
    refine eq_one_of_fix (this.trans ?_)
    change c00 _ = _
    rw [← c01_eq, c11_eq]

lemma Fl.inv {d : Bool} {A : Tile R} {δ : Deck S} {c : ℤ} {k : ℕ} (h : Fl d A k)
    (hδ : A.smul δ = (gr d A c k).turn) : δ = 1 := by
  obtain ⟨i, a, ha, rfl⟩ : ∃ (i : ℤ) (a : ℕ), a ≤ 1 ∧ c = a + i + i :=
    ⟨c / 2, (c % 2).toNat, by omega, by omega⟩
  obtain ⟨j, b, hb, rfl⟩ : ∃ j b : ℕ, b ≤ 1 ∧ k = b + j + j := ⟨k / 2, k % 2, by omega, by omega⟩
  refine eq_one_of_turn d (U := gr d A i j) ha hb ?_
  rw [← gr_smul, hδ, gr, go_turn, h.mv le_rfl, go_turn, h.mv (by omega)]
  simp only [gr]
  rw [← go_add, ← go_add, show -i + (a + i + i) = a + i by ring]
  congr 2; push_cast; ring

section Root
variable {d : Bool} (X : AxT G d H) {A : Tile R} {γ δ : Deck S}

include X

lemma inf' (hγ : Sh d γ (per' G d A.x) A) (n : ℕ) (hn : 0 < n) : γ ^ n ≠ 1 := fun e => by
  have h := hγ.zpow n
  rw [zpow_natCast, e] at h
  have := Sh.eq X h (t := 0) (by rw [Sh, go_zero, smul_one'])
  have := per'_pos (G := G) d A.x
  have : (0 : ℤ) < n * per' G d A.x := by positivity
  omega

lemma root_up {c : ℤ} {k m : ℕ} {r : ℤ} (hγ : Sh d γ (per' G d A.x) A) (h : Fl d A k)
    (hδ : A.smul δ = gr d A c k) (hm : 0 < m) (hr : δ ^ m = γ ^ r) :
    δ ∈ Subgroup.zpowers γ := by
  have hp : (0 : ℤ) < per' G d A.x := by exact_mod_cast per'_pos d A.x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [gr_zero] at hδ
    have hx := congrArg Tile.x hδ
    rw [go_x] at hx
    obtain ⟨l, rfl⟩ := (zpow_eq_self_iff d A.x c).1 hx.symm
    refine ⟨l, smul_inj' (T := A) ?_⟩
    rw [hδ, hγ.zpow l, mul_comm]
  · exfalso
    have key : ∀ n : ℕ, Fl d A (n * k) ∧ A.smul (δ ^ n) = gr d A (n * c) (n * k) := by
      intro n
      induction n with
      | zero => exact ⟨by simpa using fl_zero d A, by simp [gr_zero, smul_one']⟩
      | succ n ih =>
        obtain ⟨h1, h2⟩ := ih
        have h3 := h.smul (δ ^ n)
        rw [h2] at h3
        rw [Nat.succ_mul, add_comm (n * k)]
        refine ⟨h1.add h3, ?_⟩
        rw [pow_succ, ← smul_smul', hδ, ← gr_smul, h2, h1.gr_gr]
        congr 1; push_cast; ring
    obtain ⟨h1, h2⟩ := key m
    rw [hr, hγ.zpow r] at h2
    have h3 := (h1.dp X (Lb.at R X A) (Lb.dp_root X A) hp hγ _ le_rfl (m * c)).1
    rw [← h2, (Lb.at R X A).dp_hc (hc_go d _ A), Lb.dp_root] at h3
    exact (Nat.mul_pos hm hk).ne h3

lemma root_fr {c : ℤ} {k m : ℕ} {r : ℤ} (hγ : Sh d γ (per' G d A.x) A) (h : Fl d A k)
    (hδ : A.smul δ = gr d A c k ∨ A.smul δ = (gr d A c k).turn) (hm : 0 < m)
    (hr : δ ^ m = γ ^ r) : δ ∈ Subgroup.zpowers γ := by
  rcases hδ with hδ | hδ
  · exact root_up X hγ h hδ hm hr
  · rw [h.inv hδ]; exact one_mem _

lemma root' (hγ : Sh d γ (per' G d A.x) A) {p q r : ℤ} {m : ℕ} (hp : p ≠ 0)
    (hpq : δ * γ ^ p * δ⁻¹ = γ ^ q) (hm : 0 < m) (hr : δ ^ m = γ ^ r) :
    δ ∈ Subgroup.zpowers γ := by
  have hP : (0 : ℤ) < per' G d A.x := by exact_mod_cast per'_pos d A.x
  have hq : q ≠ 0 := by
    rintro rfl
    rw [zpow_zero, mul_inv_eq_one, mul_eq_left] at hpq
    have := Sh.eq X (hγ.zpow p) (t := 0) (by rw [hpq, Sh, go_zero, smul_one'])
    exact mul_ne_zero hp hP.ne' this
  obtain ⟨q', p', hq', hp', hpq'⟩ : ∃ q' p' : ℤ, 0 < q' ∧ p' ≠ 0 ∧ δ * γ ^ p' * δ⁻¹ = γ ^ q' := by
    rcases hq.lt_or_gt with hq | hq
    · refine ⟨-q, -p, by omega, by omega, ?_⟩
      rw [zpow_neg, zpow_neg, ← hpq]; group
    · exact ⟨q, p, hq, hp, hpq⟩
  have hA := hγ.zpow q'
  have hB := (hγ.zpow p').smul δ
  rw [hpq'] at hB
  have ht : p' * per' G d A.x ≠ 0 := mul_ne_zero hp' hP.ne'
  have hs := mul_pos hq' hP
  set L := Lb.at R X A
  have h0 : L.dp (c00 A) = 0 := Lb.dp_root X A
  obtain ⟨F, g', k, c, hF, hfl, hδ⟩ : ∃ F g' k c, ((F = A ∧ g' = γ ^ q') ∨
      (F = A.turn ∧ g' = (γ ^ q')⁻¹)) ∧ Fl d F k ∧
      (A.smul δ = gr d F c k ∨ A.smul δ = (gr d F c k).turn) := by
    by_cases hb : L.Bk (A.smul δ)
    · obtain ⟨F, g', k, i, hF, hfl, e⟩ := climb X L h0 hs hA _ _ _
        rfl (fun h => (L.bk_turn _).1 h hb) hB.turn (neg_ne_zero.2 ht)
      exact ⟨F, g', k, i, hF, hfl, .inr (by rw [← e, turn_turn])⟩
    · obtain ⟨F, g', k, i, hF, hfl, e⟩ := climb X L h0 hs hA _ _ _ rfl hb hB ht
      exact ⟨F, g', k, i, hF, hfl, .inl e⟩
  rcases hF with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact root_fr X hγ hfl hδ hm hr
  · rw [← Subgroup.zpowers_inv]
    refine root_fr X (c := c) (r := -r) ?_ hfl ?_ hm (by rw [hr, inv_zpow', neg_neg])
    · rw [turn_x, per'_turn]; simpa using hγ.turn.inv
    · rw [← turn_smul]
      rcases hδ with e | e
      · exact .inr (by rw [e])
      · exact .inl (by rw [e, turn_turn])

end Root

/-! ### Core curves -/

lemma lw_go' (d : Bool) (T : Tile R) (n : ℕ) :
    LW R (c00 T) ((List.range n).map fun i => (d, (fwd G d)^[i] T.x)) (c00 (go d n T)) := by
  induction n with
  | zero => simpa using LW.nil (R := R) (c00 T)
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.cast_succ, go_succ]
    refine ih.append (LW.single ?_)
    have := (go d n T).lstep d
    rwa [go_x, zpow_nat_apply] at this

lemma good_of_sh {d : Bool} (X : AxT G d H) {A : Tile R} {γ : Deck S}
    (hγ : Sh d γ (per' G d A.x) A) : (∀ n : ℕ, 0 < n → γ ^ n ≠ 1) ∧
      ∀ δ : Deck S, (∃ p q : ℤ, p ≠ 0 ∧ δ * γ ^ p * δ⁻¹ = γ ^ q) →
        ∀ m : ℕ, 0 < m → δ ^ m ∈ Subgroup.zpowers γ → δ ∈ Subgroup.zpowers γ :=
  ⟨inf' X hγ, fun _ ⟨_, _, hp, hpq⟩ _ hm ⟨_, hr⟩ => root' X hγ hp hpq hm hr.symm⟩

lemma exists_sh (v : A ⊕ B) (M : LStrip (annulus R v)) :
    ∃ T : Tile R, Sh (ax v) M.γ (per' G (ax v) T.x) T := by
  obtain ⟨q, hq⟩ := exists_loopLift_of_homotopic (homotopic_core R v) M.loopLift_core
  set T := tl R (Growth.base G v)
  have h2 := lw_go' (ax v) T (per' G (ax v) T.x)
  have hx : T.x = Growth.base G v := tl_x _
  rw [hx] at h2
  have h3 : (go (ax v) (per' G (ax v) T.x) T).x = T.x := by
    rw [go_x, zpow_nat_apply, iterate_per']
  obtain ⟨γ, hγ⟩ := exists_smul (u := c00 T) (v := c00 (go (ax v) (per' G (ax v) T.x) T)) (by
    rw [pr_c00, pr_c00, h3])
  have h4 : LW R (c00 T) (coreWalk G v) (γ • c00 T) := by rw [hγ, hx]; exact h2
  have h5 : Sh (ax v) γ (per' G (ax v) T.x) T := Tile.ext' h3.symm hγ
  obtain ⟨q', hq', -⟩ := loopLift_of_LW (joins_lap R (ax v) (Growth.base G v)).closed h4
  obtain ⟨δ, hδ⟩ := exists_smul (u := q' 0) (v := q 0) (by
    rw [hq.proj 0 (by norm_num), hq'.proj 0 (by norm_num)])
  have e' := lift_unique (g₁ := fun t : unitInterval => q t) (g₂ := fun t => δ • q' t)
    (hq.cont.comp continuous_subtype_val) (by have := hq'.cont; fun_prop)
    (fun t => by rw [hq.proj t t.2, pr_smul, hq'.proj t t.2]) 0 hδ.symm
  have e1 : q 1 = δ • q' 1 := congrFun e' 1
  rw [hq.close, hq'.close, ← hδ, ← mul_smul, ← mul_smul] at e1
  refine ⟨T.smul δ, ?_⟩
  rw [show M.γ = δ * γ * δ⁻¹ by rw [eq_mul_inv_iff_mul_eq]; exact smul_inj e1]
  exact h5.smul δ

end
end Fried.Final.CG

namespace Fried.Final
open Fried.Growth Fried.NormalForm CG

/-- **Core curves are well behaved.** -/
theorem coreGood : CoreGood := by
  intro a b Q G S R v M
  obtain ⟨T, hT⟩ := exists_sh v M
  have key : (∀ n : ℕ, 0 < n → M.γ ^ n ≠ 1) ∧
      ∀ δ : Invariance.Deck S, (∃ p q : ℤ, p ≠ 0 ∧ δ * M.γ ^ p * δ⁻¹ = M.γ ^ q) →
        ∀ m : ℕ, 0 < m → δ ^ m ∈ Subgroup.zpowers M.γ → δ ∈ Subgroup.zpowers M.γ := by
   generalize ax v = d at hT
   cases d
   · exact good_of_sh (H := G) ⟨rfl, rfl, tree G, fun _ _ => rfl, fun _ _ => rfl⟩ hT
   · exact good_of_sh (H := swapG G) ⟨rfl, rfl, swapTree G, fun _ _ => rfl, fun _ _ => rfl⟩ hT
  exact ⟨key.1, key.2⟩

end Fried.Final
