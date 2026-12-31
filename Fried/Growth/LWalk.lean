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

public import Fried.Growth.Tile

/-! Walks on the lifted 1-skeleton. Every loop is homotopic to a walk on the skeleton. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Set Filter Topology Function
open Fried.Invariance (Cov Deck pr isCov pr_smul exists_smul above pr_above lift_unique
  exists_lift smul_inj LoopLift exists_loopLift)

noncomputable section

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

/-! ### Corners -/

/-- A corner of the unit square. -/
abbrev Cor := Bool × Bool

def bc (b : Bool) : ℝ := if b then 1 else 0
@[simp] lemma bc_true : bc true = 1 := rfl
@[simp] lemma bc_false : bc false = 0 := rfl
lemma bc_mem (b : Bool) : bc b ∈ Icc (0 : ℝ) 1 := by cases b; exacts [mem01, mem11]
@[simp] lemma one_sub_bc (b : Bool) : 1 - bc b = bc (!b) := by cases b <;> simp

def cp (c : Cor) : Plane := (bc c.1, bc c.2)
lemma cp_mem (c : Cor) : cp c ∈ unitSq := ⟨bc_mem _, bc_mem _⟩
def cflip (c : Cor) : Cor := (!c.1, !c.2)
@[simp] lemma turnPt_cp (c : Cor) : turnPt (cp c) = cp (cflip c) := by simp [turnPt, cp, cflip]
@[simp] lemma cflip_cflip (c : Cor) : cflip (cflip c) = c := by simp [cflip]

/-- The end of the edge along `d`. -/
def endc (d : Bool) : Cor := (!d, d)

namespace Tile

/-- The next tile along `d`. -/
def nx (d : Bool) (T : Tile R) : Tile R := if d then T.up else T.right
/-- The previous tile along `d`. -/
def pv (d : Bool) (T : Tile R) : Tile R := if d then T.down else T.left

@[simp] lemma nx_x (d : Bool) (T : Tile R) : (T.nx d).x = fwd G d T.x := by cases d <;> simp [nx, fwd]
@[simp] lemma pv_nx (d : Bool) (T : Tile R) : (T.pv d).nx d = T := by cases d <;> simp [nx, pv]

lemma f_nx (d : Bool) (T : Tile R) : T.f (cp (endc d)) = (T.nx d).f (0, 0) := by
  cases d; exacts [T.f_right mem01, T.f_up mem01]

lemma f_side (d : Bool) (T : Tile R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    pr (T.f (sw d (u, 0))) = (skel R).path (d, T.x) u := by
  rw [skel_path R _ hu, T.proj' (sw_mem.2 ⟨hu, mem01⟩)]; rfl

lemma sw_end (d : Bool) : sw d (1, 0) = cp (endc d) := by cases d <;> rfl
lemma sw_zero (d : Bool) : sw d (0, 0) = (0, 0) := by cases d <;> rfl

/-- The tile carrying the reversed edge. -/
def rv (d : Bool) (T : Tile R) : Tile R := (T.pv (!d)).turn

lemma rv_x (d : Bool) (T : Tile R) : (T.rv d).x = (rev G (d, T.x)).2 := by
  have := congrArg Tile.x (T.pv_nx (!d))
  rw [nx_x] at this
  simp only [rv, turn_x, rev]
  rw [(Equiv.symm_apply_eq _).2 this.symm]

lemma rv_f (d : Bool) (T : Tile R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (T.rv d).f (sw d (u, 0)) = T.f (sw d (1 - u, 0)) := by
  have hu' := one_sub_mem hu
  cases d
  · have := T.down.f_up hu'
    rw [down_up] at this
    simpa [rv, pv, turnPt] using this
  · have := T.left.f_right hu'
    rw [left_right] at this
    simpa [rv, pv, turnPt] using this

end Tile

variable (R) in
/-- The edge `e` lifts to a step from `a` to `b`. -/
def LStep (e : Ed Q) (a b : Cov S) : Prop :=
  ∃ T : Tile R, T.x = e.2 ∧ T.f (0, 0) = a ∧ T.f (cp (endc e.1)) = b

variable (R) in
/-- The walk `l` lifts from `a` to `b`. -/
inductive LW : Cov S → List (Ed Q) → Cov S → Prop
  | nil (a : Cov S) : LW a [] a
  | cons {a b c : Cov S} {e : Ed Q} {l : List (Ed Q)} : LStep R e a b → LW b l c → LW a (e :: l) c

lemma Tile.lstep (d : Bool) (T : Tile R) : LStep R (d, T.x) (T.f (0, 0)) ((T.nx d).f (0, 0)) :=
  ⟨T, rfl, rfl, T.f_nx d⟩

lemma LStep.rev {e : Ed Q} {a b : Cov S} (h : LStep R e a b) : LStep R (rev G e) b a := by
  obtain ⟨T, hx, rfl, rfl⟩ := h
  obtain ⟨d, x⟩ := e
  simp only at hx; subst hx
  refine ⟨T.rv d, T.rv_x d, ?_, ?_⟩
  · rw [← Tile.sw_zero d, T.rv_f d mem01, sub_zero, Tile.sw_end]
  · change (T.rv d).f (cp (endc d)) = _
    rw [← Tile.sw_end, T.rv_f d mem11, sub_self, Tile.sw_zero]

lemma LStep.smul {e : Ed Q} {a b : Cov S} (h : LStep R e a b) (γ : Deck S) :
    LStep R e (γ • a) (γ • b) := by
  obtain ⟨T, hx, rfl, rfl⟩ := h
  exact ⟨T.smul γ, hx, rfl, rfl⟩

lemma LStep.proj {e : Ed Q} {a b : Cov S} (h : LStep R e a b) :
    pr a = (skel R).src e ∧ pr b = (skel R).tgt e := by
  obtain ⟨T, hx, rfl, rfl⟩ := h
  obtain ⟨d, x⟩ := e
  simp only at hx; subst hx
  exact ⟨by rw [← Tile.sw_zero d]; exact T.f_side d mem01,
    by rw [← Tile.sw_end]; exact T.f_side d mem11⟩

lemma LStep.unique {e : Ed Q} {a b b' : Cov S} (h : LStep R e a b) (h' : LStep R e a b') :
    b = b' := by
  obtain ⟨T, hx, rfl, rfl⟩ := h
  obtain ⟨T', hx', e1, rfl⟩ := h'
  rw [Tile.ext' (hx'.trans hx.symm) e1]

lemma LStep.exists_of {e : Ed Q} {a : Cov S} (h : pr a = (skel R).src e) : ∃ b, LStep R e a b := by
  rw [src_skel] at h
  exact ⟨_, Tile.mk' e.2 Tile.mem00 a h, Tile.mk'_x _ _ _ _, Tile.mk'_f _ _ _ _, rfl⟩

/-- Following a lift of the edge. -/
lemma LStep.follow {e : Ed Q} {a b : Cov S} (h : LStep R e a b) {q : ℝ → Cov S}
    (hq : Continuous q) (hp : ∀ u ∈ Icc (0 : ℝ) 1, pr (q u) = (skel R).path e u) (h0 : q 0 = a) :
    q 1 = b := by
  obtain ⟨T, hx, rfl, rfl⟩ := h
  obtain ⟨d, x⟩ := e
  simp only at hx; subst hx
  have := lift_unique (g₁ := fun u => q (cl u)) (g₂ := fun u => T.f (sw d (cl u, 0)))
    (by fun_prop) (by fun_prop) (fun u => by rw [hp _ (cl_mem u), T.f_side d (cl_mem u)]) 0
    (by simp [cl_eq mem01, h0, Tile.sw_zero])
  simpa [cl_eq mem11, Tile.sw_end] using congrFun this 1

namespace LW

lemma single {e : Ed Q} {a b : Cov S} (h : LStep R e a b) : LW R a [e] b := .cons h (.nil b)

lemma append {a b c : Cov S} {l l' : List (Ed Q)} (h : LW R a l b) (h' : LW R b l' c) :
    LW R a (l ++ l') c := by
  induction h with
  | nil => exact h'
  | cons s _ ih => exact .cons s (ih h')

lemma reverse {a b : Cov S} {l : List (Ed Q)} (h : LW R a l b) :
    LW R b (l.reverse.map (rev G)) a := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih => simpa using ih.append (single s.rev)

lemma smul {a b : Cov S} {l : List (Ed Q)} (h : LW R a l b) (γ : Deck S) :
    LW R (γ • a) l (γ • b) := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih => exact .cons (s.smul γ) ih

lemma unique {a b b' : Cov S} {l : List (Ed Q)} (h : LW R a l b) (h' : LW R a l b') : b = b' := by
  induction h with
  | nil => cases h'; rfl
  | cons s _ ih =>
    cases h' with
    | cons s' h'' => exact ih (s.unique s' ▸ h'')

lemma joins {a b : Cov S} {l : List (Ed Q)} (h : LW R a l b) (hl : l ≠ []) :
    (skel R).Joins l (pr a) (pr b) := by
  induction h with
  | nil => exact absurd rfl hl
  | @cons a b c e l s h' ih =>
    have := Graph.joins_single (Γ := skel R) e
    rw [← s.proj.1, ← s.proj.2] at this
    by_cases hl' : l = []
    · subst hl'; cases h'; exact this
    · exact this.append (ih hl')

lemma reps {a : Cov S} {l : List (Ed Q)} {γ : Deck S} (h : LW R a l (γ • a)) (m : ℕ) :
    LW R a (reps l m) (γ ^ m • a) := by
  induction m with
  | zero => simpa [Growth.reps] using LW.nil (R := R) a
  | succ m ih =>
    rw [reps_succ, pow_succ', mul_smul]
    exact h.append (ih.smul γ)

end LW

/-! ### Connectedness -/

variable (R) in
def Reach (a b : Cov S) : Prop := ∃ l, LW R a l b

lemma Reach.refl (a : Cov S) : Reach R a a := ⟨[], .nil a⟩
lemma Reach.symm {a b : Cov S} (h : Reach R a b) : Reach R b a := ⟨_, h.choose_spec.reverse⟩
lemma Reach.trans {a b c : Cov S} (h : Reach R a b) (h' : Reach R b c) : Reach R a c :=
  ⟨_, h.choose_spec.append h'.choose_spec⟩
lemma LStep.reach {e : Ed Q} {a b : Cov S} (h : LStep R e a b) : Reach R a b := ⟨_, .single h⟩

lemma Tile.reach (T : Tile R) (c : Cor) : Reach R (T.f (0, 0)) (T.f (cp c)) := by
  obtain ⟨_ | _, _ | _⟩ := c
  · exact .refl _
  · exact ⟨_, .single ⟨T, rfl, rfl, rfl⟩ (e := (true, T.x))⟩
  · exact ⟨_, .single ⟨T, rfl, rfl, rfl⟩ (e := (false, T.x))⟩
  · refine (T.lstep false).reach.trans ⟨_, .single ⟨T.right, rfl, rfl, ?_⟩ (e := (true, T.right.x))⟩
    exact (T.f_right mem11).symm

lemma reach_of_eq {T T' : Tile R} {p p' : Plane} (hp : p ∈ unitSq) (hp' : p' ∈ unitSq)
    (h : T.f p = T'.f p') : Reach R (T.f (0, 0)) (T'.f (0, 0)) := by
  have hg : LInv R fun T _ => {a | Reach R (T.f (0, 0)) a} := by
    have k : ∀ {a b : Cov S}, Reach R a b → {c | Reach R a c} = {c | Reach R b c} := fun h =>
      Set.ext fun c => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
    refine ⟨fun T _ _ => k ?_, fun T _ _ => k (T.lstep false).reach,
      fun T _ _ => k (T.lstep true).reach⟩
    rw [Tile.turn_f, Tile.turnPt_00]
    exact (T.reach (true, true)).symm
  have : T.f (0, 0) ∈ {a | Reach R (T.f (0, 0)) a} := Reach.refl _
  rw [hg.eq hp hp' h] at this
  exact Reach.symm this

/-- Any two points of the lifted skeleton are joined by a walk. -/
theorem reach_all (T T' : Tile R) : Reach R (T.f (0, 0)) (T'.f (0, 0)) := by
  let W : Set (Cov S) := {u | ∃ T₁ : Tile R, ∃ p ∈ unitSq, T₁.f p = u ∧
    Reach R (T.f (0, 0)) (T₁.f (0, 0))}
  have hW : ∀ T₁ : Tile R, ∀ p ∈ unitSq, T₁.f p ∈ W ↔ Reach R (T.f (0, 0)) (T₁.f (0, 0)) :=
    fun T₁ p hp => ⟨fun ⟨_, _, hq, e, h⟩ => h.trans (reach_of_eq hq hp e),
      fun h => ⟨T₁, p, hp, rfl, h⟩⟩
  have hc : IsClopen W := by
    constructor
    · rw [← isOpen_compl_iff]
      exact isOpen_of_tiles (R := R) fun T₁ p hp hn => eventually_nhdsWithin_of_forall fun r hr hm =>
        hn ((hW T₁ p hp).2 ((hW T₁ r hr).1 hm))
    · exact isOpen_of_tiles (R := R) fun T₁ p hp hm => eventually_nhdsWithin_of_forall fun r hr =>
        (hW T₁ r hr).2 ((hW T₁ p hp).1 hm)
  have := hc.eq_univ ⟨_, (hW T _ Tile.mem00).2 (.refl _)⟩
  exact (hW T' _ Tile.mem00).1 (this ▸ mem_univ _)

/-! ### Loops -/

/-- The lift of a closed walk. -/
lemma loopLift_of_LW {l : List (Ed Q)} (hl : (skel R).Closed l) {a : Cov S} {γ : Deck S}
    (h : LW R a l (γ • a)) : ∃ q, LoopLift ((skel R).loop l hl) γ q ∧ q 0 = a := by
  have hN := List.length_pos_iff.2 hl.ne
  have hNr : (0 : ℝ) < l.length := by exact_mod_cast hN
  obtain ⟨F, hF0, hF⟩ := exists_lift (per ((skel R).loop l hl)) 0 a (by
    rw [← (h.joins hl.ne).2.2.1, per_apply, Graph.loop_apply, mul_zero]
    have := (skel R).run_apply hl 0 mem01
    rw [Int.cast_zero, add_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      cyc_nat l _ hN] at this
    rw [this, List.head_eq_getElem]; rfl)
  have key : ∀ (m : List (Ed Q)) (i : ℕ) (b c : Cov S), LW R b m c → i + m.length = l.length →
      (∀ j (hj : j < m.length), l[i + j]? = some m[j]) → F (i / l.length) = b → F 1 = c := by
    intro m i b c hm
    induction hm generalizing i with
    | nil b =>
      intro hi _ hb
      simp only [List.length_nil, add_zero] at hi
      rwa [hi, div_self hNr.ne'] at hb
    | @cons b b' c e m s _ ih =>
      intro hi hget hb
      have hil : i < l.length := by simp at hi; omega
      have he : l[i] = e := by simpa [hil] using hget 0 (Nat.succ_pos _)
      refine ih (i + 1) (by simp at hi; omega) (fun j hj => ?_) ?_
      · have := hget (j + 1) (by simpa using hj)
        rwa [show i + (j + 1) = i + 1 + j by ring] at this
      · have := s.follow (q := fun u => F ((i + u) / l.length)) (by fun_prop) (fun u hu => by
          rw [hF, per_apply, Graph.loop_slot _ hl e hil hu, List.getD_eq_getElem _ _ hil, he])
          (by simpa using hb)
        simpa using this
  have h1 := key l 0 a _ h (by simp) (fun j hj => by simp) (by simpa using hF0)
  exact ⟨F, ⟨F.continuous, fun t _ => hF t, by rw [h1, hF0]⟩, hF0⟩

/-- A closed walk lifts from any point over its start. -/
lemma exists_LW_of_closed {l : List (Ed Q)} (hl : (skel R).Closed l) {a : Cov S}
    (ha : pr a = (skel R).src (l.head hl.ne)) : ∃ γ : Deck S, LW R a l (γ • a) := by
  have key : ∀ (m : List (Ed Q)) (hm : m ≠ []), (skel R).Fits m → ∀ a : Cov S,
      pr a = (skel R).src (m.head hm) → ∃ b, LW R a m b ∧ pr b = (skel R).tgt (m.getLast hm) := by
    intro m
    induction m with
    | nil => intro hm; exact absurd rfl hm
    | cons e m ih =>
      intro _ hf a ha
      obtain ⟨b, hb⟩ := LStep.exists_of (R := R) ha
      rcases m with _ | ⟨e', m⟩
      · exact ⟨b, .single hb, hb.proj.2⟩
      · obtain ⟨c, hc, hc'⟩ := ih (by simp) hf.tail b (hb.proj.2.trans hf.rel)
        exact ⟨c, .cons hb hc, by rw [List.getLast_cons (by simp)]; exact hc'⟩
  obtain ⟨b, hb, hb'⟩ := key l hl.ne hl.2.1 a ha
  obtain ⟨γ, rfl⟩ := exists_smul (u := a) (v := b) (by rw [ha, hb', hl.2.2])
  exact ⟨γ, hb⟩

/-- Every loop is homotopic to a closed walk on the skeleton. -/
theorem exists_walk (c : Loop S) :
    ∃ (l : List (Ed Q)) (hl : (skel R).Closed l), c.Homotopic ((skel R).loop l hl) := by
  obtain ⟨γ, p, hp⟩ := exists_loopLift c
  obtain ⟨T, -, -⟩ := Tile.exists_mem (R := R) (p 0)
  obtain ⟨l, hl⟩ := reach_all T (T.smul γ)
  have hl' : LW R (T.f (0, 0)) ((false, T.x) :: rev G (false, T.x) :: l) (γ • T.f (0, 0)) :=
    .cons (T.lstep false) (.cons (T.lstep false).rev hl)
  have hc : (skel R).Closed ((false, T.x) :: rev G (false, T.x) :: l) := by
    have := hl'.joins (by simp)
    rw [pr_smul] at this; exact this.closed
  obtain ⟨q, hq, -⟩ := loopLift_of_LW hc hl'
  exact ⟨_, hc, hp.homotopic hq⟩

/-- Homotopic loops have lifts with the same deck transformation. -/
lemma exists_loopLift_of_homotopic {c d : Loop S} (H : c.Homotopic d) {γ : Deck S}
    {p : ℝ → Cov S} (hp : LoopLift c γ p) : ∃ q, LoopLift d γ q := by
  obtain ⟨H⟩ := H
  let H' : C(unitInterval × unitInterval, S) := ⟨fun z => H (z.1, ((z.2 : ℝ) : UnitAddCircle)), by
    fun_prop⟩
  let f : C(unitInterval, Cov S) := ⟨fun t => p t, hp.cont.comp continuous_subtype_val⟩
  have h0 : ∀ t, H' (0, t) = pr (f t) := fun t => by
    change H (0, _) = pr (p t)
    rw [hp.proj _ t.2, H.apply_zero]
  let L := isCov.liftHomotopy H' f h0
  have hL : ∀ z, pr (L z) = H (z.1, ((z.2 : ℝ) : UnitAddCircle)) := fun z =>
    congrFun (isCov.liftHomotopy_lifts H' f h0) z
  have hL0 : ∀ t, L (0, t) = p t := isCov.liftHomotopy_zero H' f h0
  have hcl : L (1, 1) = γ • L (1, 0) := congrFun (lift_unique (g₁ := fun r => L (r, 1))
    (g₂ := fun r => γ • L (r, 0)) (by fun_prop) (by fun_prop)
    (fun r => by simp [hL]) 0 (by simp [hL0, hp.close])) 1
  refine ⟨fun t => L (1, projIcc 0 1 zero_le_one t), by fun_prop, fun t ht => ?_, ?_⟩
  · simp only [hL, projIcc_of_mem _ ht, H.apply_one]
  · simpa using hcl

end
end Fried.Growth
