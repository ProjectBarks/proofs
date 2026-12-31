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

public import Fried.Invariance.Cover

/-! Lifting paths parametrized by `ℝ`, and the endpoint of a lift. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology
open Fried.Growth (cl cl_mem cl_eq PathHom)

noncomputable section

variable {S : Surface}

/-- `q` lifts `p` on `[0, 1]`. -/
structure PLift (p : ℝ → S) (q : ℝ → Cov S) : Prop where
  cont : Continuous q
  proj : ∀ t ∈ Icc (0 : ℝ) 1, pr (q t) = p t

lemma PLift.eqOn {p : ℝ → S} {q q' : ℝ → Cov S} (h : PLift p q) (h' : PLift p q') {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (e : q t₀ = q' t₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    q t = q' t :=
  isCov.eqOn_of_comp_eqOn isPreconnected_Icc h.cont.continuousOn h'.cont.continuousOn
    (fun s hs => (h.proj s hs).trans (h'.proj s hs).symm) ht₀ e ht

lemma PLift.congr {p p' : ℝ → S} {q : ℝ → Cov S} (h : PLift p q)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, p' t = p t) : PLift p' q :=
  ⟨h.cont, fun t ht => (h.proj t ht).trans (e t ht).symm⟩

lemma PLift.smul {p : ℝ → S} {q : ℝ → Cov S} (h : PLift p q) (δ : Deck S) :
    PLift p fun t => δ • q t := ⟨h.cont.const_smul δ, h.proj⟩

lemma PLift.symm {p : ℝ → S} {q : ℝ → Cov S} (h : PLift p q) :
    PLift (fun t => p (1 - t)) fun t => q (1 - t) :=
  ⟨h.cont.comp (by fun_prop), fun t ht => h.proj _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

lemma exists_plift {p : ℝ → S} (hp : Continuous p) {t₀ : ℝ} {a : Cov S} (ha : pr a = p t₀) :
    ∃ q, PLift p q ∧ q t₀ = a := by
  obtain ⟨q, h1, h2⟩ := exists_lift ⟨p, hp⟩ t₀ a ha
  exact ⟨q, ⟨q.continuous, fun t _ => h2 t⟩, h1⟩

/-- `b` is the end of the lift of `p` starting at `a`. -/
def Ends (p : ℝ → S) (a b : Cov S) : Prop := ∃ q, PLift p q ∧ q 0 = a ∧ q 1 = b

lemma Ends.unique {p : ℝ → S} {a b b' : Cov S} (h : Ends p a b) (h' : Ends p a b') : b = b' := by
  obtain ⟨q, hq, rfl, rfl⟩ := h
  obtain ⟨q', hq', e, rfl⟩ := h'
  exact hq.eqOn hq' Growth.mem01 e.symm Growth.mem11

lemma Ends.congr {p p' : ℝ → S} {a b : Cov S} (h : Ends p a b)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, p' t = p t) : Ends p' a b := by
  obtain ⟨q, hq, h⟩ := h; exact ⟨q, hq.congr e, h⟩

lemma Ends.smul {p : ℝ → S} {a b : Cov S} (h : Ends p a b) (δ : Deck S) :
    Ends p (δ • a) (δ • b) := by
  obtain ⟨q, hq, rfl, rfl⟩ := h; exact ⟨_, hq.smul δ, rfl, rfl⟩

lemma Ends.symm {p : ℝ → S} {a b : Cov S} (h : Ends p a b) : Ends (fun t => p (1 - t)) b a := by
  obtain ⟨q, hq, rfl, rfl⟩ := h; exact ⟨_, hq.symm, by simp, by simp⟩

lemma Ends.pr0 {p : ℝ → S} {a b : Cov S} (h : Ends p a b) : pr a = p 0 := by
  obtain ⟨q, hq, rfl, rfl⟩ := h; exact hq.proj 0 Growth.mem01

lemma Ends.pr1 {p : ℝ → S} {a b : Cov S} (h : Ends p a b) : pr b = p 1 := by
  obtain ⟨q, hq, rfl, rfl⟩ := h; exact hq.proj 1 Growth.mem11

lemma exists_ends {p : ℝ → S} (hp : Continuous p) {a : Cov S} (ha : pr a = p 0) :
    ∃ b, Ends p a b := by
  obtain ⟨q, hq, rfl⟩ := exists_plift hp ha
  exact ⟨_, q, hq, rfl, rfl⟩

lemma Ends.map {p : ℝ → S} {a b : Cov S} (h : Ends p a b) {f : S → S} {T : C(Cov S, Cov S)}
    (hT : Lifts T f) : Ends (fun t => f (p t)) (T a) (T b) := by
  obtain ⟨q, hq, rfl, rfl⟩ := h
  exact ⟨fun t => T (q t), ⟨T.continuous.comp hq.cont, fun t ht => by rw [hT, hq.proj t ht]⟩,
    rfl, rfl⟩

/-- Homotopic paths have lifts with the same end. -/
lemma Ends.of_hom {p p' : ℝ → S} (H : PathHom p p') {a b : Cov S} (h : Ends p a b) :
    Ends p' a b := by
  obtain ⟨q, hq, rfl, rfl⟩ := h
  obtain ⟨L, hL0, hL⟩ := exists_lift (A := ℝ × ℝ) ⟨_, H.cont⟩ (0, 0) (q 0) (by
    change _ = H.H (cl 0) (cl 0)
    rw [cl_eq Growth.mem01, H.zero _ Growth.mem01, hq.proj _ Growth.mem01])
  have hL' : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, pr (L (r, t)) = H.H r t :=
    fun r hr t ht => by
      rw [hL]; change H.H (cl r) (cl t) = _; rw [cl_eq hr, cl_eq ht]
  have bot : PLift p fun t => L (0, t) := ⟨by fun_prop, fun t ht => by
    rw [hL' 0 Growth.mem01 t ht, H.zero t ht]⟩
  have side : ∀ t ∈ Icc (0 : ℝ) 1, (∀ r ∈ Icc (0 : ℝ) 1, H.H r t = p t) →
      L (1, t) = L (0, t) := fun t ht hs =>
    isCov.constOn_of_comp isPreconnected_Icc (g := fun r => L (r, t)) (by fun_prop)
      (fun r hr r' hr' => by rw [hL' r hr t ht, hL' r' hr' t ht, hs r hr, hs r' hr'])
      Growth.mem11 Growth.mem01
  refine ⟨fun t => L (1, t), ⟨by fun_prop, fun t ht => ?_⟩, ?_, ?_⟩
  · rw [hL' 1 Growth.mem11 t ht, H.one t ht]
  · exact (side 0 Growth.mem01 H.left).trans hL0
  · exact (side 1 Growth.mem11 H.right).trans (bot.eqOn hq Growth.mem01 hL0 Growth.mem11)

/-! ### Lifting walks in a graph -/

section Walk
variable {E : Type} (Γ : Growth.Graph E S)

/-- The walk `l` lifted from `a` ends at `b`. -/
inductive Wk : Cov S → List E → Cov S → Prop
  | nil (a : Cov S) : Wk a [] a
  | cons {a b c : Cov S} {e : E} {l : List E} : Ends (Γ.path e) a b → Wk b l c → Wk a (e :: l) c

variable {Γ}

lemma Wk.single {a b : Cov S} {e : E} (h : Ends (Γ.path e) a b) : Wk Γ a [e] b := .cons h (.nil b)

lemma Wk.append {a b c : Cov S} {l l' : List E} (h : Wk Γ a l b) (h' : Wk Γ b l' c) :
    Wk Γ a (l ++ l') c := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

lemma Wk.unique {a b b' : Cov S} {l : List E} (h : Wk Γ a l b) (h' : Wk Γ a l b') : b = b' := by
  induction h with
  | nil => cases h'; rfl
  | cons h _ ih =>
    cases h' with
    | cons h' t' => obtain rfl := h.unique h'; exact ih t'

lemma Wk.smul {a b : Cov S} {l : List E} (h : Wk Γ a l b) (δ : Deck S) :
    Wk Γ (δ • a) l (δ • b) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.smul δ) ih

lemma Wk.reverse {rev : E → E} (hr : ∀ e u, Γ.path (rev e) u = Γ.path e (1 - u))
    {a b : Cov S} {l : List E} (h : Wk Γ a l b) : Wk Γ b (l.reverse.map rev) a := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    rw [List.reverse_cons, List.map_append]
    exact ih.append (.single (h.symm.congr fun u _ => hr _ u))

lemma Wk.joins {a b : Cov S} {l : List E} (h : Wk Γ a l b) (hl : l ≠ []) :
    Γ.Joins l (pr a) (pr b) := by
  induction h with
  | nil => exact absurd rfl hl
  | @cons a b c e l h t ih =>
    have h1 : Γ.Joins [e] (pr a) (pr b) := by rw [h.pr0, h.pr1]; exact Growth.Graph.joins_single e
    by_cases hl' : l = []
    · subst hl'; cases t; exact h1
    · exact h1.append (ih hl')

/-- Substitute a walk for each edge. -/
lemma Wk.flatMap {T : Cov S → Cov S} {σ : E → List E}
    (hσ : ∀ e a b, Ends (Γ.path e) a b → Wk Γ (T a) (σ e) (T b))
    {a b : Cov S} {l : List E} (h : Wk Γ a l b) : Wk Γ (T a) (l.flatMap σ) (T b) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => rw [List.flatMap_cons]; exact (hσ _ _ _ h).append ih

/-- A lifted path running one edge per unit gives a lifted walk. -/
lemma wk_of_path {l : List E} {q : ℝ → Cov S} (hq : Continuous q)
    (h : ∀ j (hj : j < l.length), ∀ u ∈ Icc (0 : ℝ) 1, pr (q (j + u)) = Γ.path l[j] u) :
    Wk Γ (q 0) l (q l.length) := by
  induction l generalizing q with
  | nil => simpa using Wk.nil (Γ := Γ) (q 0)
  | cons e l ih =>
    have h1 : Ends (Γ.path e) (q 0) (q 1) :=
      ⟨q, ⟨hq, fun u hu => by have := h 0 (by simp) u hu; rwa [Nat.cast_zero, zero_add] at this⟩, rfl, rfl⟩
    have h2 := ih (q := fun t => q (t + 1)) (by fun_prop) fun j hj u hu => by
      have := h (j + 1) (by simpa using hj) u hu
      rw [List.getElem_cons_succ] at this
      rw [← this]; congr 2; push_cast; ring
    simp only [zero_add] at h2
    simpa using Wk.cons h1 h2

lemma wk_of_along {l : List E} {x y : S} (hj : Γ.Joins l x y) {a b : Cov S}
    (h : Ends (Γ.along l hj.1) a b) : Wk Γ a l b := by
  obtain ⟨q, hq, rfl, rfl⟩ := h
  have hN : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hj.1
  have := wk_of_path (Γ := Γ) (l := l) (q := fun t => q (t / l.length))
    (hq.cont.comp (by fun_prop)) fun j hj' u hu => by
      have hjr : (j : ℝ) + 1 ≤ l.length := by exact_mod_cast hj'
      rw [hq.proj _ ⟨div_nonneg (by linarith [hu.1, j.cast_nonneg (α := ℝ)]) hN.le,
        (div_le_one hN).2 (by linarith [hu.2])⟩, Γ.along_apply' l hj.1 hj.2.1 hj' hu]
  simpa [hN.ne'] using this

/-- A lifted walk from `a` to `γ • a` closes up to a loop with deck transformation `γ`. -/
lemma Wk.loopLift {l : List E} {a : Cov S} {γ : Deck S} (h : Wk Γ a l (γ • a)) (hl : l ≠ []) :
    ∃ (hc : Γ.Closed l) (p : ℝ → Cov S), LoopLift (Γ.loop l hc) γ p := by
  have hc : Γ.Closed l := by
    have := h.joins hl; rw [pr_smul] at this; exact this.closed
  have h0 : pr a = Γ.run l hc.ne 0 := by
    have := Γ.run_apply hc 0 Growth.mem01
    simp only [Int.cast_zero, add_zero] at this
    rw [this, ← (h.joins hl).2.2.1, List.head_eq_getElem]
    exact congrArg (Γ.path · 0) (Growth.cyc_nat l hc.ne (List.length_pos_iff.2 hl)).symm
  obtain ⟨q, hq0, hq⟩ := exists_lift ⟨Γ.run l hc.ne, Γ.continuous_run hc⟩ 0 a h0
  have hq' : ∀ t, pr (q t) = Γ.run l hc.ne t := hq
  have hw : Wk Γ (q 0) l (q l.length) := wk_of_path q.continuous fun j hj u hu => by
    have := Γ.run_apply hc j hu
    rw [Int.cast_natCast, Growth.cyc_nat l _ hj] at this
    rw [hq', this]
  rw [hq0] at hw
  exact ⟨hc, fun t => q (l.length * t), q.continuous.comp (by fun_prop),
    fun t _ => by rw [hq', Growth.Graph.loop_apply], by simp [hq0, hw.unique h]⟩

end Walk

end
end Fried.Invariance
