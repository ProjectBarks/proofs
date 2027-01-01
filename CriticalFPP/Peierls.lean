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

public import CriticalFPP.Hammersley

/-!
# Nontriviality of the critical probability

A Peierls argument in a coordinate half plane shows that `θ(31/32) > 0`. Together with
Hammersley's lemma this gives `0 < p_c < 1` for `d ≥ 2`.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

/-! ### The dual graph of a finite set in the half plane -/

abbrev Pt := ℤ × ℤ
/-- `(vertical?, positive?)`. -/
abbrev D4 := Bool × Bool

def st (v : Pt) (a : D4) : Pt :=
  if a.1 then (v.1, v.2 + sg a.2) else (v.1 + sg a.2, v.2)

def op (a : D4) : D4 := (a.1, !a.2)

@[simp] lemma st_op (v : Pt) (a : D4) : st (st v a) (op a) = v := by
  obtain ⟨x, y⟩ := v; obtain ⟨b, c⟩ := a; cases b <;> cases c <;> simp [st, op, sg]

/-- The lower endpoint of the dual edge. -/
def lo (v : Pt) (a : D4) : Pt := if a.2 then v else st v a

/-- The two primal sites separated by the dual edge. -/
def pr1 (v : Pt) (a : D4) : Pt := if a.1 then ((lo v a).1, (lo v a).2 + 1) else ((lo v a).1 + 1, (lo v a).2)
def pr2 (v : Pt) (a : D4) : Pt := ((lo v a).1 + 1, (lo v a).2 + 1)

lemma lo_op (v : Pt) (a : D4) : lo (st v a) (op a) = lo v a := by
  obtain ⟨b, c⟩ := a; cases c
  · simp [lo, op]
  · exact st_op v (b, true)

lemma pr1_op (v : Pt) (a : D4) : pr1 (st v a) (op a) = pr1 v a := by
  simp only [pr1, lo_op]; rfl
lemma pr2_op (v : Pt) (a : D4) : pr2 (st v a) (op a) = pr2 v a := by simp only [pr2, lo_op]

section Dual
variable (C : Pt → Prop)

def cut (v : Pt) (a : D4) : Prop := 0 ≤ (pr1 v a).2 ∧ ¬ (C (pr1 v a) ↔ C (pr2 v a))

lemma cut_op (v : Pt) (a : D4) : cut C (st v a) (op a) ↔ cut C v a := by
  simp only [cut, pr1_op, pr2_op]

def bt (P : Prop) : ZMod 2 := if P then 1 else 0

lemma bt_xor (P Q : Prop) : bt (¬ (P ↔ Q)) = bt P + bt Q := by
  unfold bt; by_cases P <;> by_cases Q <;> simp [*] <;> decide

lemma bt_and (P Q : Prop) : bt (P ∧ Q) = bt P * bt Q := by
  unfold bt; by_cases P <;> by_cases Q <;> simp [*]

def deg (v : Pt) : ZMod 2 := ∑ a : D4, bt (cut C v a)

lemma sum_D4 (f : D4 → ZMod 2) :
    ∑ a, f a = f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  simp [Fintype.sum_prod_type]; ring

lemma deg_even (v : Pt) (h : 0 ≤ v.2) : deg C v = 0 := by
  have h1 : 0 ≤ v.2 + 1 := by omega
  simp only [deg, sum_D4, cut, pr1, pr2, lo, st, sg]
  simp only [ite_true, Bool.false_eq_true, ite_false, add_neg_cancel_right, sub_add_cancel,
    ← sub_eq_add_neg, h, h1, true_and, bt_xor]
  have : ∀ a b c e : ZMod 2, a + b + (c + e) + (b + e) + (a + c) = 0 := by decide
  convert this (bt (C (v.1, v.2 + 1))) (bt (C (v.1 + 1, v.2 + 1))) (bt (C (v.1, v.2)))
    (bt (C (v.1 + 1, v.2))) using 2 <;> ring

lemma deg_bot (x : ℤ) : deg C (x, -1) = bt (¬ (C (x, 0) ↔ C (x + 1, 0))) := by
  simp [deg, sum_D4, cut, pr1, pr2, lo, st, sg, bt]

lemma cut_ge {v : Pt} {a : D4} (h : cut C v a) : -1 ≤ v.2 := by
  obtain ⟨x, y⟩ := v; obtain ⟨b, c⟩ := a
  have := h.1
  cases b <;> cases c <;> simp [pr1, lo, st, sg] at this ⊢ <;> omega

def dbox (N : ℕ) : Finset Pt := Icc (-(N : ℤ) - 1) N ×ˢ Icc (-1 : ℤ) N

lemma mem_dbox {N : ℕ} {v : Pt} : v ∈ dbox N ↔ -(N : ℤ) - 1 ≤ v.1 ∧ v.1 ≤ N ∧ -1 ≤ v.2 ∧ v.2 ≤ N := by
  simp [dbox, and_assoc]

def dadj (v w : Pt) : Prop := ∃ a, cut C v a ∧ st v a = w

variable {C} {N : ℕ} (hC : ∀ w, C w → -(N : ℤ) ≤ w.1 ∧ w.1 ≤ N ∧ 0 ≤ w.2 ∧ w.2 ≤ N)
include hC

lemma cut_mem {v : Pt} {a : D4} (h : cut C v a) : v ∈ dbox N := by
  have h0 := h.1
  have : (∃ w, C w ∧ (w = pr1 v a ∨ w = pr2 v a)) := by
    by_cases h1 : C (pr1 v a)
    · exact ⟨_, h1, Or.inl rfl⟩
    · exact ⟨_, by_contra fun h2 => h.2 (iff_of_false h1 h2), Or.inr rfl⟩
  obtain ⟨w, hw, hw'⟩ := this
  have := hC w hw
  rw [mem_dbox]
  obtain ⟨x, y⟩ := v; obtain ⟨b, c⟩ := a
  rcases hw' with rfl | rfl <;> cases b <;> cases c <;> simp [pr1, pr2, lo, st, sg] at * <;> omega


omit hC in
lemma dadj_symm {v w : Pt} (h : dadj C v w) : dadj C w v := by
  obtain ⟨a, h, rfl⟩ := h
  exact ⟨op a, (cut_op C v a).2 h, st_op v a⟩

lemma sum_deg_zero (R : Pt → Prop) (hR : ∀ v w, dadj C v w → (R v ↔ R w)) :
    ∑ v ∈ (dbox N).filter R, deg C v = 0 := by
  set B := (dbox N).filter R
  have key : ∀ b : Bool, ∑ v ∈ B, bt (cut C v (b, false)) = ∑ v ∈ B, bt (cut C v (b, true)) := by
    intro b
    have e1 : ∀ c, ∑ v ∈ B, bt (cut C v (b, c)) = ∑ v ∈ B.filter fun v => cut C v (b, c), 1 := by
      intro c; rw [sum_filter (s := B)]; rfl
    rw [e1, e1]
    refine sum_nbij' (fun v => st v (b, false)) (fun v => st v (b, true)) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro v hv
      obtain ⟨hv, hc⟩ := mem_filter.1 hv
      have hc' : cut C (st v (b, false)) (b, true) := (cut_op C v (b, false)).2 hc
      exact mem_filter.2 ⟨mem_filter.2 ⟨cut_mem hC hc',
        (hR _ _ ⟨_, hc, rfl⟩).1 (mem_filter.1 hv).2⟩, hc'⟩
    · intro v hv
      obtain ⟨hv, hc⟩ := mem_filter.1 hv
      have hc' : cut C (st v (b, true)) (b, false) := (cut_op C v (b, true)).2 hc
      exact mem_filter.2 ⟨mem_filter.2 ⟨cut_mem hC hc',
        (hR _ _ ⟨_, hc, rfl⟩).1 (mem_filter.1 hv).2⟩, hc'⟩
    · exact fun v _ => st_op v (b, false)
    · exact fun v _ => st_op v (b, true)
  simp only [deg, sum_D4, sum_add_distrib, key]
  generalize ∑ v ∈ B, bt (cut C v (true, true)) = s
  generalize ∑ v ∈ B, bt (cut C v (false, true)) = t
  revert s t; decide

omit hC in
lemma tele (f : ℤ → Prop) (x : ℤ) (k : ℕ) :
    ∑ i ∈ Ico (x - k) x, bt (¬ (f i ↔ f (i + 1))) = bt (f (x - k)) + bt (f x) := by
  induction k with
  | zero => simp only [CharP.cast_eq_zero, sub_zero, Ico_self, sum_empty]; generalize bt (f x) = s; revert s; decide
  | succ k ih =>
    rw [show x - ((k + 1 : ℕ) : ℤ) = x - k - 1 by push_cast; ring,
      ← insert_Ico_add_one_left_eq_Ico (by omega), sum_insert (by simp), sub_add_cancel, ih, bt_xor]
    generalize bt (f (x - k - 1)) = s; generalize bt (f (x - k)) = t; generalize bt (f x) = r
    revert s t r; decide

lemma cross (h0 : C (0, 0)) :
    ∃ s t : ℤ, s < 0 ∧ 0 ≤ t ∧ ReflTransGen (dadj C) (s, -1) (t, -1) := by
  by_contra hne
  push Not at hne
  let R : Pt → Prop := fun v => ∃ s : ℤ, s < 0 ∧ ReflTransGen (dadj C) (s, -1) v
  have hR : ∀ v w, dadj C v w → (R v ↔ R w) := fun v w h =>
    ⟨fun ⟨s, hs, hr⟩ => ⟨s, hs, hr.tail h⟩, fun ⟨s, hs, hr⟩ => ⟨s, hs, hr.tail (dadj_symm h)⟩⟩
  have h1 := sum_deg_zero hC R hR
  have h2 : ∑ v ∈ (dbox N).filter R, deg C v =
      ∑ i ∈ Ico ((0 : ℤ) - ((N + 1 : ℕ) : ℤ)) 0, bt (¬ (C (i, 0) ↔ C (i + 1, 0))) := by
    rw [← sum_subset (s₁ := (Ico ((0 : ℤ) - ((N + 1 : ℕ) : ℤ)) 0).image fun i => (i, (-1 : ℤ)))]
    · rw [sum_image fun _ _ _ _ h => (Prod.ext_iff.1 h).1]
      exact sum_congr rfl fun i _ => deg_bot C i
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      rw [mem_Ico] at hi; push_cast at hi
      exact mem_filter.2 ⟨mem_dbox.2 (by dsimp only; omega), i, hi.2, ReflTransGen.refl⟩
    · rintro ⟨x, y⟩ hv hv'
      obtain ⟨hb, s, hs, hr⟩ := mem_filter.1 hv
      rw [mem_dbox] at hb; dsimp only at hb
      by_cases hy : 0 ≤ y
      · exact deg_even C _ hy
      obtain rfl : y = -1 := by omega
      by_cases hx : 0 ≤ x
      · exact absurd hr (hne s x hs hx)
      exact absurd (mem_image.2 ⟨x, mem_Ico.2 (by push_cast; omega), rfl⟩) hv'
  rw [h2, tele fun i => C (i, 0)] at h1
  have : ¬ C ((0 : ℤ) - ((N + 1 : ℕ) : ℤ), 0) := fun h => by
    have := (hC _ h).1; push_cast at this; omega
  rw [bt, bt, ite_eq_right this, ite_eq_left h0] at h1; exact absurd h1 (by decide)

end Dual
end
end CriticalFPP.Proof

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

/-- Endpoint of a walk. -/
def wend : Pt → List D4 → Pt
  | v, [] => v
  | v, a :: l => wend (st v a) l

/-- Vertices of a walk. -/
def wvs : Pt → List D4 → List Pt
  | v, [] => [v]
  | v, a :: l => v :: wvs (st v a) l

/-- Steps of a walk. -/
def wss : Pt → List D4 → List (Pt × D4)
  | _, [] => []
  | v, a :: l => (v, a) :: wss (st v a) l

lemma wss_length (v : Pt) (l : List D4) : (wss v l).length = l.length := by
  induction l generalizing v <;> simp [wss, *]

lemma mem_wvs (v : Pt) (l : List D4) : v ∈ wvs v l := by cases l <;> simp [wvs]

lemma wend_mem (v : Pt) (l : List D4) : wend v l ∈ wvs v l := by
  induction l generalizing v with
  | nil => simp [wvs, wend]
  | cons a l ih => exact List.mem_cons_of_mem _ (ih _)

lemma wend_le (v : Pt) (l : List D4) : (wend v l).1 ≤ v.1 + l.length := by
  induction l generalizing v with
  | nil => simp [wend]
  | cons a l ih =>
    have := ih (st v a)
    have : (st v a).1 ≤ v.1 + 1 := by
      obtain ⟨b, c⟩ := a; cases b <;> cases c <;> simp [st, sg]
    simp only [wend, List.length_cons]; push_cast; omega

lemma wss_mem {v : Pt} {l : List D4} {q : Pt × D4} (h : q ∈ wss v l) :
    q.1 ∈ wvs v l ∧ st q.1 q.2 ∈ wvs v l := by
  induction l generalizing v with
  | nil => simp [wss] at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (mem_wvs _ _)⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

/-- The edge set of a dual step. -/
def dkey (q : Pt × D4) : Sym2 Pt := s(q.1, st q.1 q.2)

lemma wss_nodup {v : Pt} {l : List D4} (hn : (wvs v l).Nodup) : ((wss v l).map dkey).Nodup := by
  induction l generalizing v with
  | nil => simp [wss]
  | cons a l ih =>
    have hn' := List.nodup_cons.1 (show (v :: wvs (st v a) l).Nodup from hn)
    refine List.nodup_cons.2 ⟨fun h => ?_, ih hn'.2⟩
    obtain ⟨q, hq, he⟩ := List.mem_map.1 h
    have := wss_mem hq
    rcases Sym2.eq_iff.1 he with ⟨e, _⟩ | ⟨_, e⟩
    · exact hn'.1 (cast (congrArg (· ∈ wvs (st v a) l) e) this.1)
    · exact hn'.1 (cast (congrArg (· ∈ wvs (st v a) l) e) this.2)

lemma suffix_walk {v w : Pt} {l : List D4} (h : w ∈ wvs v l) :
    ∃ l', l'.length ≤ l.length ∧ wend w l' = wend v l ∧ (wss w l').Sublist (wss v l) := by
  induction l generalizing v with
  | nil => simp [wvs] at h; subst h; exact ⟨[], le_rfl, rfl, List.Sublist.refl _⟩
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, le_rfl, rfl, List.Sublist.refl _⟩
    · obtain ⟨l', h1, h2, h3⟩ := ih h
      exact ⟨l', h1.trans (Nat.le_succ _), h2, h3.cons _⟩

lemma exists_walk {C : Pt → Prop} {v w : Pt} (h : ReflTransGen (dadj C) v w) :
    ∃ l, wend v l = w ∧ ∀ q ∈ wss v l, cut C q.1 q.2 := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl, by simp [wss]⟩
  | head hs _ ih =>
    obtain ⟨a, hc, rfl⟩ := hs
    obtain ⟨l, h1, h2⟩ := ih
    exact ⟨a :: l, h1, List.forall_mem_cons.2 ⟨hc, h2⟩⟩

lemma nodup_walk {C : Pt → Prop} {v w : Pt} (h : ReflTransGen (dadj C) v w) :
    ∃ l, wend v l = w ∧ (∀ q ∈ wss v l, cut C q.1 q.2) ∧ (wvs v l).Nodup := by
  have hex : ∃ k l, l.length = k ∧ wend v l = w ∧ ∀ q ∈ wss v l, cut C q.1 q.2 :=
    let ⟨l, h⟩ := exists_walk h; ⟨_, l, rfl, h⟩
  obtain ⟨l, hl, h1, h2⟩ := Nat.find_spec hex
  have hmin : ∀ l', wend v l' = w → (∀ q ∈ wss v l', cut C q.1 q.2) → l.length ≤ l'.length :=
    fun l' a b => hl ▸ Nat.find_min' hex ⟨l', rfl, a, b⟩
  refine ⟨l, h1, h2, ?_⟩
  clear hl hex h
  induction l generalizing v with
  | nil => simp [wvs]
  | cons a l ih =>
    obtain ⟨h3, h4⟩ := List.forall_mem_cons.1 h2
    refine List.nodup_cons.2 ⟨fun hv => ?_, ih h1 h4 fun l' a1 a2 => ?_⟩
    · obtain ⟨l', b1, b2, b3⟩ := suffix_walk hv
      have := hmin l' (b2.trans h1) fun q hq => h4 q (b3.subset hq)
      simp at this; omega
    · have := hmin (a :: l') a1 (List.forall_mem_cons.2 ⟨h3, a2⟩)
      simpa using this

/-- All walks of length `k`. -/
def walks : ℕ → Finset (List D4)
  | 0 => {[]}
  | k + 1 => ((univ : Finset D4) ×ˢ walks k).image fun q => q.1 :: q.2

lemma mem_walks (l : List D4) : l ∈ walks l.length := by
  induction l with
  | nil => simp [walks]
  | cons a l ih => exact mem_image.2 ⟨(a, l), by simp [ih], rfl⟩

lemma length_of_mem_walks {k : ℕ} {l : List D4} (h : l ∈ walks k) : l.length = k := by
  induction k generalizing l with
  | zero => simp [walks] at h; simp [h]
  | succ k ih =>
    obtain ⟨q, hq, rfl⟩ := mem_image.1 h
    simp [ih (mem_product.1 hq).2]

lemma card_walks (k : ℕ) : (walks k).card ≤ 4 ^ k := by
  induction k with
  | zero => simp [walks]
  | succ k ih =>
    refine card_image_le.trans ?_
    rw [card_product, pow_succ']
    exact Nat.mul_le_mul (by simp) ih

end
end CriticalFPP.Proof

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section Pei
variable {d : ℕ} (hd : 2 ≤ d)

def i0 : Fin d := ⟨0, by omega⟩
def i1 : Fin d := ⟨1, by omega⟩

lemma i01 : i0 hd ≠ i1 hd := by simp [i0, i1]

def emb (w : Pt) : Site d := fun i => if i = i0 hd then w.1 else if i = i1 hd then w.2 else 0

@[simp] lemma emb0 (w : Pt) : emb hd w (i0 hd) = w.1 := by simp [emb]
@[simp] lemma emb1 (w : Pt) : emb hd w (i1 hd) = w.2 := by simp [emb, (i01 hd).symm]
lemma emb_zero : emb hd (0, 0) = 0 := by funext i; simp [emb]

lemma emb_inj : Function.Injective (emb hd) := fun v w h =>
  Prod.ext (by simpa using congrFun h (i0 hd)) (by simpa using congrFun h (i1 hd))

lemma adj_pr (v : Pt) (a : D4) : Adj (emb hd (pr1 v a)) (emb hd (pr2 v a)) := by
  by_cases h : a.1
  · convert adj_mv (emb hd (pr1 v a)) (i0 hd, true) using 1
    funext i
    by_cases h0 : i = i0 hd
    · subst h0; simp [mv, pr1, pr2, h, sg]
    · rw [mv_ne _ _ h0]; simp [emb, pr1, pr2, h, h0]
  · convert adj_mv (emb hd (pr1 v a)) (i1 hd, true) using 1
    funext i
    by_cases h1 : i = i1 hd
    · subst h1; simp [mv, pr1, pr2, h, sg]
    · rw [mv_ne _ _ h1]; simp [emb, pr1, pr2, h, h1]

def pedge (q : Pt × D4) : Edge d := edg (adj_pr hd q.1 q.2)

lemma pedge_inj {q q' : Pt × D4} (h : pedge hd q = pedge hd q') : dkey q = dkey q' := by
  have key : ∀ q : Pt × D4, dkey q = if (pr1 q.1 q.2).2 = (pr2 q.1 q.2).2 then
      s(((pr1 q.1 q.2).1, (pr1 q.1 q.2).2 - 1), pr1 q.1 q.2) else
      s(((pr1 q.1 q.2).1 - 1, (pr1 q.1 q.2).2), pr1 q.1 q.2) := by
    rintro ⟨⟨x, y⟩, b, c⟩
    cases b <;> cases c <;> simp [dkey, pr1, pr2, lo, st, sg, sub_eq_add_neg]
  rw [key, key]
  rcases (edg_eq _ _).1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [emb_inj hd e1, emb_inj hd e2]
  · have e1 := emb_inj hd e1
    have e2 := emb_inj hd e2
    have : (pr1 q.1 q.2).1 + (pr1 q.1 q.2).2 < (pr2 q.1 q.2).1 + (pr2 q.1 q.2).2 := by
      unfold pr1 pr2; split_ifs <;> simp
    have : (pr1 q'.1 q'.2).1 + (pr1 q'.1 q'.2).2 < (pr2 q'.1 q'.2).1 + (pr2 q'.1 q'.2).2 := by
      unfold pr1 pr2; split_ifs <;> simp
    rw [e1, ← e2] at *; omega

/-- The cluster of the origin in the half plane. -/
def hcl (ω : Config d) (w : Pt) : Prop :=
  Rch ω (ins {x | ∃ w : Pt, 0 ≤ w.2 ∧ emb hd w = x}) 0 (emb hd w)

lemma hcl_closed {ω : Config d} {q : Pt × D4} (h : cut (hcl hd ω) q.1 q.2) :
    ω (pedge hd q) = false := by
  by_contra hc
  have ho : ω (edg (adj_pr hd q.1 q.2)) = true := by simpa [pedge] using hc
  have h2 : 0 ≤ (pr2 q.1 q.2).2 := by
    have := h.1; unfold pr1 at this; unfold pr2; split_ifs at this <;> simp at this ⊢ <;> omega
  have hs : Rch ω (ins {x | ∃ w : Pt, 0 ≤ w.2 ∧ emb hd w = x}) (emb hd (pr1 q.1 q.2))
      (emb hd (pr2 q.1 q.2)) := Rch.single _ ⟨⟨_, h.1, rfl⟩, ⟨_, h2, rfl⟩⟩ ho
  exact h.2 ⟨fun g => g.trans hs, fun g => g.trans hs.symm⟩

def cedges (s : ℤ) (l : List D4) : Finset (Edge d) := ((wss (s, -1) l).map (pedge hd)).toFinset

/-- Candidate contours of length `k`. -/
def cands (k : ℕ) : Finset (ℤ × List D4) :=
  ((Ico (-(k : ℤ)) 0) ×ˢ walks k).filter fun c => (cedges hd c.1 c.2).card = k

lemma wss_fst (v : Pt) (l : List D4) : wvs v l = (wss v l).map Prod.fst ++ [wend v l] := by
  induction l generalizing v <;> simp [wvs, wss, wend, *]

lemma fst_nodup {v : Pt} {l : List D4} (h : (wvs v l).Nodup) : ((wss v l).map Prod.fst).Nodup :=
  (List.nodup_append.1 (wss_fst v l ▸ h)).1

lemma exists_cand {ω : Config d} {n : ℕ} (h : ¬ Arm 0 n ω) :
    ∃ k ∈ range ((dbox n).card + 1), ∃ c ∈ cands hd k, ∀ e ∈ cedges hd c.1 c.2, ω e = false := by
  have hC : ∀ w, hcl hd ω w → -(n : ℤ) ≤ w.1 ∧ w.1 ≤ n ∧ 0 ≤ w.2 ∧ w.2 ≤ n := by
    intro w hw
    have hlt : supNorm (emb hd w) < n := by
      by_contra hc; exact h (Arm.of_rch hw (by rw [sub_zero]; omega))
    have := le_supNorm (emb hd w) (i0 hd)
    have := le_supNorm (emb hd w) (i1 hd)
    rw [emb0] at *; rw [emb1] at *
    have : 0 ≤ w.2 := by
      rcases ReflTransGen.cases_tail hw with e | ⟨_, _, _, ⟨_, w', hw', e⟩, _⟩
      · rw [← emb_zero hd] at e; rw [emb_inj hd e]
      · rwa [emb_inj hd e] at hw'
    omega
  obtain ⟨s, t, hs, ht, hr⟩ := cross hC (show hcl hd ω (0, 0) by
    rw [hcl, emb_zero]; exact ReflTransGen.refl)
  obtain ⟨l, hl, hc, hn⟩ := nodup_walk hr
  have hlen := wend_le (s, -1) l
  rw [hl] at hlen; dsimp only at hlen
  have hcard : (cedges hd s l).card = l.length := by
    rw [cedges, List.toFinset_card_of_nodup, List.length_map, wss_length]
    exact List.pairwise_map.2 ((List.pairwise_map.1 (wss_nodup hn)).imp fun hne e =>
        hne (pedge_inj hd e))
  have hle : l.length ≤ (dbox n).card := by
    rw [← wss_length (s, -1) l, ← List.length_map (f := Prod.fst),
      ← List.toFinset_card_of_nodup (fst_nodup hn)]
    refine card_le_card fun v hv => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    exact cut_mem hC (hc q hq)
  refine ⟨l.length, mem_range.2 (by omega), (s, l), mem_filter.2 ⟨mem_product.2
    ⟨mem_Ico.2 ⟨by dsimp only; omega, hs⟩, mem_walks l⟩, hcard⟩, fun e he => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
  exact hcl_closed hd (hc q hq)

end Pei
end
end CriticalFPP.Proof

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

lemma cand_bound {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    Pb (31 / 32) (fun ω => ∃ c ∈ cands hd k, ∀ e ∈ cedges hd c.1 c.2, ω e = false) ≤
      if k = 0 then 0 else (1 / 4) ^ k := by
  have hp : (0 : ℝ) ≤ 31 / 32 ∧ (31 / 32 : ℝ) ≤ 1 := by norm_num
  refine (Pb_union _ _ _).trans ?_
  rw [sum_congr rfl (g := fun _ => (1 / 32 : ℝ) ^ k) fun c hc => by
    rw [Pb_all hp _ false, (mem_filter.1 hc).2]; norm_num, sum_const, nsmul_eq_mul]
  have hcard : (cands hd k).card ≤ 8 ^ k := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, Int.card_Ico, show (8 : ℕ) = 2 * 4 from rfl, mul_pow]
    exact Nat.mul_le_mul (by simpa using (Nat.lt_two_pow_self (n := k)).le) (card_walks k)
  split_ifs with hk
  · subst hk; simp [cands]
  · calc _ ≤ ((8 ^ k : ℕ) : ℝ) * (1 / 32) ^ k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by push_cast; rw [← mul_pow]; norm_num

lemma theta_pos {d : ℕ} (hd : 2 ≤ d) : 0 < theta d (31 / 32) := by
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_theta _ fun n => ?_)
  have h1 : 1 - u d (31 / 32) n ≤ ∑ k ∈ range ((dbox n).card + 1),
      if k = 0 then (0 : ℝ) else (1 / 4) ^ k := by
    rw [u, ← Pb_not _ (Arm.loc 0 n)]
    exact (Pb_mono _ fun ω h => exists_cand hd h).trans
      ((Pb_union _ _ _).trans (sum_le_sum fun k _ => cand_bound hd k))
  have h2 : ∀ K, ∑ k ∈ range (K + 1), (if k = 0 then (0 : ℝ) else (1 / 4) ^ k) =
      (1 - (1 / 4) ^ K) / 3 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [sum_range_succ, ih]; simp; ring
  rw [h2] at h1
  have : (0 : ℝ) ≤ (1 / 4) ^ (dbox n).card := by positivity
  linarith

lemma pc_spec {d : ℕ} (hd : 2 ≤ d) : 0 < pc d ∧ pc d < 1 ∧ ∀ n, 1 ≤ phi d (pc d) n :=
  pc_props hd (by norm_num) (theta_pos hd)

end
end CriticalFPP.Proof

