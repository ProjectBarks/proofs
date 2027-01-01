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

public import CriticalFPP.Potential

/-!
# Subdivision of edges

Replacing each edge by a chain of `N` edges with 0/1 weights gives the passage time of the
original graph in which each edge carries the number of closed edges of its chain.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real
open Classical

noncomputable section

/-! ### Distances with general weights -/

section Gen
variable {V E : Type*} [Fintype E] {G : Multigraph V E} {S A : Set V}

lemma walk_to_path {w : E → ℕ} {x y : V} {c : ℕ} (h : G.Walk w x y c) : Path (gstep G w) x y c := by
  induction h with
  | nil x => exact Path.nil x
  | cons hs _ ih => exact Path.cons ⟨_, hs, rfl⟩ ih

lemma path_to_walk {w : E → ℕ} {x y : V} {c : ℕ} (h : Path (gstep G w) x y c) : G.Walk w x y c := by
  induction h with
  | nil x => exact Multigraph.Walk.nil x
  | cons hs _ ih => obtain ⟨e, hs, rfl⟩ := hs; exact Multigraph.Walk.cons hs ih

lemma passageTime_eq (G : Multigraph V E) (w : E → ℕ) (S A : Set V) :
    passageTime G w S A = dist (gstep G w) S A := by
  unfold passageTime dist
  simp only [show ∀ x y c, G.Walk w x y c ↔ Path (gstep G w) x y c from
    fun _ _ _ => ⟨walk_to_path, path_to_walk⟩]

lemma conn_of_path {w : E → ℕ} {x y : V} {c : ℕ} (hx : x ∈ S) (hy : y ∈ A)
    (h : Path (gstep G w) x y c) : Conn G A S := by
  obtain ⟨c', hc', h'⟩ := h.sim (st2 := gstep G fun _ => 0) id
    fun _ _ _ ⟨e, hs, _⟩ => ⟨0, Nat.zero_le _, Path.single ⟨e, hs, rfl⟩⟩
  exact ⟨c', x, hx, y, hy, c', le_rfl, h'⟩

lemma dist_of_not_conn (h : ¬ Conn G A S) (w : E → ℕ) : dist (gstep G w) S A = 0 := by
  have : {c | ∃ x ∈ S, ∃ y ∈ A, Path (gstep G w) x y c} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, y, hy, hp⟩
    exact h (conn_of_path hx hy hp)
  rw [dist, this, Nat.sInf_empty]

lemma bound_aux (w : E → ℕ) : ∀ n (U : Finset E) (K : Set V) (m : ℕ),
    U.card = n → Conn G A K → live G K ⊆ U →
    (∀ v ∈ K, ∃ x ∈ S, ∃ c ≤ m, Path (gstep G w) x v c) →
    Within (gstep G w) S A (m + ∑ e ∈ U, w e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U K m hn hK hU hR
  by_cases hhit : hits A K
  · obtain ⟨y, hy, hA⟩ := hhit
    obtain ⟨x, hx, c, hc, hp⟩ := hR y hy
    exact ⟨x, hx, y, hA, c, by omega, hp⟩
  obtain ⟨e, v, hl⟩ := exists_leaves hK hhit
  have he := hU (leaves_live hl)
  obtain ⟨u, hu, hs, hv⟩ := hl
  have := ih _ (hn ▸ card_erase_lt_of_mem he) (U.erase e) (insert v K) (m + w e) rfl
    (hK.mono (Set.subset_insert _ _)) ?_ ?_
  · rwa [add_assoc, add_sum_erase _ _ he] at this
  · intro e' he'
    refine mem_erase.2 ⟨?_, hU (live_anti (Set.subset_insert _ _) he')⟩
    rintro rfl
    exact leaves_dead ⟨u, hu, hs, hv⟩ (Set.subset_insert _ _) (Set.mem_insert _ _) he'
  · rintro a (rfl | ha)
    · obtain ⟨x, hx, c, hc, hp⟩ := hR u hu
      exact ⟨x, hx, _, add_le_add hc le_rfl, hp.tail ⟨e, hs, rfl⟩⟩
    · obtain ⟨x, hx, c, hc, hp⟩ := hR a ha
      exact ⟨x, hx, c, by omega, hp⟩

lemma within_sum (h : Conn G A S) (w : E → ℕ) : Within (gstep G w) S A (∑ e, w e) := by
  simpa using bound_aux (S := S) w _ univ S 0 rfl h (subset_univ _)
    fun v hv => ⟨v, hv, 0, le_rfl, Path.nil v⟩

lemma dist_le_sum (w : E → ℕ) : dist (gstep G w) S A ≤ ∑ e, w e := by
  by_cases h : Conn G A S
  · exact (dist_le_iff ⟨_, within_sum h w⟩).2 (within_sum h w)
  · rw [dist_of_not_conn h]; exact Nat.zero_le _

lemma within_mono {w w' : E → ℕ} (hw : ∀ e, w e ≤ w' e) {k : ℕ}
    (h : Within (gstep G w') S A k) : Within (gstep G w) S A k := by
  obtain ⟨x, hx, y, hy, c, hc, hp⟩ := h
  obtain ⟨c', hc', h'⟩ := hp.sim (st2 := gstep G w) id
    fun _ _ _ ⟨e, hs, he⟩ => ⟨w e, he ▸ hw e, Path.single ⟨e, hs, rfl⟩⟩
  exact ⟨x, hx, y, hy, c', hc'.trans hc, h'⟩

lemma dist_mono {w w' : E → ℕ} (hw : ∀ e, w e ≤ w' e) :
    dist (gstep G w) S A ≤ dist (gstep G w') S A := by
  by_cases h : Conn G A S
  · exact (dist_le_iff ⟨_, within_sum h w⟩).2
      (within_mono hw ((dist_le_iff ⟨_, within_sum h w'⟩).1 le_rfl))
  · rw [dist_of_not_conn h]; exact Nat.zero_le _

/-- Thresholding weights. -/
def thr (w : E → ℕ) : E → Bool := fun e => decide (w e = 0)

lemma bw_thr_le (w : E → ℕ) (e : E) : bw (thr w) e ≤ w e := by
  unfold bw thr; by_cases h : w e = 0 <;> simp [h]; omega

lemma path_zero_of_thr {w : E → ℕ} {x y : V} {c : ℕ} (h : Path (gstep G (bw (thr w))) x y c)
    (hc : c = 0) : Path (gstep G w) x y 0 := by
  induction h with
  | nil x => exact Path.nil x
  | cons hs _ ih =>
    obtain ⟨e, hs, rfl⟩ := hs
    have : w e = 0 := by
      by_contra hne; simp [bw, thr, hne] at hc
    have := Path.cons (st := gstep G w) (w := w e) ⟨e, hs, rfl⟩ (ih (by omega))
    rwa [‹w e = 0›, zero_add] at this

lemma dist_zero_iff (w : E → ℕ) : dist (gstep G w) S A = 0 ↔ T G A (thr w) S = 0 := by
  by_cases h : Conn G A S
  · rw [← Nat.le_zero, T, ← Nat.le_zero, dist_le_iff ⟨_, within_sum h w⟩,
      dist_le_iff (within_bw h)]
    refine ⟨within_mono (bw_thr_le w), ?_⟩
    rintro ⟨x, hx, y, hy, c, hc, hp⟩
    exact ⟨x, hx, y, hy, 0, le_rfl, path_zero_of_thr hp (by omega)⟩
  · rw [T, dist_of_not_conn h, dist_of_not_conn h]

lemma edist_self {st : V → V → ℕ → Prop} {x : V} (hx : x ∈ S) : edist st S {x} = 0 :=
  le_antisymm (by simpa using edist_le (A := {x}) hx rfl (Path.nil x)) (zero_le)

lemma edist_step {st : V → V → ℕ → Prop} {x y : V} {w : ℕ} (hs : st x y w) :
    edist st S {y} ≤ edist st S {x} + w := by
  cases h : edist st S {x} with
  | top => simp
  | coe k =>
    obtain ⟨a, ha, b, hb, c, hc, hp⟩ := edist_le_iff.1 h.le
    rw [Set.mem_singleton_iff] at hb; subst hb
    rw [← Nat.cast_add]
    exact edist_le_iff.2 ⟨a, ha, y, rfl, c + w, by omega, hp.tail hs⟩

end Gen

/-! ### Subdivision -/

section Sub
variable {V E : Type*} [Fintype E] {N : ℕ}

/-- Vertex at position `j` on edge `e`. -/
def node (G : Multigraph V E) (N : ℕ) (e : E) (j : ℕ) : V ⊕ (E × ℕ) :=
  if j = 0 then Sum.inl (G.tail e) else if N ≤ j then Sum.inl (G.head e) else Sum.inr (e, j)

def subdiv (G : Multigraph V E) (N : ℕ) : Multigraph (V ⊕ (E × ℕ)) (E × Fin N) :=
  ⟨fun i => node G N i.1 i.2, fun i => node G N i.1 (i.2 + 1), G.directed⟩

/-- Weight of the pieces in `[i, j)`. -/
def seg (ω : E × Fin N → Bool) (e : E) (i j : ℕ) : ℕ :=
  ∑ l : Fin N, if i ≤ l.1 ∧ l.1 < j then bw ω (e, l) else 0

def cnt (ω : E × Fin N → Bool) (e : E) : ℕ := seg ω e 0 N

lemma seg_self (ω : E × Fin N → Bool) (e : E) (i : ℕ) : seg ω e i i = 0 :=
  sum_eq_zero fun l _ => ite_eq_right (by omega)

lemma seg_add (ω : E × Fin N → Bool) (e : E) {i j k : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) :
    seg ω e i k = seg ω e i j + seg ω e j k := by
  unfold seg; rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> omega

lemma seg_one (ω : E × Fin N → Bool) (e : E) (l : Fin N) : seg ω e l (l + 1) = bw ω (e, l) := by
  unfold seg
  rw [sum_eq_single l]
  · simp
  · intro m _ hm
    exact ite_eq_right fun h => hm (Fin.ext (by omega))
  · simp

variable {G : Multigraph V E} {ω : E × Fin N → Bool}

lemma fwd_step (e : E) {j : ℕ} (hj : j < N) :
    gstep (subdiv G N) (bw ω) (node G N e j) (node G N e (j + 1)) (seg ω e j (j + 1)) :=
  ⟨(e, ⟨j, hj⟩), Or.inl ⟨rfl, rfl⟩, (seg_one ω e ⟨j, hj⟩).symm⟩

lemma bwd_step (hd : G.directed = false) (e : E) {j : ℕ} (hj : j < N) :
    gstep (subdiv G N) (bw ω) (node G N e (j + 1)) (node G N e j) (seg ω e j (j + 1)) :=
  ⟨(e, ⟨j, hj⟩), Or.inr ⟨hd, rfl, rfl⟩, (seg_one ω e ⟨j, hj⟩).symm⟩

lemma fwd_path (e : E) {j : ℕ} (hj : j ≤ N) :
    Path (gstep (subdiv G N) (bw ω)) (node G N e 0) (node G N e j) (seg ω e 0 j) := by
  induction j with
  | zero => rw [seg_self]; exact Path.nil _
  | succ j ih => rw [seg_add ω e (Nat.zero_le j) (Nat.le_add_right j 1)]; exact (ih (by omega)).tail (fwd_step e hj)

lemma bwd_path (hd : G.directed = false) (e : E) {j : ℕ} (hj : j ≤ N) :
    Path (gstep (subdiv G N) (bw ω)) (node G N e j) (node G N e 0) (seg ω e 0 j) := by
  induction j with
  | zero => rw [seg_self]; exact Path.nil _
  | succ j ih =>
    have h2 : seg ω e 0 (j + 1) = seg ω e j (j + 1) + seg ω e 0 j := by
      rw [seg_add ω e (Nat.zero_le j) (Nat.le_add_right j 1)]; omega
    rw [h2]
    exact Path.cons (bwd_step hd e hj) (ih (by omega))

lemma node_zero (e : E) : node G N e 0 = Sum.inl (G.tail e) := by simp [node]
lemma node_last (hN : 0 < N) (e : E) : node G N e N = Sum.inl (G.head e) := by
  simp [node, hN.ne']

lemma sub_upper (hN : 0 < N) {S A : Set V} {k : ℕ} (h : Within (gstep G (cnt ω)) S A k) :
    Within (gstep (subdiv G N) (bw ω)) (Sum.inl '' S) (Sum.inl '' A) k := by
  obtain ⟨x, hx, y, hy, c, hc, hp⟩ := h
  obtain ⟨c', hc', h'⟩ := hp.sim (st2 := gstep (subdiv G N) (bw ω)) Sum.inl (by
    rintro _ _ _ ⟨e, hs, rfl⟩
    refine ⟨_, le_rfl, ?_⟩
    rcases hs with ⟨rfl, rfl⟩ | ⟨hd, rfl, rfl⟩
    · have := fwd_path (G := G) (ω := ω) e le_rfl
      rwa [node_zero, node_last hN] at this
    · have := bwd_path (ω := ω) hd e le_rfl
      rwa [node_zero, node_last hN] at this)
  exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, c', hc'.trans hc, h'⟩

/-- Forward distance from `S`. -/
def D0 (G : Multigraph V E) (S : Set V) (ω : E × Fin N → Bool) (x : V) : ℕ∞ :=
  edist (gstep G (cnt ω)) S {x}

/-- Backward contribution along a chain. -/
def Bk (G : Multigraph V E) (S : Set V) (ω : E × Fin N → Bool) (e : E) (j : ℕ) : ℕ∞ :=
  D0 G S ω (G.head e) + (if G.directed = true ∧ j < N then (⊤ : ℕ∞) else (seg ω e j N : ℕ∞))

def Mc (G : Multigraph V E) (S : Set V) (ω : E × Fin N → Bool) (e : E) (j : ℕ) : ℕ∞ :=
  min (D0 G S ω (G.tail e) + seg ω e 0 j) (Bk G S ω e j)

def D1 (G : Multigraph V E) (S : Set V) (ω : E × Fin N → Bool) : V ⊕ (E × ℕ) → ℕ∞
  | Sum.inl x => D0 G S ω x
  | Sum.inr (e, j) => Mc G S ω e j

variable {S : Set V}

lemma D0_fwd (e : E) : D0 G S ω (G.head e) ≤ D0 G S ω (G.tail e) + seg ω e 0 N :=
  edist_step ⟨e, Or.inl ⟨rfl, rfl⟩, rfl⟩

lemma D0_bwd (hd : G.directed = false) (e : E) :
    D0 G S ω (G.tail e) ≤ D0 G S ω (G.head e) + seg ω e 0 N :=
  edist_step ⟨e, Or.inr ⟨hd, rfl, rfl⟩, rfl⟩

lemma min_add_le (a b c : ℕ∞) : min a b + c = min (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (by gcongr)]
  · rw [min_eq_right h, min_eq_right (by gcongr)]

lemma Bk_last (e : E) : Bk G S ω e N = D0 G S ω (G.head e) := by simp [Bk, seg_self]

lemma D1_node (hN : 0 < N) (e : E) {j : ℕ} (hj : j ≤ N) :
    D1 G S ω (node G N e j) = Mc G S ω e j := by
  rcases hj.eq_or_lt with h | hlt
  · subst h
    rw [Mc, Bk_last, min_eq_right (D0_fwd e), node_last hN]; rfl
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [node_zero, Mc, seg_self, Nat.cast_zero, add_zero, min_eq_left]
      · rfl
      · unfold Bk
        cases hd : G.directed
        · simpa using D0_bwd hd e
        · simp [hlt]
    · simp [node, h0.ne', not_le.2 hlt, D1]

lemma D1_fwd (e : E) {j : ℕ} (hj : j < N) :
    D1 G S ω (node G N e (j + 1)) ≤ D1 G S ω (node G N e j) + seg ω e j (j + 1) := by
  have hN : 0 < N := by omega
  rw [D1_node hN e hj, D1_node hN e hj.le, Mc, Mc, min_add_le]
  refine min_le_min ?_ ?_
  · rw [seg_add ω e (Nat.zero_le j) (Nat.le_add_right j 1), Nat.cast_add, add_assoc]
  · unfold Bk
    by_cases hd : G.directed = true
    · simp [hd, hj]
    · simp only [hd, false_and, ite_false]
      rw [seg_add ω e (Nat.le_add_right j 1) hj, Nat.cast_add]
      calc _ ≤ D0 G S ω (G.head e) + (seg ω e j (j + 1) + seg ω e (j + 1) N) := by
            gcongr; exact le_add_self
        _ ≤ _ := le_self_add

lemma D1_bwd (hd : G.directed = false) (e : E) {j : ℕ} (hj : j < N) :
    D1 G S ω (node G N e j) ≤ D1 G S ω (node G N e (j + 1)) + seg ω e j (j + 1) := by
  have hN : 0 < N := by omega
  rw [D1_node hN e hj, D1_node hN e hj.le, Mc, Mc, min_add_le]
  refine min_le_min ?_ ?_
  · rw [seg_add ω e (Nat.zero_le j) (Nat.le_add_right j 1), Nat.cast_add]
    calc _ ≤ D0 G S ω (G.tail e) + (seg ω e 0 j + seg ω e j (j + 1)) := by
          gcongr; exact le_self_add
      _ ≤ _ := le_self_add
  · simp only [Bk, hd, Bool.false_eq_true, false_and, ite_false]
    rw [seg_add ω e (Nat.le_add_right j 1) hj, Nat.cast_add, add_assoc, add_comm (seg ω e (j + 1) N : ℕ∞)]

lemma sub_lower {A : Set V} {k : ℕ}
    (h : Within (gstep (subdiv G N) (bw ω)) (Sum.inl '' S) (Sum.inl '' A) k) :
    Within (gstep G (cnt ω)) S A k := by
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, c, hc, hp⟩ := h
  have := hp.dual (D1 G S ω) (by
    rintro _ _ _ ⟨⟨e, l⟩, hs, rfl⟩
    rw [← seg_one ω e l]
    rcases hs with ⟨rfl, rfl⟩ | ⟨hd, rfl, rfl⟩
    · exact D1_fwd (G := G) (S := S) (ω := ω) e l.2
    · exact D1_bwd (G := G) (S := S) (ω := ω) hd e l.2)
  simp only [D1, D0, edist_self hx, zero_add] at this
  obtain ⟨a, ha, b, hb, c', hc', hp'⟩ := edist_le_iff.1 this
  rw [Set.mem_singleton_iff] at hb; subst hb
  exact ⟨a, ha, b, hy, c', hc'.trans hc, hp'⟩

lemma T_sub (hN : 0 < N) (A : Set V) :
    T (subdiv G N) (Sum.inl '' A) ω (Sum.inl '' S) = dist (gstep G (cnt ω)) S A :=
  dist_eq_of_iff fun _ => ⟨sub_lower, sub_upper hN⟩

lemma conn_sub (hN : 0 < N) {A : Set V} (h : Conn G A S) :
    Conn (subdiv G N) (Sum.inl '' A) (Sum.inl '' S) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, c, _, hp⟩ :=
    sub_upper (ω := fun _ : E × Fin N => true) hN (within_sum h _)
  exact conn_of_path ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hp

end Sub
end
end CriticalFPP.Proof

