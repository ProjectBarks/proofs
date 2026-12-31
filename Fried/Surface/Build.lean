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

public import Fried.Surface.Pair
public import Fried.Surface.Tiling

/-! Every connected simple bipartite graph is the intersection graph of a filling pair. -/

@[expose] public section

namespace Fried.Surface

open Equiv Function

lemma reflTransGen_of_sameCycle {Q : Type} [Finite Q] {f : Perm Q} {R : Q → Q → Prop}
    (hR : ∀ a, R a (f a)) {q r : Q} (h : f.SameCycle q r) : Relation.ReflTransGen R q r := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow]
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (ih ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩).tail (hR _)

/-- Forward reachability in a connected gluing. -/
lemma Gluing.reach {Q : Type} [Finite Q] {G : Gluing Q} (h : G.Connected) (q r : Q) :
    Relation.ReflTransGen (fun x y => G.right x = y ∨ G.up x = y) q r := by
  let R : Q → Q → Prop := fun x y => G.right x = y ∨ G.up x = y
  suffices Relation.ReflTransGen R q r ∧ Relation.ReflTransGen R r q from this.1
  induction h.2 q r with
  | rel x y hxy =>
    refine ⟨.single hxy, ?_⟩
    rcases hxy with rfl | rfl
    · exact reflTransGen_of_sameCycle (f := G.right) (fun a => Or.inl rfl) ⟨-1, by simp⟩
    · exact reflTransGen_of_sameCycle (f := G.up) (fun a => Or.inr rfl) ⟨-1, by simp⟩
  | refl => exact ⟨.refl, .refl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

/-- The shared gluing of a connected tiling. -/
def Tiling.glue {Q A B : Type} [Finite Q] (T : Tiling Q A B) (hr : Surjective T.row)
    (hc : Surjective T.col) (h : T.Connected) : Fried.Gluing A B Q :=
  ⟨inferInstance, T.row, T.col, T.right, T.up, T.row_iff, T.col_iff, hr, hc, h.1, Gluing.reach h⟩

open Classical in
lemma card_edge {A B : Type} (E : A → B → Prop) (a : A) (b : B) :
    Nat.card {q : Edge E // q.1.1 = a ∧ q.1.2 = b} = if E a b then 1 else 0 := by
  split_ifs with h
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun q q' => ?_⟩, ⟨⟨⟨(a, b), h⟩, rfl, rfl⟩⟩⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (q.2.1.trans q'.2.1.symm) (q.2.2.trans q'.2.2.symm)))
  · have : IsEmpty {q : Edge E // q.1.1 = a ∧ q.1.2 = b} :=
      ⟨fun ⟨⟨⟨a', b'⟩, h'⟩, e1, e2⟩ => by simp only at e1 e2; subst e1 e2; exact h h'⟩
    exact Nat.card_of_isEmpty

/-- Every vertex of a connected bipartite graph has an edge. -/
lemma exists_edge_of_connected {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {Ω : Matrix A B ℕ} (hk : GraphConnected Ω) {u v : A ⊕ B} (huv : u ≠ v) :
    ∃ w, 0 < bipartiteAdj Ω u w := by
  obtain ⟨k, hk⟩ := hk
  by_contra hn
  push Not at hn
  have : ∀ (n : ℕ) w, 0 < ((1 + bipartiteAdj Ω) ^ n) u w → w = u := by
    intro n
    induction n with
    | zero =>
      intro w hw
      by_contra e
      simp [Matrix.one_apply_ne (Ne.symm e)] at hw
    | succ n ih =>
      intro w hw
      rw [pow_succ, Matrix.mul_apply] at hw
      obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw.ne'
      obtain rfl := ih t (Nat.pos_of_ne_zero (left_ne_zero_of_mul ht))
      by_contra e
      have := hn w
      rw [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm e), Nat.le_zero.1 this] at ht
      simp at ht
  exact huv (this k v (hk u v)).symm

/-- Every connected finite simple bipartite graph is realized by a filling pair. -/
theorem buildSurface : Fried.Contract.BuildSurface := by
  classical
  intro a b Ω ha hb hΩ hk
  let E : Fin a → Fin b → Prop := fun i j => 0 < Ω i j
  have hr : ∀ i, ∃ j, E i j := fun i => by
    obtain ⟨j | j, h⟩ := exists_edge_of_connected hk (u := .inl i) (v := .inr ⟨0, hb⟩) (by simp)
    · simp [bipartiteAdj] at h
    · exact ⟨j, h⟩
  have hc : ∀ j, ∃ i, E i j := fun j => by
    obtain ⟨i | i, h⟩ := exists_edge_of_connected hk (u := .inr j) (v := .inl ⟨0, ha⟩) (by simp)
    · exact ⟨i, h⟩
    · simp [bipartiteAdj] at h
  have : Nonempty (Edge E) := let ⟨j, h⟩ := hr ⟨0, ha⟩; ⟨⟨(_, j), h⟩⟩
  let G := (Tiling.ofGraph E).glue (fun i => let ⟨j, h⟩ := hr i; ⟨⟨(i, j), h⟩, rfl⟩)
    (fun j => let ⟨i, h⟩ := hc j; ⟨⟨(i, j), h⟩, rfl⟩)
    (Tiling.connected_of_matrix Ω _ (fun i j h => ⟨⟨(i, j), h⟩, rfl, rfl⟩) hk)
  have hG : G.inter = Ω := by
    ext i j
    refine (card_edge E i j).trans ?_
    have := hΩ i j
    simp only [E]; split_ifs <;> omega
  exact ⟨_, G, surface G, realization G, pair G, hG, pair_inter.trans hG, carries⟩

end Fried.Surface
