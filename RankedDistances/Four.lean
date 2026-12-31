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

public import RankedDistances.Basic

/-!
# The base case of size four

Every `4 × 4` order is good (`good_four`). The order is reduced to a small integer matrix, and the
finite checks on these matrices are evaluated by the kernel.
-/

@[expose] public section

namespace RankedDistances.Proof

open Finset

namespace Four

/-- Oriented area of the triangle `i j k` of the points `(x, y)`. -/
def ar {R : Type*} [CommRing R] (x y : Fin 4 → R) (i j k : Fin 4) : R :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

/-- Two of the four signed minors are positive and two are negative. -/
def TwoTwo {R : Type*} [CommRing R] [LT R] (x y : Fin 4 → R) : Prop :=
  (0 < ar x y 1 2 3 ∧ 0 < -ar x y 0 2 3 ∧ ar x y 0 1 3 < 0 ∧ -ar x y 0 1 2 < 0) ∨
  (0 < ar x y 1 2 3 ∧ -ar x y 0 2 3 < 0 ∧ 0 < ar x y 0 1 3 ∧ -ar x y 0 1 2 < 0) ∨
  (0 < ar x y 1 2 3 ∧ -ar x y 0 2 3 < 0 ∧ ar x y 0 1 3 < 0 ∧ 0 < -ar x y 0 1 2) ∨
  (ar x y 1 2 3 < 0 ∧ 0 < -ar x y 0 2 3 ∧ 0 < ar x y 0 1 3 ∧ -ar x y 0 1 2 < 0) ∨
  (ar x y 1 2 3 < 0 ∧ 0 < -ar x y 0 2 3 ∧ ar x y 0 1 3 < 0 ∧ 0 < -ar x y 0 1 2) ∨
  (ar x y 1 2 3 < 0 ∧ -ar x y 0 2 3 < 0 ∧ 0 < ar x y 0 1 3 ∧ 0 < -ar x y 0 1 2)

instance (x y : Fin 4 → ℤ) : Decidable (TwoTwo x y) := by unfold TwoTwo; infer_instance

/-- Column pairs: `(a, b), (c, d)` disjoint, or `(a, b), (c, b)` inside a triple. -/
def Pairs (a b c d : Fin 4) : Prop :=
  (∀ j, j = a ∨ j = b ∨ j = c ∨ j = d) ∧ (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b) ∨
  (d = b ∧ ∃ e, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ ∀ j, j = a ∨ j = b ∨ j = c ∨ j = e)

instance (a b c d : Fin 4) : Decidable (Pairs a b c d) := by unfold Pairs; infer_instance

lemma exists_weight {x y : Fin 4 → ℝ} (h : TwoTwo x y) : ∃ l : Fin 4 → ℝ,
    l = ![ar x y 1 2 3, -ar x y 0 2 3, ar x y 0 1 3, -ar x y 0 1 2] ∧ (∀ i, l i ≠ 0) ∧
    (∃ i i', i ≠ i' ∧ 0 < l i ∧ 0 < l i') ∧ (∃ i i', i ≠ i' ∧ l i < 0 ∧ l i' < 0) := by
  refine ⟨_, rfl, ?_⟩
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne', h1.ne', h2.ne, h3.ne],
      ⟨0, 1, by decide, h0, h1⟩, ⟨2, 3, by decide, h2, h3⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne', h1.ne, h2.ne', h3.ne],
      ⟨0, 2, by decide, h0, h2⟩, ⟨1, 3, by decide, h1, h3⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne', h1.ne, h2.ne, h3.ne'],
      ⟨0, 3, by decide, h0, h3⟩, ⟨1, 2, by decide, h1, h2⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne, h1.ne', h2.ne', h3.ne],
      ⟨1, 2, by decide, h1, h2⟩, ⟨0, 3, by decide, h0, h3⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne, h1.ne', h2.ne, h3.ne'],
      ⟨1, 3, by decide, h1, h3⟩, ⟨0, 2, by decide, h0, h2⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne, h1.ne, h2.ne', h3.ne'],
      ⟨2, 3, by decide, h2, h3⟩, ⟨0, 1, by decide, h0, h1⟩⟩

/-- A matrix whose minors have two signs of each kind satisfies `G2`. -/
theorem g2_of_twoTwo {N : Fin 4 → Fin 4 → ℝ} {a b c d : Fin 4} (hp : Pairs a b c d)
    (h : TwoTwo (fun i => N i a - N i b) (fun i => N i c - N i d)) : G2 N := by
  obtain ⟨l, hl, h0, hpos, hneg⟩ := exists_weight h
  have hs : ∑ i, l i = 0 := by subst hl; simp [Fin.sum_univ_four, ar]; ring
  have hab : ∑ i, l i * N i a = ∑ i, l i * N i b := by
    subst hl; simp [Fin.sum_univ_four, ar]; ring
  have hcd : ∑ i, l i * N i c = ∑ i, l i * N i d := by
    subst hl; simp [Fin.sum_univ_four, ar]; ring
  clear hl h
  rcases hp with ⟨hj, hca, hcb, hda, hdb⟩ | ⟨rfl, e, hea, heb, hec, hj⟩
  · refine ⟨l, fun j => decide (j = a ∨ j = b),
      fun t => if t then ∑ i, l i * N i a else ∑ i, l i * N i c, hs, h0, hpos, hneg, fun j => ?_⟩
    rcases hj j with rfl | rfl | rfl | rfl
    · simp
    · simp [hab]
    · simp [hca, hcb]
    · simp [hda, hdb, hcd]
  · refine ⟨l, fun j => decide (j ≠ e),
      fun t => if t then ∑ i, l i * N i d else ∑ i, l i * N i e, hs, h0, hpos, hneg, fun j => ?_⟩
    rcases hj j with rfl | rfl | rfl | rfl
    · simp [hea.symm, hab]
    · simp [heb.symm]
    · simp [hec.symm, hcd]
    · simp

open Filter Topology

lemma eventually_twoTwo {x y : ℝ → Fin 4 → ℝ} (hx : ∀ i, Continuous fun e => x e i)
    (hy : ∀ i, Continuous fun e => y e i) (h : TwoTwo (x 0) (y 0)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), TwoTwo (x e) (y e) := by
  have hc : ∀ i j k, Continuous fun e => ar (x e) (y e) i j k := fun i j k => by
    unfold ar; exact (((hx j).sub (hx i)).mul ((hy k).sub (hy i))).sub
      (((hy j).sub (hy i)).mul ((hx k).sub (hx i)))
  have hp : ∀ {f : ℝ → ℝ}, Continuous f → 0 < f 0 → ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < f e :=
    fun hf h => nhdsWithin_le_nhds (hf.continuousAt.eventually (lt_mem_nhds h))
  have hn : ∀ {f : ℝ → ℝ}, Continuous f → f 0 < 0 → ∀ᶠ e in 𝓝[>] (0 : ℝ), f e < 0 :=
    fun hf h => nhdsWithin_le_nhds (hf.continuousAt.eventually (gt_mem_nhds h))
  have c0 := hc 1 2 3
  have c1 := (hc 0 2 3).neg
  have c2 := hc 0 1 3
  have c3 := (hc 0 1 2).neg
  unfold TwoTwo at h ⊢
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · filter_upwards [hp c0 h0, hp c1 h1, hn c2 h2, hn c3 h3] with e a b c d
    exact .inl ⟨a, b, c, d⟩
  · filter_upwards [hp c0 h0, hn c1 h1, hp c2 h2, hn c3 h3] with e a b c d
    exact .inr (.inl ⟨a, b, c, d⟩)
  · filter_upwards [hp c0 h0, hn c1 h1, hn c2 h2, hp c3 h3] with e a b c d
    exact .inr (.inr (.inl ⟨a, b, c, d⟩))
  · filter_upwards [hn c0 h0, hp c1 h1, hp c2 h2, hn c3 h3] with e a b c d
    exact .inr (.inr (.inr (.inl ⟨a, b, c, d⟩)))
  · filter_upwards [hn c0 h0, hp c1 h1, hn c2 h2, hp c3 h3] with e a b c d
    exact .inr (.inr (.inr (.inr (.inl ⟨a, b, c, d⟩))))
  · filter_upwards [hn c0 h0, hn c1 h1, hp c2 h2, hp c3 h3] with e a b c d
    exact .inr (.inr (.inr (.inr (.inr ⟨a, b, c, d⟩))))

/-- Scaling `y` by a positive number keeps the signs. -/
lemma twoTwo_smul {x y : Fin 4 → ℝ} {e : ℝ} (he : 0 < e) (h : TwoTwo x y) : TwoTwo x (fun i => e * y i) := by
  have hs : ∀ i j k, ar x (fun i => e * y i) i j k = e * ar x y i j k := fun i j k => by unfold ar; ring
  have hn : ∀ t, e * t < 0 ↔ t < 0 := fun t => by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left he, neg_pos]
  unfold TwoTwo at h ⊢
  simp only [hs, ← mul_neg, mul_pos_iff_of_pos_left he, hn]
  exact h

/-- Type II of `good_of_ok`. -/
theorem typeII {W N : Fin 4 → Fin 4 → ℝ} {a b c d : Fin 4} (hp : Pairs a b c d)
    (h : TwoTwo (fun i => W i a - W i b) (fun i => W i c - W i d)) :
    ∃ e : ℝ, 0 < e ∧ G2 fun i j => W i j + e * N i j := by
  have h1 := eventually_twoTwo (x := fun e i => (W i a + e * N i a) - (W i b + e * N i b))
    (y := fun e i => (W i c + e * N i c) - (W i d + e * N i d)) (fun i => by fun_prop) (fun i => by fun_prop)
    (by simpa using h)
  obtain ⟨e, he, h0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, h0, g2_of_twoTwo hp he⟩

/-- Two equal pairs of values. -/
def Split {R : Type*} (x : Fin 4 → R) : Prop :=
  (x 0 = x 1 ∧ x 2 = x 3 ∧ x 0 ≠ x 2) ∨ (x 0 = x 2 ∧ x 1 = x 3 ∧ x 0 ≠ x 1) ∨ (x 0 = x 3 ∧ x 1 = x 2 ∧ x 0 ≠ x 1)

instance (x : Fin 4 → ℤ) : Decidable (Split x) := by unfold Split; infer_instance

lemma twoTwo_of_split {x y : Fin 4 → ℝ} (hx : Split x) (hy : Function.Injective y) : TwoTwo x y := by
  have hne : ∀ i j, i ≠ j → y j - y i ≠ 0 := fun i j h => sub_ne_zero.2 fun h' => h (hy h').symm
  unfold TwoTwo
  rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have e0 : ar x y 1 2 3 = (x 2 - x 0) * (y 3 - y 2) := by unfold ar; rw [← h1, ← h2]; ring
    have e1 : ar x y 0 2 3 = (x 2 - x 0) * (y 3 - y 2) := by unfold ar; rw [← h2]; ring
    have e2 : ar x y 0 1 3 = (x 2 - x 0) * (y 0 - y 1) := by unfold ar; rw [← h1, ← h2]; ring
    have e3 : ar x y 0 1 2 = (x 2 - x 0) * (y 0 - y 1) := by unfold ar; rw [← h1]; ring
    rw [e0, e1, e2, e3]
    have A := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 2 3 (by decide))
    have B := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 1 0 (by decide))
    simp only [neg_pos, neg_lt_zero]
    rcases A.lt_or_gt with A | A <;> rcases B.lt_or_gt with B | B <;> simp [A, B, A.not_gt, B.not_gt]
  · have e0 : ar x y 1 2 3 = (x 1 - x 0) * (y 1 - y 3) := by unfold ar; rw [← h1, ← h2]; ring
    have e1 : ar x y 0 2 3 = (x 1 - x 0) * (y 0 - y 2) := by unfold ar; rw [← h1, ← h2]; ring
    have e2 : ar x y 0 1 3 = (x 1 - x 0) * (y 3 - y 1) := by unfold ar; rw [← h2]; ring
    have e3 : ar x y 0 1 2 = (x 1 - x 0) * (y 2 - y 0) := by unfold ar; rw [← h1]; ring
    have A := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 3 1 (by decide))
    have B := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 2 0 (by decide))
    have e2' : ar x y 0 1 3 = -((x 1 - x 0) * (y 1 - y 3)) := by rw [e2]; ring
    have e3' : ar x y 0 1 2 = -((x 1 - x 0) * (y 0 - y 2)) := by rw [e3]; ring
    rw [e0, e1, e2', e3']
    simp only [neg_pos, neg_lt_zero, neg_neg]
    rcases A.lt_or_gt with A | A <;> rcases B.lt_or_gt with B | B <;> simp [A, B, A.not_gt, B.not_gt]
  · have e0 : ar x y 1 2 3 = (x 1 - x 0) * (y 2 - y 1) := by unfold ar; rw [← h1, ← h2]; ring
    have e1 : ar x y 0 2 3 = (x 1 - x 0) * (y 3 - y 0) := by unfold ar; rw [← h1, ← h2]; ring
    have e2 : ar x y 0 1 3 = (x 1 - x 0) * (y 3 - y 0) := by unfold ar; rw [← h1]; ring
    have e3 : ar x y 0 1 2 = (x 1 - x 0) * (y 2 - y 1) := by unfold ar; rw [← h2]; ring
    have A := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 1 2 (by decide))
    have B := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 0 3 (by decide))
    rw [e0, e1, e2, e3]
    simp only [neg_pos, neg_lt_zero]
    rcases A.lt_or_gt with A | A <;> rcases B.lt_or_gt with B | B <;> simp [A, B, A.not_gt, B.not_gt]

/-- Type I of `good_of_ok`, for a pair of columns `c, d` on which `W` agrees. -/
theorem typeI {W N : Fin 4 → Fin 4 → ℝ} {a b c d : Fin 4} (hp : Pairs a b c d)
    (h : Split fun i => W i a - W i b) (hW : ∀ i, W i c = W i d) (hN : Function.Injective fun i => N i c - N i d) :
    ∃ e : ℝ, 0 < e ∧ G2 fun i j => W i j + e * N i j := by
  have h1 := eventually_twoTwo (x := fun e i => (W i a + e * N i a) - (W i b + e * N i b))
    (y := fun _ i => N i c - N i d) (fun i => by fun_prop) (fun i => by fun_prop)
    (by simpa using twoTwo_of_split h hN)
  obtain ⟨e, he, h0⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨e, h0, g2_of_twoTwo hp ?_⟩
  convert twoTwo_smul h0 he using 2 with i
  rw [hW i]; ring

/-! ### Reduction of an order to finitely many integer matrices -/

def optII : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 0, 2, 0), (1, 0, 3, 0), (2, 0, 3, 0), (2, 1, 3, 1)]

def optI : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (2, 3, 0, 1), (0, 2, 1, 3), (1, 3, 0, 2), (0, 3, 1, 2), (1, 2, 0, 3)] ++
  [(1, 0, 2, 0), (2, 0, 1, 0), (1, 0, 3, 0), (3, 0, 1, 0), (2, 0, 3, 0), (3, 0, 2, 0),
   (0, 1, 2, 1), (2, 1, 0, 1), (0, 1, 3, 1), (3, 1, 0, 1), (2, 1, 3, 1), (3, 1, 2, 1),
   (0, 2, 1, 2), (1, 2, 0, 2), (0, 2, 3, 2), (3, 2, 0, 2), (1, 2, 3, 2), (3, 2, 1, 2),
   (0, 3, 1, 3), (1, 3, 0, 3), (0, 3, 2, 3), (2, 3, 0, 3), (1, 3, 2, 3), (2, 3, 1, 3)]

def okII (W : Fin 4 → Fin 4 → ℤ) : Prop :=
  ∃ p ∈ optII, TwoTwo (fun i => W i p.1 - W i p.2.1) (fun i => W i p.2.2.1 - W i p.2.2.2)

def okI (W : Fin 4 → Fin 4 → ℤ) : Prop :=
  ∃ p ∈ optI, (∀ i, W i p.2.2.1 = W i p.2.2.2) ∧ Split fun i => W i p.1 - W i p.2.1

instance (W : Fin 4 → Fin 4 → ℤ) : Decidable (okI W) := by unfold okI; infer_instance
instance (W : Fin 4 → Fin 4 → ℤ) : Decidable (okII W) := by unfold okII; infer_instance

/-- `W` or its transpose is of type I or type II. -/
def Ok (W : Fin 4 → Fin 4 → ℤ) : Prop :=
  okI W ∨ okI (fun i j => W j i) ∨ okII W ∨ okII (fun i j => W j i)

instance (W : Fin 4 → Fin 4 → ℤ) : Decidable (Ok W) := by unfold Ok; infer_instance

lemma pairsII : ∀ p ∈ optII, Pairs p.1 p.2.1 p.2.2.1 p.2.2.2 := by decide +kernel
lemma pairsI : ∀ p ∈ optI, Pairs p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 := by decide +kernel

lemma twoTwo_cast {x y : Fin 4 → ℤ} (h : TwoTwo x y) : TwoTwo (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := by
  have e : ∀ i j k, ar (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) i j k = ((ar x y i j k : ℤ) : ℝ) :=
    fun i j k => by unfold ar; push_cast; ring
  unfold TwoTwo at h ⊢
  simp only [e]
  exact_mod_cast h

lemma split_cast {x : Fin 4 → ℤ} (h : Split x) : Split fun i => (x i : ℝ) := by
  unfold Split at h ⊢; beta_reduce; exact_mod_cast h

/-- The sums of two different pairs of four different powers of two are different. -/
lemma pow_pairs {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : (2 : ℝ) ^ a + 2 ^ b ≠ 2 ^ c + 2 ^ d := by
  have key : ∀ {p q r s : ℕ}, p ≠ q → p < s → q < s → 2 ^ p + 2 ^ q < 2 ^ r + 2 ^ s := by
    intro p q r s hpq hp hq
    have h0 : 0 < 2 ^ r := by positivity
    have hs : 2 ^ (s - 1) * 2 = 2 ^ s := by rw [← pow_succ]; congr 1; omega
    have h1 : 2 ^ p ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ q ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : 2 ^ a + 2 ^ b ≠ 2 ^ c + 2 ^ d := by
    intro h
    by_cases h1 : a < d ∧ b < d
    · have := key (r := c) hab h1.1 h1.2; omega
    by_cases h2 : a < c ∧ b < c
    · have := key (r := d) hab h2.1 h2.2; omega
    by_cases h3 : c < a ∧ d < a
    · have := key (r := b) hcd h3.1 h3.2; omega
    · have := key (r := a) (s := b) hcd (by omega) (by omega); omega
  exact_mod_cast hN

/-- The rank of the cells of a `4 × 4` matrix with different entries. -/
lemma exists_rank {M : Fin 4 → Fin 4 → ℝ} (hM : Inj M) :
    ∃ r : Fin 4 × Fin 4 ≃ Fin 16, ∀ i j k l, M i j < M k l ↔ r (i, j) < r (k, l) := by
  have hc : Fintype.card (Set.range fun x : Fin 4 × Fin 4 => M x.1 x.2) = 16 := by
    rw [Set.card_range_of_injective hM]; rfl
  let o := Fintype.orderIsoFinOfCardEq _ hc
  refine ⟨(Equiv.ofInjective _ hM).trans o.symm.toEquiv, fun i j k l => ?_⟩
  change _ ↔ o.symm _ < o.symm _
  rw [o.symm.lt_iff_lt]
  rfl

/-- A weakly monotone integer matrix of type I or II makes the order good. -/
theorem good_of_ok {M : Fin 4 → Fin 4 → ℝ} {r : Fin 4 × Fin 4 ≃ Fin 16}
    (hr : ∀ i j k l, M i j < M k l ↔ r (i, j) < r (k, l)) {f : Fin 16 → ℤ} (hf : Monotone f)
    (h : Ok fun i j => f (r (i, j))) : Good M := by
  set N : Fin 4 → Fin 4 → ℝ := fun i j => 2 ^ (r (i, j) : ℕ) with hN
  set W : Fin 4 → Fin 4 → ℝ := fun i j => (f (r (i, j)) : ℝ) with hW
  have hord : ∀ e : ℝ, 0 < e → SameOrd M fun i j => W i j + e * N i j := by
    intro e he i j k l
    have hs : StrictMono fun v : Fin 16 => (f v : ℝ) + e * 2 ^ (v : ℕ) := by
      intro u v huv
      have h1 : (f u : ℝ) ≤ f v := by exact_mod_cast hf huv.le
      have h2 : (2 : ℝ) ^ (u : ℕ) < 2 ^ (v : ℕ) := pow_lt_pow_right₀ (by norm_num) huv
      have h3 := mul_lt_mul_of_pos_left h2 he
      simp only; linarith
    rw [hr]; exact (hs.lt_iff_lt).symm
  have hne : ∀ i j k l, (i, j) ≠ (k, l) → ((r (i, j) : Fin 16) : ℕ) ≠ r (k, l) := fun i j k l h h' =>
    h (r.injective (Fin.ext h'))
  have hinj : ∀ c d, c ≠ d → Function.Injective fun i => N i c - N i d := by
    intro c d hcd i k hik
    by_contra hik'
    refine pow_pairs (hne i c k d ?_) (hne i c i d ?_) (hne i c k c ?_) (hne k d i d ?_) (hne k d k c ?_)
      (hne i d k c ?_) (by simp only [hN] at hik; linarith) <;> simp [hcd, hik', Ne.symm hcd, Ne.symm hik']
  have hinj' : ∀ c d, c ≠ d → Function.Injective fun i => N c i - N d i := by
    intro c d hcd i k hik
    by_contra hik'
    refine pow_pairs (hne c i d k ?_) (hne c i d i ?_) (hne c i c k ?_) (hne d k d i ?_) (hne d k c k ?_)
      (hne d i c k ?_) (by simp only [hN] at hik; linarith) <;> simp [hcd, hik', Ne.symm hcd, Ne.symm hik']
  rcases h with ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1⟩ | ⟨p, hp, h1⟩
  · obtain ⟨e, he, hg⟩ := typeI (W := W) (N := N) (pairsI p hp).1 (by simpa [hW] using split_cast h2)
      (fun i => by simp only [hW]; exact_mod_cast h1 i) (hinj _ _ (pairsI p hp).2)
    exact ⟨_, hord e he, .inl hg⟩
  · obtain ⟨e, he, hg⟩ := typeI (W := tr W) (N := tr N) (pairsI p hp).1
      (by simpa [hW, tr] using split_cast h2)
      (fun i => by simp only [hW, tr]; exact_mod_cast h1 i) (hinj' _ _ (pairsI p hp).2)
    exact ⟨_, hord e he, .inr hg⟩
  · obtain ⟨e, he, hg⟩ := typeII (W := W) (N := N) (pairsII p hp) (by simpa [hW] using twoTwo_cast h1)
    exact ⟨_, hord e he, .inl hg⟩
  · obtain ⟨e, he, hg⟩ := typeII (W := tr W) (N := tr N) (pairsII p hp)
      (by simpa [hW, tr] using twoTwo_cast h1)
    exact ⟨_, hord e he, .inr hg⟩

/-! ### The finite check -/

/-- Two cells in one row or one column. -/
def Line (s t : Fin 4 × Fin 4) : Prop := s.1 = t.1 ∨ s.2 = t.2

instance (s t : Fin 4 × Fin 4) : Decidable (Line s t) := by unfold Line; infer_instance

def w2 (a : ℤ) (s t : Fin 4 × Fin 4) (i j : Fin 4) : ℤ := if (i, j) = s ∨ (i, j) = t then a else 0

def w3 (a : ℤ) (s t u : Fin 4 × Fin 4) (i j : Fin 4) : ℤ := if (i, j) = s ∨ (i, j) = t ∨ (i, j) = u then a else 0

/-- `a` on the first three diagonal cells, `-1` on `s, t, u`, zero elsewhere. -/
def w6 (s t u : Fin 4 × Fin 4) (i j : Fin 4) : ℤ :=
  if i = j ∧ i ≠ 3 then 1 else if (i, j) = s ∨ (i, j) = t ∨ (i, j) = u then -1 else 0

def w7 (a : ℤ) (s t u v : Fin 4 × Fin 4) (i j : Fin 4) : ℤ :=
  if i = j ∧ i ≠ 3 then a else if (i, j) = s ∨ (i, j) = t ∨ (i, j) = u ∨ (i, j) = v then -1 else 0

lemma check2 : ∀ s t, s ≠ t → Line s t → Ok (w2 1 s t) ∧ Ok (w2 (-1) s t) := by decide +kernel

lemma check3 : ∀ u : Fin 4 × Fin 4, u ≠ (0, 0) → u ≠ (1, 1) → (Line u (0, 0) ∨ Line u (1, 1)) →
    Ok (w3 1 (0, 0) (1, 1) u) ∧ Ok (w3 (-1) (0, 0) (1, 1) u) := by decide +kernel

lemma check6 : ∀ s : Fin 4 × Fin 4, ¬ (s.1 = s.2 ∧ s.1 ≠ 3) → ∀ t, ¬ (t.1 = t.2 ∧ t.1 ≠ 3) → ¬ Line s t →
    ∀ u, ¬ (u.1 = u.2 ∧ u.1 ≠ 3) → ¬ Line u s → ¬ Line u t →
    Ok (w6 s t u) ∨ ∀ v, ¬ (v.1 = v.2 ∧ v.1 ≠ 3) → v ≠ s → v ≠ t → v ≠ u →
      Ok (w7 0 s t u v) ∨ Ok (w7 1 s t u v) := by decide +kernel

/-! ### Permutations of rows and columns -/

lemma g2_perm {ι κ : Type*} [Fintype ι] {M : ι → κ → ℝ} (s : Equiv.Perm ι) (t : Equiv.Perm κ) (h : G2 M) :
    G2 fun i j => M (s i) (t j) := by
  obtain ⟨l, w, c, h0, h1, ⟨i, i', hi, hp, hp'⟩, ⟨k, k', hk, hn, hn'⟩, h2⟩ := h
  refine ⟨fun i => l (s i), fun j => w (t j), c, by rw [Equiv.sum_comp s l, h0], fun i => h1 _,
    ⟨s.symm i, s.symm i', by simpa using hi, by simpa using hp, by simpa using hp'⟩,
    ⟨s.symm k, s.symm k', by simpa using hk, by simpa using hn, by simpa using hn'⟩, fun j => ?_⟩
  rw [← h2 (t j)]
  exact Equiv.sum_comp s fun i => l i * M i (t j)

lemma good_perm {ι κ : Type*} [Fintype ι] [Fintype κ] {M : ι → κ → ℝ} (s : Equiv.Perm ι) (t : Equiv.Perm κ)
    (h : Good fun i j => M (s i) (t j)) : Good M := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨fun i j => N (s.symm i) (t.symm j), fun i j k l => ?_, ?_⟩
  · simpa using hN (s.symm i) (t.symm j) (s.symm k) (t.symm l)
  · rcases h with h | h
    · exact .inl (g2_perm s.symm t.symm h)
    · exact .inr (g2_perm (M := tr N) t.symm s.symm h)

lemma exists_perm : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    ∃ s : Equiv.Perm (Fin 4), s 0 = a ∧ s 1 = b ∧ s 2 = c := by decide +kernel

/-! ### The base case -/

/-- The integer weights as functions of the rank. -/
def f2 (a : ℤ) (u v x : Fin 16) : ℤ := if x = u ∨ x = v then a else 0
def f3 (a : ℤ) (u v w x : Fin 16) : ℤ := if x = u ∨ x = v ∨ x = w then a else 0
def f6 (v : Fin 16) : ℤ := if v = 15 ∨ v = 14 ∨ v = 13 then 1 else if v = 0 ∨ v = 1 ∨ v = 2 then -1 else 0
def f7 (a : ℤ) (v : Fin 16) : ℤ :=
  if v = 15 ∨ v = 14 ∨ v = 13 then a else if v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 then -1 else 0

lemma exists_perm2 : ∀ a b : Fin 4, a ≠ b → ∃ s : Equiv.Perm (Fin 4), s 0 = a ∧ s 1 = b := by decide +kernel

/-- Three extreme cells `u, v, w` (all largest or all smallest), not pairwise in different lines. -/
lemma good_of_three {M : Fin 4 → Fin 4 → ℝ} {r : Fin 4 × Fin 4 ≃ Fin 16}
    (hr : ∀ i j k l, M i j < M k l ↔ r (i, j) < r (k, l)) {a : ℤ} (ha : a = 1 ∨ a = -1) {u v w : Fin 16}
    (hf : Monotone (f3 a u v w)) (huv : ¬ Line (r.symm u) (r.symm v)) (hwu : w ≠ u) (hwv : w ≠ v)
    (hw : Line (r.symm w) (r.symm u) ∨ Line (r.symm w) (r.symm v)) : Good M := by
  simp only [Line, not_or] at huv
  obtain ⟨s, s0, s1⟩ := exists_perm2 _ _ huv.1
  obtain ⟨t, h0, h1⟩ := exists_perm2 _ _ huv.2
  refine good_perm s t (good_of_ok (f := f3 a u v w) (r := (s.prodCongr t).trans r) (fun i j k l => hr _ _ _ _) hf ?_)
  set r' := (s.prodCongr t).trans r with hr'
  have hu : r'.symm u = (0, 0) := by rw [Equiv.symm_apply_eq]; simp [hr', s0, h0]
  have hv : r'.symm v = (1, 1) := by rw [Equiv.symm_apply_eq]; simp [hr', s1, h1]
  have e : (fun i j => f3 a u v w (r' (i, j))) = w3 a (0, 0) (1, 1) (r'.symm w) := by
    funext i j; simp only [w3, f3, ← hu, ← hv, Equiv.eq_symm_apply]
  have h := check3 (r'.symm w) (fun h => hwu (r'.symm.injective (h.trans hu.symm)))
    (fun h => hwv (r'.symm.injective (h.trans hv.symm))) (by rw [← hu, ← hv]; simpa [hr', Line] using hw)
  rw [e]
  rcases ha with rfl | rfl
  exacts [h.1, h.2]

/-- The case where the three largest cells are the first three diagonal cells. -/
lemma good_of_diag {M : Fin 4 → Fin 4 → ℝ} {r : Fin 4 × Fin 4 ≃ Fin 16}
    (hr : ∀ i j k l, M i j < M k l ↔ r (i, j) < r (k, l)) (h15 : r (0, 0) = 15) (h14 : r (1, 1) = 14)
    (h13 : r (2, 2) = 13) (h01 : ¬ Line (r.symm 0) (r.symm 1)) (h20 : ¬ Line (r.symm 2) (r.symm 0))
    (h21 : ¬ Line (r.symm 2) (r.symm 1)) : Good M := by
  have hdiag : ∀ c : Fin 4 × Fin 4, (c.1 = c.2 ∧ c.1 ≠ 3) ↔ (r c = 15 ∨ r c = 14 ∨ r c = 13) := by
    intro c
    rw [← h15, ← h14, ← h13, r.apply_eq_iff_eq, r.apply_eq_iff_eq, r.apply_eq_iff_eq]
    revert c; decide +kernel
  have hn : ∀ v : Fin 16, v ≠ 15 → v ≠ 14 → v ≠ 13 → ¬ ((r.symm v).1 = (r.symm v).2 ∧ (r.symm v).1 ≠ 3) := by
    intro v h1 h2 h3; rw [hdiag]; simp [h1, h2, h3]
  have hs : ∀ u v : Fin 16, u ≠ v → r.symm u ≠ r.symm v := fun u v h h' => h (r.symm.injective h')
  have e6 : w6 (r.symm 0) (r.symm 1) (r.symm 2) = fun i j => f6 (r (i, j)) := by
    funext i j
    simp only [w6, f6, Equiv.eq_symm_apply, ← hdiag]
  have e7 : ∀ a, w7 a (r.symm 0) (r.symm 1) (r.symm 2) (r.symm 3) = fun i j => f7 a (r (i, j)) := by
    intro a; funext i j
    simp only [w7, f7, Equiv.eq_symm_apply, ← hdiag]
  rcases check6 (r.symm 0) (hn 0 (by decide) (by decide) (by decide)) (r.symm 1)
    (hn 1 (by decide) (by decide) (by decide)) h01 (r.symm 2) (hn 2 (by decide) (by decide) (by decide))
    h20 h21 with h | h
  · rw [e6] at h
    exact good_of_ok (f := f6) hr (by unfold Monotone; decide +kernel) h
  · rcases h (r.symm 3) (hn 3 (by decide) (by decide) (by decide)) (hs _ _ (by decide)) (hs _ _ (by decide))
      (hs _ _ (by decide)) with h | h
    · rw [e7] at h
      exact good_of_ok (f := f7 0) hr (by unfold Monotone; decide +kernel) h
    · rw [e7] at h
      exact good_of_ok (f := f7 1) hr (by unfold Monotone; decide +kernel) h

end Four

/-- The base case `4 × 4`. -/
theorem good_four (M : Fin 4 → Fin 4 → ℝ) (hM : Inj M) : Good M := by
  open Four in
  obtain ⟨r, hr⟩ := exists_rank hM
  have hs : ∀ u v : Fin 16, u ≠ v → r.symm u ≠ r.symm v := fun u v h h' => h (r.symm.injective h')
  have e2 : ∀ a u v, w2 a (r.symm u) (r.symm v) = fun i j => f2 a u v (r (i, j)) := fun a u v => by
    funext i j; simp only [w2, f2, Equiv.eq_symm_apply]
  by_cases t1 : Line (r.symm 15) (r.symm 14)
  · have h := (check2 _ _ (hs _ _ (by decide)) t1).1
    rw [e2] at h
    exact good_of_ok (f := f2 1 15 14) hr (by unfold Monotone; decide +kernel) h
  by_cases t2 : Line (r.symm 13) (r.symm 15) ∨ Line (r.symm 13) (r.symm 14)
  · exact good_of_three hr (.inl rfl) (by unfold Monotone; decide +kernel) t1 (by decide) (by decide) t2
  by_cases b1 : Line (r.symm 0) (r.symm 1)
  · have h := (check2 _ _ (hs _ _ (by decide)) b1).2
    rw [e2] at h
    exact good_of_ok (f := f2 (-1) 0 1) hr (by unfold Monotone; decide +kernel) h
  by_cases b2 : Line (r.symm 2) (r.symm 0) ∨ Line (r.symm 2) (r.symm 1)
  · exact good_of_three hr (.inr rfl) (by unfold Monotone; decide +kernel) b1 (by decide) (by decide) b2
  simp only [Line, not_or] at t1 t2 b1 b2
  obtain ⟨s, s0, s1, s2⟩ := exists_perm _ _ _ t1.1 (Ne.symm t2.1.1) (Ne.symm t2.2.1)
  obtain ⟨t, h0, h1, h2⟩ := exists_perm _ _ _ t1.2 (Ne.symm t2.1.2) (Ne.symm t2.2.2)
  refine good_perm s t (good_of_diag (r := (s.prodCongr t).trans r) (fun i j k l => hr _ _ _ _) ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [s0, h0]
  · simp [s1, h1]
  · simp [s2, h2]
  · simpa [Line] using b1
  · simpa [Line] using b2.1
  · simpa [Line] using b2.2

end RankedDistances.Proof
