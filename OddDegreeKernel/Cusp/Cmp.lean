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

public import OddDegreeKernel.Cusp.Cnt
public import OddDegreeKernel.Cusp.Exp

/-! Comparison of the exponent of the skeleton count with the exponent `bd`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset Real

variable {n : ℕ} {p : ℕ → ℕ}

noncomputable section

/-- The additive form of `stepf`. -/
def steps (n : ℕ) (p : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  if p k ≤ k then
    (∑ i ∈ Ix n p k, g i k) + (if p k < k then g k k + ∑ i ∈ free n p k (p k), g i (p k) else 0)
  else 0

lemma stepf_exp (g : ℕ → ℕ → ℝ) (k : ℕ) :
    stepf n p (fun i j => exp (g i j)) k = exp (steps n p g k) := by
  unfold stepf steps
  split_ifs <;> simp [exp_add, exp_sum]

lemma steps_lin (g : ℕ → ℕ → ℝ) (u t : ℝ) (k : ℕ) :
    steps n p (fun i j => u + t * g i j) k = u * steps n p (fun _ _ => 1) k + t * steps n p g k := by
  unfold steps
  split_ifs <;> simp [sum_add_distrib, ← mul_sum] <;> ring

lemma steps_one_le (k : ℕ) : steps n p (fun _ _ => 1) k ≤ 2 * n + 1 := by
  have h1 : ((Ix n p k).card : ℝ) ≤ n := by exact_mod_cast (card_le_univ _).trans (by simp)
  have h2 : ((free n p k (p k)).card : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ _).trans (by simp)
  unfold steps
  split_ifs <;> simp <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma sum_Ix (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    ∑ i ∈ univ.filter (fun i : Fin n => P i), g i = ∑ i ∈ range n, if P i then g i else 0 := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if P i then g i else 0)]

/-- First kind of charged entry. -/
def cA (p : ℕ → ℕ) (i k : ℕ) : Prop := i < k ∧ p i < k ∧ p k ≤ k
/-- Second kind: free entry `i` of the column `mu`. -/
def cB (p : ℕ → ℕ) (i mu : ℕ) : Prop := mu < p mu ∧ i < p mu ∧ p i < mu

instance (i k : ℕ) : Decidable (cA p i k) := by unfold cA; infer_instance
instance (i k : ℕ) : Decidable (cB p i k) := by unfold cB; infer_instance

lemma steps_eq (hp : Invol n p) (g : ℕ → ℕ → ℝ) {k : ℕ} (hk : k < n) :
    steps n p g k = (∑ i ∈ range n, if cA p i k then g i k else 0) +
      (if p k < k then g k k else 0) +
      ∑ i ∈ range n, if p k < k ∧ cB p i (p k) then g i (p k) else 0 := by
  have hA : ∀ i, cA p i k ↔ (i < k ∧ p i < k) ∧ p k ≤ k := fun i => by unfold cA; tauto
  simp only [hA, cB, hp.inv k hk]
  unfold steps Ix free
  rw [sum_Ix (fun i => i < k ∧ p i < k) fun i => g i k]
  simp only [Ix, filter_filter]
  rw [sum_Ix (fun i => (i < k ∧ p i < k) ∧ p i < p k) fun i => g i (p k)]
  rcases lt_trichotomy (p k) k with h | h | h
  · have e1 : ∀ i, ((i < k ∧ p i < k) ∧ p i < p k) ↔ (p k < k ∧ p k < k ∧ i < k ∧ p i < p k) :=
      fun i => by omega
    simp only [h, h.le, ite_true, and_true, true_and, e1]
    ring
  · simp [h]
  · simp [not_le.2 h, not_lt.2 h.le]

lemma sum_reindex (hp : Invol n p) (f : ℕ → ℝ) : ∑ k ∈ range n, f (p k) = ∑ k ∈ range n, f k :=
  sum_nbij' p p (fun i hi => mem_range.2 (hp.lt i (mem_range.1 hi)))
    (fun i hi => mem_range.2 (hp.lt i (mem_range.1 hi)))
    (fun i hi => hp.inv i (mem_range.1 hi)) (fun i hi => hp.inv i (mem_range.1 hi)) fun _ _ => rfl

lemma pair_le (hp : Invol n p) {g : ℕ → ℕ → ℝ} (hg : ∀ i j, g i j = g j i) {eps : ℝ}
    (he : 0 ≤ eps) {x y : ℕ} (hxy : x < y) (hy : y < n) (hc : Charged p x y → -eps ≤ g x y) :
    (if cA p x y then g x y else 0) + (if cA p y x then g y x else 0) +
      (if cB p x y then g x y else 0) + (if cB p y x then g y x else 0) ≤
      (if Charged p x y then g x y else 0) + eps := by
  have hne : p x ≠ p y := fun e => by
    have := congrArg p e; rw [hp.inv x (by omega), hp.inv y hy] at this; omega
  have hne' : p y ≠ x ∨ p x = y := by
    by_cases h : p y = x
    · exact Or.inr ((hp.eq_iff hy (by omega)).1 h)
    · exact Or.inl h
  have hne'' : p x ≠ y ∨ p y = x := by
    by_cases h : p x = y
    · exact Or.inr ((hp.eq_iff (by omega) hy).1 h)
    · exact Or.inl h
  rw [hg y x, ite_eq_right (show ¬ cA p y x by unfold cA; omega)]
  by_cases hch : Charged p x y
  · have := hc hch
    rw [ite_eq_left hch]
    unfold cA cB
    split_ifs <;> linarith
  · have h1 : ¬ p x < y := fun h => hch (Or.inl h)
    have h2 : ¬ cB p y x := fun ⟨a, b, c⟩ => hch (Or.inr ⟨by omega, c.le, x, c, by
      rw [hp.inv y hy]; exact ⟨hxy, b⟩⟩)
    rw [ite_eq_right hch, ite_eq_right (show ¬ cA p x y from fun h => h1 h.2.1),
      ite_eq_right (show ¬ cB p x y from fun h => h1 h.2.2), ite_eq_right h2]
    linarith

/-- The exponent of the skeleton count is at most `bd`, up to the slack. -/
theorem sum_steps_le (hp : Invol n p) {s : ℕ → ℝ} {eps : ℝ} (he : 0 ≤ eps)
    (hmono : ∀ i j, i ≤ j → j < n → s i ≤ s j) (hc : ∀ i < n, -eps ≤ lr s i (p i)) :
    ∑ k ∈ range n, steps n p (lr s) k ≤ bd n p s + n * n * eps := by
  set g := lr s
  have hg : ∀ i j, g i j = g j i := fun i j => by simp only [g, lr]; ring
  have hch : ∀ x y, x < y → y < n → Charged p x y → -eps ≤ g x y := by
    intro x y hxy hy h
    rcases h with h | ⟨h1, h2, -⟩
    · have := hc x (by omega); have := hmono (p x) y h.le hy
      simp only [g, lr] at *; linarith
    · have := hc y hy; have := hmono (p y) x h2 (by omega)
      simp only [g, lr] at *; linarith
  rw [sum_congr rfl fun k hk => steps_eq hp g (mem_range.1 hk), sum_add_distrib, sum_add_distrib]
  have hB : ∑ k ∈ range n, ∑ i ∈ range n, (if p k < k ∧ cB p i (p k) then g i (p k) else 0) =
      ∑ mu ∈ range n, ∑ i ∈ range n, if cB p i mu then g i mu else 0 := by
    rw [← sum_reindex hp fun mu => ∑ i ∈ range n, if cB p i mu then g i mu else 0]
    refine sum_congr rfl fun k hk => sum_congr rfl fun i _ => ?_
    rw [mem_range] at hk
    by_cases h : cB p i (p k)
    · have : p k < k := by have := h.1; rwa [hp.inv k hk] at this
      simp [h, this]
    · simp [h]
  rw [hB]
  unfold bd cost
  rw [sum_add_distrib, sum_tri]
  set T : ℕ → ℕ → ℝ := fun x y => (if cA p x y then g x y else 0) + if cB p x y then g x y else 0
  have hT : (∑ k ∈ range n, ∑ i ∈ range n, if cA p i k then g i k else 0) +
      ∑ mu ∈ range n, ∑ i ∈ range n, (if cB p i mu then g i mu else 0) =
      ∑ x ∈ range n, ∑ y ∈ range n, if x < y then T x y + T y x else 0 := by
    have e1 : (∑ k ∈ range n, ∑ i ∈ range n, if cA p i k then g i k else 0) +
        ∑ mu ∈ range n, ∑ i ∈ range n, (if cB p i mu then g i mu else 0) =
        ∑ x ∈ range n, ∑ y ∈ range n, T x y := by
      rw [sum_comm (s := range n) (f := fun x y => T x y), ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [← sum_add_distrib]
    rw [e1]
    have e2 : ∀ x ∈ range n, ∀ y ∈ range n, T x y =
        (if x < y then T x y else 0) + if y < x then T x y else 0 := by
      intro x _ y _
      rcases lt_trichotomy x y with h | rfl | h
      · simp [h, not_lt.2 h.le]
      · simp [T, cA, show ¬ cB p x x from fun h => lt_asymm h.1 h.2.2]
      · simp [h, not_lt.2 h.le]
    rw [sum_congr rfl fun x hx => sum_congr rfl (e2 x hx)]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun x y => if y < x then T x y else 0), ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp
  have hle : ∑ x ∈ range n, ∑ y ∈ range n, (if x < y then T x y + T y x else 0) ≤
      ∑ x ∈ range n, ∑ y ∈ range n, ((if x < y then (if Charged p x y then g x y else 0) else 0)
        + eps) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
    split_ifs with hxy h1
    · have := pair_le hp hg he hxy (mem_range.1 hy) (hch x y hxy (mem_range.1 hy))
      rw [ite_eq_left h1] at this
      simp only [T]; linarith
    · have := pair_le hp hg he hxy (mem_range.1 hy) (hch x y hxy (mem_range.1 hy))
      rw [ite_eq_right h1] at this
      simp only [T]; linarith
    · linarith
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hle
  linarith

end
end CountPart.Cusp
