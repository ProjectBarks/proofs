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

public import Mathlib

/-!
# Word length with respect to a generating set

`WordLen S n g` says that `g` is a product of exactly `n` elements of `S ∪ S⁻¹`.
`Within S n g` says that `g` is a product of at most `n` such elements.
The main result is that, in any finite image `f(G)`, every element of the subgroup generated
by `f(S)` is the image of a word of length at most `|K|`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

variable {G : Type*} [Group G]

/-- `g` is a product of exactly `n` elements of `S` and their inverses. -/
inductive WordLen (S : Set G) : ℕ → G → Prop
  | one : WordLen S 0 1
  | step {n : ℕ} {g s : G} : WordLen S n g → (s ∈ S ∨ s⁻¹ ∈ S) → WordLen S (n + 1) (g * s)

/-- `g` is a product of at most `n` elements of `S` and their inverses. -/
def Within (S : Set G) (n : ℕ) (g : G) : Prop := ∃ m ≤ n, WordLen S m g

variable {S : Set G} {n m : ℕ} {g h : G}

theorem WordLen.mul (hg : WordLen S n g) (hh : WordLen S m h) : WordLen S (n + m) (g * h) := by
  induction hh with
  | one => simpa using hg
  | step _ hs ih => rw [← mul_assoc]; exact ih.step hs

theorem WordLen.letter (hg : g ∈ S ∨ g⁻¹ ∈ S) : WordLen S 1 g := by
  simpa using (WordLen.one (S := S)).step hg

theorem WordLen.inv (hg : WordLen S n g) : WordLen S n g⁻¹ := by
  induction hg with
  | one => simpa using (WordLen.one (S := S))
  | @step n g s _ hs ih =>
    have hs' : s⁻¹ ∈ S ∨ s⁻¹⁻¹ ∈ S := by rw [inv_inv]; exact hs.symm
    rw [mul_inv_rev, add_comm]
    exact (WordLen.letter hs').mul ih

theorem WordLen.mem_closure (hg : WordLen S n g) : g ∈ Subgroup.closure S := by
  induction hg with
  | one => exact one_mem _
  | step _ hs ih =>
    refine mul_mem ih ?_
    rcases hs with hs | hs
    · exact Subgroup.subset_closure hs
    · simpa using inv_mem (Subgroup.subset_closure hs)

theorem WordLen.map {H : Type*} [Group H] (f : G →* H) (hg : WordLen S n g) :
    WordLen (f '' S) n (f g) := by
  induction hg with
  | one => rw [map_one]; exact WordLen.one
  | step _ hs ih =>
    rw [map_mul]
    refine ih.step ?_
    rcases hs with hs | hs
    · exact Or.inl ⟨_, hs, rfl⟩
    · exact Or.inr ⟨_, hs, map_inv f _⟩

theorem WordLen.of_map {H : Type*} [Group H] (f : G →* H) {x : H}
    (hx : WordLen (f '' S) n x) : ∃ g, WordLen S n g ∧ f g = x := by
  induction hx with
  | one => exact ⟨1, WordLen.one, map_one f⟩
  | @step n x s _ hs ih =>
    obtain ⟨g, hg, rfl⟩ := ih
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, hts⟩
    · exact ⟨g * t, hg.step (Or.inl ht), map_mul f _ _⟩
    · refine ⟨g * t⁻¹, hg.step (Or.inr (by rwa [inv_inv])), ?_⟩
      rw [map_mul, map_inv, hts, inv_inv]

/-- Bridge to the list form of word length. -/
theorem WordLen.exists_list (hg : WordLen S n g) :
    ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g := by
  induction hg with
  | one => exact ⟨[], rfl, by simp, rfl⟩
  | @step n g s _ hs ih =>
    obtain ⟨l, hl, hS, rfl⟩ := ih
    refine ⟨l ++ [s], by simp [hl], ?_, by simp⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hS x hx
    · rw [List.mem_singleton.1 hx]; exact hs

theorem WordLen.of_list (l : List G) (hl : ∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) :
    WordLen S l.length l.prod := by
  induction l with
  | nil => exact WordLen.one
  | cons x l ih =>
    have := (WordLen.letter (hl x (by simp))).mul (ih fun y hy => hl y (by simp [hy]))
    simpa [add_comm] using this

theorem within_iff_list : Within S n g ↔
    ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g := by
  constructor
  · rintro ⟨m, hm, hg⟩
    obtain ⟨l, rfl, h1, h2⟩ := hg.exists_list
    exact ⟨l, hm, h1, h2⟩
  · rintro ⟨l, hl, h1, rfl⟩
    exact ⟨_, hl, WordLen.of_list l h1⟩

theorem Within.mono (hg : Within S n g) (h : n ≤ m) : Within S m g := by
  obtain ⟨k, hk, hg⟩ := hg
  exact ⟨k, hk.trans h, hg⟩

theorem Within.one : Within S n 1 := ⟨0, Nat.zero_le _, WordLen.one⟩

theorem Within.mul (hg : Within S n g) (hh : Within S m h) : Within S (n + m) (g * h) := by
  obtain ⟨a, ha, hg⟩ := hg
  obtain ⟨b, hb, hh⟩ := hh
  exact ⟨a + b, add_le_add ha hb, hg.mul hh⟩

theorem Within.inv (hg : Within S n g) : Within S n g⁻¹ := by
  obtain ⟨a, ha, hg⟩ := hg
  exact ⟨a, ha, hg.inv⟩

theorem Within.mem_closure (hg : Within S n g) : g ∈ Subgroup.closure S := by
  obtain ⟨a, _, hg⟩ := hg
  exact hg.mem_closure

theorem Within.map {H : Type*} [Group H] (f : G →* H) (hg : Within S n g) :
    Within (f '' S) n (f g) := by
  obtain ⟨a, ha, hg⟩ := hg
  exact ⟨a, ha, hg.map f⟩

theorem Within.of_map {H : Type*} [Group H] (f : G →* H) {x : H}
    (hx : Within (f '' S) n x) : ∃ g, Within S n g ∧ f g = x := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hx.of_map f
  exact ⟨g, ⟨a, ha, hg⟩, rfl⟩

/-- Every element of the generated subgroup has some finite word length. -/
theorem exists_wordLen (hg : g ∈ Subgroup.closure S) : ∃ n, WordLen S n g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, WordLen.letter (Or.inl hx)⟩
  | one => exact ⟨0, WordLen.one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨_, ha.mul hb⟩
  | inv x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨_, ha.inv⟩

/-- The image in `K` of the ball of radius `n`. -/
def ballImage {K : Type*} [Group K] (f : G →* K) (S : Set G) (n : ℕ) : Set K :=
  {x | ∃ g, Within S n g ∧ f g = x}

theorem ballImage_closed {K : Type*} [Group K] (f : G →* K)
    (hstab : ballImage f S (n + 1) ⊆ ballImage f S n) (hg : g ∈ Subgroup.closure S) :
    f g ∈ ballImage f S n := by
  obtain ⟨k, hk⟩ := exists_wordLen hg
  clear hg
  induction hk with
  | one => exact ⟨1, Within.one, rfl⟩
  | @step k g s _ hs ih =>
    obtain ⟨g', ⟨a, ha, hg'⟩, he⟩ := ih
    exact hstab ⟨g' * s, ⟨a + 1, Nat.succ_le_succ ha, hg'.step hs⟩, by rw [map_mul, map_mul, he]⟩

theorem ballImage_growth {K : Type*} [Group K] [Finite K] (f : G →* K) (S : Set G) (n : ℕ) :
    (∀ g ∈ Subgroup.closure S, f g ∈ ballImage f S n) ∨ n < (ballImage f S n).ncard := by
  induction n with
  | zero =>
    right
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨1, 1, Within.one, map_one f⟩
  | succ n ih =>
    have hsub : ballImage f S n ⊆ ballImage f S (n + 1) := by
      rintro x ⟨g, hg, rfl⟩; exact ⟨g, hg.mono (Nat.le_succ _), rfl⟩
    rcases ih with ih | ih
    · exact Or.inl fun g hg => hsub (ih g hg)
    · by_cases hstab : ballImage f S (n + 1) ⊆ ballImage f S n
      · exact Or.inl fun g hg => hsub (ballImage_closed f hstab hg)
      · right
        have := Set.ncard_lt_ncard (ssubset_of_subset_not_subset hsub hstab) (Set.toFinite _)
        omega

/-- In a finite image, every element of the generated subgroup is the image of a word of
length at most the order of the target group. -/
theorem exists_within_map {K : Type*} [Group K] [Finite K] (f : G →* K)
    (hg : g ∈ Subgroup.closure S) : ∃ g', Within S (Nat.card K) g' ∧ f g' = f g := by
  rcases ballImage_growth f S (Nat.card K) with h | h
  · exact h g hg
  · exact absurd h (not_lt.2 (Set.ncard_le_card _))

end Crit.Words
