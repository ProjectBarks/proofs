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

public import ThinPart.LieArith.Hankel

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix

noncomputable section

/-! # Counting distinct values different from one -/

open Filter Topology

/-- The differences of consecutive terms. -/
def dseq {R : Type} [CommRing R] (p : ℕ → R) (j : ℕ) : R := p (j + 1) - p j

section
variable {ι : Type} [Fintype ι]

open Classical in
/-- The values different from `1`. -/
def nodes (v : ι → ℂ) : Finset ℂ := (univ.image v).erase 1

theorem mem_nodes {v : ι → ℂ} {z : ℂ} : z ∈ nodes v ↔ z ≠ 1 ∧ ∃ i, v i = z := by
  classical simp [nodes]

theorem card_nodes_le (v : ι → ℂ) : (nodes v).card ≤ Fintype.card ι := by
  classical exact card_erase_le.trans (card_image_le.trans card_univ.le)

theorem dseq_eq (v : ι → ℂ) (j : ℕ) : dseq (fun j => ∑ i, v i ^ j) j =
    ∑ z ∈ nodes v, ((z - 1) * ((univ.filter fun i => v i = z).card : ℂ)) * z ^ j := by
  classical
  have : dseq (fun j => ∑ i, v i ^ j) j = ∑ z ∈ univ.image v,
      ((z - 1) * ((univ.filter fun i => v i = z).card : ℂ)) * z ^ j := by
    simp only [dseq, sum_pow_eq_image v, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  rw [this, nodes]
  exact (sum_erase _ (by simp)).symm

theorem le_card_nodes {v : ι → ℂ} {h : ℕ} (H : hank h (dseq fun j => ∑ i, v i ^ j) ≠ 0) :
    h ≤ (nodes v).card := not_lt.1 fun h' => H (hank_eq_zero _ _ _ (dseq_eq v) h')

theorem hank_nodes (v : ι → ℂ) : hank (nodes v).card (dseq fun j => ∑ i, v i ^ j) ≠ 0 := by
  classical
  refine hank_ne_zero _ _ (fun z hz => ?_) _ (dseq_eq v) rfl
  obtain ⟨h1, i, rfl⟩ := mem_nodes.1 hz
  exact mul_ne_zero (sub_ne_zero.2 h1) (Nat.cast_ne_zero.2 (card_pos.2 ⟨i, by simp⟩).ne')

/-- If `v` refines `w`, it has more nodes. -/
theorem card_nodes_lt {v w : ι → ℂ} (h : ∀ i j, v i = v j → w i = w j)
    (h1 : ∀ i, v i = 1 → w i = 1) {i₀ : ι} (hv : v i₀ ≠ 1) (hw : w i₀ = 1) :
    (nodes w).card < (nodes v).card := by
  classical
  let F : ℂ → ℂ := fun z => if hz : ∃ i, v i = z then w hz.choose else 1
  have hF : ∀ i, F (v i) = w i := fun i => by
    have hz : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [F, dif_pos hz]; exact h _ _ hz.choose_spec
  have hsub : nodes w ⊆ ((nodes v).erase (v i₀)).image F := fun z hz => by
    obtain ⟨h2, i, rfl⟩ := mem_nodes.1 hz
    refine mem_image.2 ⟨v i, mem_erase.2 ⟨fun e => h2 ?_, mem_nodes.2 ⟨fun e => h2 (h1 i e), i, rfl⟩⟩,
      hF i⟩
    rw [h i i₀ e, hw]
  have := (card_le_card hsub).trans card_image_le
  have hm : v i₀ ∈ nodes v := mem_nodes.2 ⟨hv, i₀, rfl⟩
  have := card_pos.2 ⟨_, hm⟩
  rw [card_erase_of_mem hm] at *
  omega

end

/-- A point separating all pairs of a finite family of additive maps that are separated
somewhere. -/
theorem exists_sep {V ι : Type} [AddCommGroup V] [Module ℚ V] [Finite ι] (l : ι → V →+ ℂ) :
    ∃ x, ∀ i j, l i x = l j x → ∀ y, l i y = l j y := by
  let K : {p : ι × ι // ∃ y, l p.1 y ≠ l p.2 y} → Submodule ℚ V := fun p =>
    LinearMap.ker ((l p.1.1 - l p.1.2).toRatLinearMap)
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K fun p hp => by
    obtain ⟨y, hy⟩ := p.2
    have : y ∈ K p := hp ▸ Submodule.mem_top
    exact hy (sub_eq_zero.1 this)
  refine ⟨x, fun i j e y => ?_⟩
  by_contra hy
  exact hx ⟨(i, j), y, hy⟩ (sub_eq_zero.2 e)

/-- Products of sums expand over tuples. -/
theorem prod_pow_sum {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] (v : κ → ι → ℂ)
    (M j : ℕ) : ∏ σ, (∑ a, v σ a ^ j) ^ M = ∑ f : κ × Fin M → ι, (∏ p, v p.1 (f p)) ^ j := by
  have : ∏ σ, (∑ a, v σ a ^ j) ^ M = ∏ p : κ × Fin M, ∑ a, v p.1 a ^ j := by
    rw [Fintype.prod_prod_type]; simp
  rw [this, Fintype.prod_sum]
  simp [prod_pow]

end

end LieArith
