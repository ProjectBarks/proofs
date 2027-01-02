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

public import SuperApproximation.Expansion.Walk

/-!
# Elementary combinatorial tools

* `mass_sq_le_index_mul`: for a symmetric weight `μ` and a subgroup `K` of finite index,
  `μ(A)² ≤ [G : K] · (μ ∗ μ)(A² ∩ K)`.
* `Covers`: covering of one subgroup modulo another, and its chaining.
* `wordBall`: products of at most `C` elements of `A ∪ A⁻¹`.
* `exists_average_le`: the first moment method.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset
open scoped Pointwise

section Mass

variable {G : Type*} [Group G]

open Classical in
/-- Mass that the convolution `μ ∗ μ`, restricted to pairs from `A`, gives to the subgroup `K`. -/
noncomputable def pairMass (μ : G → ℝ) (A : Finset G) (K : Subgroup G) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, if a * b ∈ K then μ a * μ b else 0

/-- Cauchy–Schwarz over cosets: `μ(A)² ≤ [G : K] (μ ∗ μ)(A² ∩ K)`. -/
theorem mass_sq_le_index_mul (μ : G → ℝ) (hμ : ∀ g, μ g⁻¹ = μ g) (A : Finset G)
    (hA : ∀ a ∈ A, a⁻¹ ∈ A) (K : Subgroup G) [K.FiniteIndex] :
    (∑ a ∈ A, μ a) ^ 2 ≤ K.index * pairMass μ A K := by
  classical
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  let q : G → G ⧸ K := fun a => a
  let m : G ⧸ K → ℝ := fun c => ∑ a ∈ A with q a = c, μ a
  have hsum : ∑ c, m c = ∑ a ∈ A, μ a := sum_fiberwise A q μ
  have hcs : (∑ c, m c) ^ 2 ≤ (Fintype.card (G ⧸ K) : ℝ) * ∑ c, m c ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (G ⧸ K))) (f := m)
  have hcard : Fintype.card (G ⧸ K) = K.index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hsq : ∑ c, m c ^ 2 = ∑ a ∈ A, ∑ b ∈ A, if a⁻¹ * b ∈ K then μ a * μ b else 0 := by
    have h1 : ∀ c, m c ^ 2 = ∑ a ∈ A with q a = c, μ a * m (q a) := by
      intro c
      rw [sq, sum_mul]
      exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
    simp_rw [h1]
    rw [sum_fiberwise A q (fun a => μ a * m (q a))]
    refine sum_congr rfl fun a _ => ?_
    simp only [m, mul_sum, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    simp [q, eq_comm (a := (b : G ⧸ K)), QuotientGroup.eq]
  have hinv : pairMass μ A K = ∑ a ∈ A, ∑ b ∈ A, if a⁻¹ * b ∈ K then μ a * μ b else 0 := by
    unfold pairMass
    refine sum_nbij' (fun a => a⁻¹) (fun a => a⁻¹) hA hA (by simp) (by simp) ?_
    intro a _
    simp [hμ]
  rw [hinv, ← hsq, ← hsum, ← hcard]
  exact hcs

end Mass

section Cover

variable {G : Type*} [Group G]

/-- `Y` covers `S` modulo `E`: every element of `S` lies in `y E` for some `y ∈ Y ∩ S`. -/
def Covers (Y : Set G) (S E : Subgroup G) : Prop :=
  ∀ g ∈ S, ∃ y ∈ Y, y ∈ S ∧ y⁻¹ * g ∈ E

variable {Y Y' : Set G} {S S' E E' : Subgroup G}

theorem Covers.mono (h : Covers Y S E) (hY : Y ⊆ Y') (hS : S' ≤ S) (hE : E ≤ E')
    (hE' : E' ≤ S') : Covers Y' S' E' := by
  intro g hg
  obtain ⟨y, hy, -, hyg⟩ := h g (hS hg)
  refine ⟨y, hY hy, ?_, hE hyg⟩
  have : y = g * (y⁻¹ * g)⁻¹ := by group
  rw [this]
  exact mul_mem hg (inv_mem (hE' (hE hyg)))

theorem Covers.mul (h : Covers Y S E) (h' : Covers Y' S' E') (hES : E ≤ S') (hS : S' ≤ S) :
    Covers (Y * Y') S E' := by
  intro g hg
  obtain ⟨y, hy, hyS, hyg⟩ := h g hg
  obtain ⟨z, hz, hzS, hzg⟩ := h' _ (hES hyg)
  exact ⟨y * z, Set.mul_mem_mul hy hz, mul_mem hyS (hS hzS), by simpa [mul_assoc] using hzg⟩

/-- The product `Y 0 * Y 1 * ⋯ * Y (n-1)`. -/
def chainProd (Y : ℕ → Set G) : ℕ → Set G
  | 0 => 1
  | n + 1 => chainProd Y n * Y n

/-- Greedy covering along a chain of overlapping windows. -/
theorem Covers.chain (Y : ℕ → Set G) (S E : ℕ → Subgroup G) (n : ℕ)
    (h : ∀ i ≤ n, Covers (Y i) (S i) (E i))
    (hES : ∀ i < n, E i ≤ S (i + 1)) (hS : ∀ i < n, S (i + 1) ≤ S 0) :
    Covers (chainProd Y (n + 1)) (S 0) (E n) := by
  induction n with
  | zero => simpa [chainProd] using h 0 le_rfl
  | succ n ih =>
    exact (ih (fun i hi => h i (by omega)) (fun i hi => hES i (by omega))
      (fun i hi => hS i (by omega))).mul (h _ le_rfl) (hES n (by omega)) (hS n (by omega))

/-- Products of at most `C` elements of `A ∪ A⁻¹`. -/
def wordBall (A : Set G) (C : ℕ) : Set G :=
  {g | ∃ l : List G, l.length ≤ C ∧ (∀ a ∈ l, a ∈ A ∨ a⁻¹ ∈ A) ∧ l.prod = g}

variable {A B : Set G} {C D : ℕ} {g h : G}

theorem one_mem_wordBall : (1 : G) ∈ wordBall A C := ⟨[], Nat.zero_le _, by simp, rfl⟩

theorem mem_wordBall_of_mem (hg : g ∈ A) (hC : 1 ≤ C) : g ∈ wordBall A C :=
  ⟨[g], hC, by simpa using Or.inl hg, by simp⟩

theorem wordBall_mono (hAB : A ⊆ B) (hCD : C ≤ D) : wordBall A C ⊆ wordBall B D := by
  rintro g ⟨l, hl, hmem, rfl⟩
  exact ⟨l, hl.trans hCD, fun a ha => (hmem a ha).imp (@hAB _) (@hAB _), rfl⟩

theorem mul_mem_wordBall (hg : g ∈ wordBall A C) (hh : h ∈ wordBall A D) :
    g * h ∈ wordBall A (C + D) := by
  obtain ⟨l, hl, hmem, rfl⟩ := hg
  obtain ⟨l', hl', hmem', rfl⟩ := hh
  refine ⟨l ++ l', by simp; omega, fun a ha => ?_, by simp⟩
  rcases List.mem_append.1 ha with ha | ha
  exacts [hmem a ha, hmem' a ha]

theorem inv_mem_wordBall (hg : g ∈ wordBall A C) : g⁻¹ ∈ wordBall A C := by
  obtain ⟨l, hl, hmem, rfl⟩ := hg
  refine ⟨(l.map (·⁻¹)).reverse, by simpa using hl, fun a ha => ?_, (List.prod_inv_reverse l).symm⟩
  simp only [List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  simpa using (hmem b hb).symm

theorem wordBall_wordBall_subset : wordBall (wordBall A C) D ⊆ wordBall A (D * C) := by
  rintro g ⟨l, hl, hmem, rfl⟩
  refine wordBall_mono subset_rfl (Nat.mul_le_mul_right C hl) ?_
  clear hl
  induction l with
  | nil => exact one_mem_wordBall
  | cons a l ih =>
    have ha : a ∈ wordBall A C := (hmem a (by simp)).elim id fun h => by
      simpa using inv_mem_wordBall h
    have := mul_mem_wordBall ha (ih fun b hb => hmem b (by simp [hb]))
    simpa [Nat.succ_mul, add_comm] using this

theorem list_prod_mem_wordBall (l : List G) (h : ∀ a ∈ l, a ∈ wordBall A C) :
    l.prod ∈ wordBall A (l.length * C) :=
  wordBall_wordBall_subset ⟨l, le_rfl, fun a ha => Or.inl (h a ha), rfl⟩

end Cover

section Moment

/-- First moment method: some point is at least the average. -/
theorem exists_average_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∃ ω, (∑ ω, f ω) / Fintype.card Ω ≤ f ω := by
  obtain ⟨ω, -, hω⟩ := exists_max_image univ f univ_nonempty
  refine ⟨ω, ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm]
  simpa using sum_le_card_nsmul univ f _ hω

/-- Weighted first moment method over a family of events. -/
theorem exists_weight_ge {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] (I : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (P : Ω → ι → Prop) [∀ ω i, Decidable (P ω i)] (c : ℝ)
    (hP : ∀ i ∈ I, c * Fintype.card Ω ≤ (univ.filter fun ω => P ω i).card) :
    ∃ ω, c * ∑ i ∈ I, w i ≤ ∑ i ∈ I with P ω i, w i := by
  obtain ⟨ω, hω⟩ := exists_average_le fun ω => ∑ i ∈ I with P ω i, w i
  refine ⟨ω, le_trans ?_ hω⟩
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hP i hi) (hw i hi)]

end Moment

end Calculus
