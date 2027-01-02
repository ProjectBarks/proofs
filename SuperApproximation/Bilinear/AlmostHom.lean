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

public import SuperApproximation.Definitions

/-!
# Almost homomorphisms of finite groups

A map `ψ : G → H` from a finite group that is multiplicative on all but a small fraction of
pairs agrees with a homomorphism on all but a small fraction of `G`. This is the content of
Tang–Zhang, arXiv:2308.09982v5, Proposition 3.1, proved here by majority correction.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset

variable {G H : Type*} [Group G] [Fintype G] [Group H] [DecidableEq H]

/-- The number of pairs on which `ψ` fails to be multiplicative. -/
def homDefect (ψ : G → H) : ℕ :=
  (univ.filter fun p : G × G => ψ (p.1 * p.2) ≠ ψ p.1 * ψ p.2).card

/-- The candidate for the value at `x` suggested by `y`. -/
def homCand (ψ : G → H) (x y : G) : H := ψ (x * y) * (ψ y)⁻¹

/-- The number of candidates at `x` equal to `c`. -/
def homVotes (ψ : G → H) (x : G) (c : H) : ℕ := (univ.filter fun y => homCand ψ x y = c).card

lemma homDefect_eq_sum (ψ : G → H) :
    homDefect ψ = ∑ x : G, ∑ y : G, if ψ (x * y) ≠ ψ x * ψ y then 1 else 0 := by
  rw [homDefect, card_filter, Fintype.sum_prod_type]

lemma homVotes_eq_sum (ψ : G → H) (x : G) (c : H) :
    homVotes ψ x c = ∑ y : G, if homCand ψ x y = c then 1 else 0 := by
  rw [homVotes, card_filter]

lemma homVotes_le (ψ : G → H) (x : G) (c : H) : homVotes ψ x c ≤ Fintype.card G :=
  card_le_univ _

/-- Pairs of disagreeing candidates are rare. -/
lemma sum_homVotes_ge (ψ : G → H) (x : G) :
    Fintype.card G * Fintype.card G ≤ (∑ u : G, homVotes ψ x (homCand ψ x u)) + 2 * homDefect ψ := by
  set b : G → G → ℕ := fun x y => if ψ (x * y) ≠ ψ x * ψ y then 1 else 0 with hb
  have key : ∀ u w : G, 1 ≤ (if homCand ψ x (u * w) = homCand ψ x u then 1 else 0) +
      b (x * u) w + b u w := by
    intro u w
    simp only [hb]
    by_cases h1 : ψ (x * u * w) = ψ (x * u) * ψ w
    · by_cases h2 : ψ (u * w) = ψ u * ψ w
      · have : homCand ψ x (u * w) = homCand ψ x u := by
          simp only [homCand, ← mul_assoc, h1, h2]; group
        rw [ite_eq_left this]; omega
      · rw [ite_eq_left h2]; omega
    · rw [ite_eq_left h1]; omega
  have e1 : ∀ u, homVotes ψ x (homCand ψ x u) =
      ∑ w : G, if homCand ψ x (u * w) = homCand ψ x u then 1 else 0 := by
    intro u
    rw [homVotes_eq_sum]
    exact (Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun _ => rfl).symm
  have e2 : ∑ u : G, ∑ w : G, b (x * u) w = homDefect ψ := by
    rw [homDefect_eq_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ (fun u => ∑ w, b u w) fun _ => rfl
  have e3 : ∑ u : G, ∑ w : G, b u w = homDefect ψ := (homDefect_eq_sum ψ).symm
  calc Fintype.card G * Fintype.card G = ∑ _u : G, ∑ _w : G, 1 := by simp
    _ ≤ ∑ u : G, ∑ w : G, ((if homCand ψ x (u * w) = homCand ψ x u then 1 else 0) +
      b (x * u) w + b u w) := sum_le_sum fun u _ => sum_le_sum fun w _ => key u w
    _ = _ := by
      simp only [sum_add_distrib, e2, e3, ← e1]; ring

lemma exists_majority (ψ : G → H) (x : G) :
    ∃ c : H, Fintype.card G * (Fintype.card G - homVotes ψ x c) ≤ 2 * homDefect ψ := by
  obtain ⟨u, -, hu⟩ := exists_max_image univ (fun u => homVotes ψ x (homCand ψ x u)) univ_nonempty
  refine ⟨homCand ψ x u, ?_⟩
  have h1 := sum_homVotes_ge ψ x
  have h2 : ∑ v : G, homVotes ψ x (homCand ψ x v) ≤
      Fintype.card G * homVotes ψ x (homCand ψ x u) := by
    simpa using sum_le_card_nsmul univ _ _ hu
  rw [Nat.mul_sub]
  omega

/-- **Almost homomorphisms.** If `ψ` fails to be multiplicative on at most a twelfth of all
pairs, then some homomorphism `f` differs from `ψ` at no more than `2 * homDefect ψ / |G|`
points. -/
theorem exists_monoidHom_of_homDefect (ψ : G → H)
    (h : 12 * homDefect ψ ≤ Fintype.card G * Fintype.card G) :
    ∃ f : G →* H, Fintype.card G * (univ.filter fun x => f x ≠ ψ x).card ≤ 2 * homDefect ψ := by
  choose f hf using exists_majority ψ
  generalize hN : Fintype.card G = N at h hf ⊢
  have hNpos : 0 < N := hN ▸ Fintype.card_pos
  -- the number of dissenting candidates
  let E : G → Finset G := fun x => univ.filter fun y => homCand ψ x y ≠ f x
  have hE : ∀ x, (E x).card = N - homVotes ψ x (f x) := by
    intro x
    have := card_filter_add_card_filter_not (s := (univ : Finset G))
      (fun y => homCand ψ x y = f x)
    rw [card_univ, hN] at this
    change homVotes ψ x (f x) + (E x).card = N at this
    omega
  have hE6 : ∀ x, 6 * (E x).card ≤ N := by
    intro x
    rw [hE]
    have := hf x
    by_contra hc
    have : N * N < N * (6 * (N - homVotes ψ x (f x))) := Nat.mul_lt_mul_of_pos_left (by omega) hNpos
    rw [mul_left_comm] at this
    omega
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    classical
    let E' : Finset G := univ.filter fun u => homCand ψ x (y * u) ≠ f x
    have hE' : E'.card = (E x).card := by
      refine card_equiv (Equiv.mulLeft y) fun u => ?_
      simp [E', E]
    have hlt : (E (x * y) ∪ E' ∪ E y).card < (univ : Finset G).card := by
      have a1 := card_union_le (E (x * y) ∪ E') (E y)
      have a2 := card_union_le (E (x * y)) E'
      have := hE6 (x * y); have := hE6 x; have := hE6 y
      rw [card_univ, hN]; omega
    obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [E', E, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hu
    obtain ⟨⟨h1, h2⟩, h3⟩ := hu
    rw [← h1, ← h2, ← h3]
    simp only [homCand, mul_assoc]; group
  refine ⟨MonoidHom.mk' f hmul, ?_⟩
  simp only [MonoidHom.mk'_apply]
  have row : ∀ x, f x ≠ ψ x →
      N ≤ 2 * ∑ y : G, if ψ (x * y) ≠ ψ x * ψ y then 1 else 0 := by
    intro x hx
    have : N ≤ (E x).card + ∑ y : G, if ψ (x * y) ≠ ψ x * ψ y then 1 else 0 := by
      simp only [E, card_filter, ← sum_add_distrib]
      calc N = ∑ _y : G, 1 := by simp [hN]
        _ ≤ _ := sum_le_sum fun y _ => by
          by_cases hy : ψ (x * y) = ψ x * ψ y
          · have : homCand ψ x y ≠ f x := by
              simp only [homCand, hy, mul_inv_cancel_right]; exact hx.symm
            simp [this]
          · simp [hy]
    have := hE6 x
    omega
  calc N * (univ.filter fun x => f x ≠ ψ x).card
      = ∑ x : G, if f x ≠ ψ x then N else 0 := by
        rw [← sum_filter]; simp [mul_comm]
    _ ≤ ∑ x : G, 2 * ∑ y : G, if ψ (x * y) ≠ ψ x * ψ y then 1 else 0 := by
        refine sum_le_sum fun x _ => ?_
        split_ifs with hx
        · exact row x hx
        · exact Nat.zero_le _
    _ = _ := by rw [← mul_sum, homDefect_eq_sum]

/-- The dichotomy of Tang–Zhang (arXiv:2308.09982v5, Proposition 3.1) in the form used in the proof: either more
than a `1/2000` fraction of pairs are bad, or `ψ` agrees with a homomorphism on more than
`0.977` of `G`. -/
theorem almostHom_dichotomy (ψ : G → H) :
    Fintype.card G ^ 2 < 2000 * homDefect ψ ∨
      ∃ (f : G →* H) (S : Finset G), 977 * Fintype.card G < 1000 * S.card ∧ ∀ x ∈ S, ψ x = f x := by
  by_cases h : Fintype.card G ^ 2 < 2000 * homDefect ψ
  · exact Or.inl h
  right
  push Not at h
  rw [sq] at h
  obtain ⟨f, hf⟩ := exists_monoidHom_of_homDefect ψ (by omega)
  refine ⟨f, univ.filter fun x => f x = ψ x, ?_, fun x hx => (mem_filter.1 hx).2.symm⟩
  have hc := card_filter_add_card_filter_not (s := (univ : Finset G)) (fun x => f x = ψ x)
  rw [card_univ] at hc
  have hNpos : 0 < Fintype.card G := Fintype.card_pos
  have : 1000 * (univ.filter fun x => ¬ f x = ψ x).card ≤ Fintype.card G := by
    apply Nat.le_of_mul_le_mul_left _ hNpos
    calc Fintype.card G * (1000 * (univ.filter fun x => ¬ f x = ψ x).card)
        = 1000 * (Fintype.card G * (univ.filter fun x => f x ≠ ψ x).card) := by ring
      _ ≤ 1000 * (2 * homDefect ψ) := Nat.mul_le_mul_left _ hf
      _ ≤ _ := by omega
  omega

end Calculus
