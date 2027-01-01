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

public import FunctionFieldKernel.Crit.Words.Displace

/-!
# Combinatorics of the equal-order tests

The ingredients of the tests in the last two paragraphs of Section 10: the probability
`ρ₀ < 1` that two uniform elements have equal order, disjoint pairs `(i, σ i)` for a
permutation, the size of the equal-order event, and functions with zero sum on cosets.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

open Finset

section Order

variable (Φ : Type*) [Group Φ] [Fintype Φ]

/-- The number of ordered pairs of elements of equal order. -/
noncomputable def equalOrderPairs : ℕ :=
  (univ.filter fun p : Φ × Φ => orderOf p.1 = orderOf p.2).card

/-- `ρ₀`: the probability that two uniform elements of `Φ` have equal order. -/
noncomputable def rho0 : ℝ := equalOrderPairs Φ / (Fintype.card Φ : ℝ) ^ 2

theorem rho0_pos : 0 < rho0 Φ := by
  unfold rho0
  have : 0 < equalOrderPairs Φ := card_pos.2 ⟨(1, 1), by simp⟩
  have : (0 : ℝ) < Fintype.card Φ := by exact_mod_cast Fintype.card_pos
  positivity

theorem rho0_lt_one [Nontrivial Φ] : rho0 Φ < 1 := by
  obtain ⟨a, ha⟩ := exists_ne (1 : Φ)
  have hlt : equalOrderPairs Φ < Fintype.card Φ ^ 2 := by
    rw [sq, ← Fintype.card_prod, ← card_univ]
    refine card_lt_card (filter_ssubset.2 ⟨(a, 1), mem_univ _, ?_⟩)
    simpa using ha
  unfold rho0
  rw [div_lt_one (by positivity)]
  exact_mod_cast hlt

theorem sum_equalOrder :
    ∑ p : Φ × Φ, (if orderOf p.1 = orderOf p.2 then (1 : ℝ) else 0) = equalOrderPairs Φ := by
  rw [sum_boole]; rfl

variable {Φ} {K : Type*} [Fintype K] [DecidableEq K]

/-- The equal-order event on `K` pairs of coordinates. -/
def EqualOrder (x : K × Bool → Φ) : Prop := ∀ t, orderOf (x (t, false)) = orderOf (x (t, true))

/-- Regrouping a tuple indexed by pairs. -/
def pairEquiv : (K × Bool → Φ) ≃ (K → Φ × Φ) where
  toFun x t := (x (t, false), x (t, true))
  invFun y p := if p.2 then (y p.1).2 else (y p.1).1
  left_inv x := by funext ⟨t, b⟩; cases b <;> rfl
  right_inv y := rfl

/-- Exactly a proportion `ρ₀ ^ |K|` of the tuples lie in the equal-order event. -/
theorem sum_equalOrder_pairs [DecidablePred (EqualOrder (Φ := Φ) (K := K))] :
    ∑ x : K × Bool → Φ, (if EqualOrder x then (1 : ℝ) else 0) =
      rho0 Φ ^ Fintype.card K * Fintype.card (K × Bool → Φ) := by
  have h1 : ∀ y : K → Φ × Φ, (if EqualOrder (pairEquiv.symm y) then (1 : ℝ) else 0) =
      ∏ t, (if orderOf (y t).1 = orderOf (y t).2 then (1 : ℝ) else 0) := by
    intro y
    rw [prod_boole]
    have : EqualOrder (pairEquiv.symm y) ↔ ∀ t ∈ (univ : Finset K),
        orderOf (y t).1 = orderOf (y t).2 := by simp [EqualOrder, pairEquiv]
    by_cases hy : EqualOrder (pairEquiv.symm y)
    · rw [ite_eq_left hy, ite_eq_left (this.1 hy)]
    · rw [ite_eq_right hy, ite_eq_right (mt this.2 hy)]
  rw [← pairEquiv.symm.sum_comp]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (_ : K) (p : Φ × Φ) =>
    if orderOf p.1 = orderOf p.2 then (1 : ℝ) else 0)]
  simp only [sum_equalOrder, prod_const, card_univ, rho0]
  have hc : (Fintype.card Φ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
  push_cast
  rw [mul_comm (Fintype.card K) 2, pow_mul, ← mul_pow, div_mul_cancel₀ _ (pow_ne_zero _ hc)]

end Order

section Matching

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `P` indexes pairwise disjoint pairs `(i, σ i)` of moved points. -/
def IsMatching (σ : Equiv.Perm Y) (P : Finset Y) : Prop := ∀ i ∈ P, σ i ≠ i ∧ σ i ∉ P

/-- A permutation moving `m` points has at least `m / 3` disjoint pairs `(i, σ i)`. -/
theorem exists_matching (σ : Equiv.Perm Y) :
    ∃ P : Finset Y, IsMatching σ P ∧ (univ.filter fun i => σ i ≠ i).card ≤ 3 * P.card := by
  classical
  obtain ⟨P, hP, hmax⟩ := exists_max_image (univ.filter (IsMatching σ)) card
    ⟨∅, by simp [IsMatching]⟩
  rw [mem_filter] at hP
  have hP := hP.2
  refine ⟨P, hP, ?_⟩
  have hsub : (univ.filter fun i => σ i ≠ i) ⊆ P ∪ P.image σ ∪ P.image σ.symm := by
    intro j hj
    rw [mem_filter] at hj
    by_contra hno
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hno
    obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hno
    have hins : IsMatching σ (insert j P) := by
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · refine ⟨hj.2, ?_⟩
        rw [mem_insert, not_or]
        exact ⟨hj.2, fun h => hj3 _ h (σ.symm_apply_apply i)⟩
      · refine ⟨(hP i hi).1, ?_⟩
        rw [mem_insert, not_or]
        exact ⟨hj2 i hi, (hP i hi).2⟩
    have := hmax _ (mem_filter.2 ⟨mem_univ _, hins⟩)
    rw [card_insert_of_notMem hj1] at this
    omega
  have h1 := card_le_card hsub
  have h2 := card_union_le (P ∪ P.image σ) (P.image σ.symm)
  have h3 := card_union_le P (P.image σ)
  have h4 : (P.image σ).card ≤ P.card := card_image_le
  have h5 : (P.image σ.symm).card ≤ P.card := card_image_le
  omega

/-- If `σ` moves at least half of the `n` points and `6k ≤ n`, there are
exactly `k` disjoint pairs `(i, σ i)`. -/
theorem exists_matching_card (σ : Equiv.Perm Y) {k : ℕ}
    (hσ : Fintype.card Y ≤ 2 * (univ.filter fun i => σ i ≠ i).card)
    (hk : 6 * k ≤ Fintype.card Y) : ∃ P : Finset Y, IsMatching σ P ∧ P.card = k := by
  obtain ⟨P, hP, hc⟩ := exists_matching σ
  obtain ⟨Q, hQ, rfl⟩ := exists_subset_card_eq (show k ≤ P.card by omega)
  exact ⟨Q, fun i hi => ⟨(hP i (hQ hi)).1, fun h => (hP i (hQ hi)).2 (hQ h)⟩, rfl⟩

/-- The embedding of the chosen pairs into `Y`. -/
def matchingEmb {σ : Equiv.Perm Y} {P : Finset Y} (hP : IsMatching σ P) : P × Bool ↪ Y where
  toFun p := if p.2 then σ p.1 else p.1
  inj' := by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · subst h; rfl
    · subst h; exact absurd hi (hP j hj).2
    · subst h; exact absurd hj (hP i hi).2
    · obtain rfl := σ.injective h; rfl

omit [Fintype Y] [DecidableEq Y] in
/-- An element fixed by an automorphism that moves coordinate `i` to `σ i` has equal orders
at `i` and `σ i`. -/
theorem orderOf_eq_of_fixed {Φ : Type*} [Group Φ] (σ : Equiv.Perm Y) (α : Y → MulAut Φ)
    {x : Y → Φ} (hx : ∀ i, α i (x i) = x (σ i)) (i : Y) : orderOf (x i) = orderOf (x (σ i)) := by
  rw [← hx i, MulEquiv.orderOf_eq]

omit [Fintype Y] [DecidableEq Y] in
theorem equalOrder_of_fixed {Φ : Type*} [Group Φ] {σ : Equiv.Perm Y} {P : Finset Y}
    (hP : IsMatching σ P) (α : Y → MulAut Φ) {x : Y → Φ} (hx : ∀ i, α i (x i) = x (σ i)) :
    EqualOrder fun p => x (matchingEmb hP p) :=
  fun t => orderOf_eq_of_fixed σ α hx t

end Matching

section Coset

variable {B H : Type*} [Group B] [Fintype B] [Group H] {A : Type*} [AddCommGroup A]

/-- `φ` sums to zero over every coset `x f(B)`. -/
def CosetZero (f : B →* H) (φ : H → A) : Prop := ∀ x, ∑ b, φ (x * f b) = 0

theorem CosetZero.add {f : B →* H} {φ ψ : H → A} (h1 : CosetZero f φ) (h2 : CosetZero f ψ) :
    CosetZero f (φ + ψ) := fun x => by simp [sum_add_distrib, h1 x, h2 x]

theorem CosetZero.left {f : B →* H} {φ : H → A} (h : CosetZero f φ) (g : H) :
    CosetZero f fun x => φ (g * x) := fun x => by simpa [mul_assoc] using h (g * x)

/-- Zero sums on cosets of a normal subgroup survive right translation. -/
theorem CosetZero.right {f : B →* H} {φ : H → A} (h : CosetZero f φ) (g : H)
    (e : B ≃ B) (he : ∀ b, f b * g = g * f (e b)) : CosetZero f fun x => φ (x * g) := by
  intro x
  simp only [mul_assoc, he]
  simp only [← mul_assoc]
  rw [e.sum_comp fun b => φ (x * g * f b)]
  exact h _

/-- A function with zero coset sums that is invariant under `B` vanishes. -/
theorem CosetZero.eq_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Module 𝕜 A] {f : B →* H}
    {φ : H → A} (h : CosetZero f φ) (hinv : ∀ b x, φ (x * f b) = φ x) : φ = 0 := by
  funext x
  have := h x
  simp only [hinv, sum_const, card_univ] at this
  rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_eq_zero] at this
  exact this.resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-- The same for invariance under left translation, when `f(B)` is normalized. -/
theorem CosetZero.eq_zero_left {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Module 𝕜 A] {f : B →* H}
    {φ : H → A} (h : CosetZero f φ) (hnorm : ∀ x b, ∃ c, x * f b = f c * x)
    (hinv : ∀ b x, φ (f b * x) = φ x) : φ = 0 :=
  h.eq_zero (𝕜 := 𝕜) fun b x => by obtain ⟨c, hc⟩ := hnorm x b; rw [hc, hinv]

end Coset

section Normal

variable {Φ J : Type*} [Group Φ]

theorem mul_conj_eq (α : MulAut Φ) (a : Φ) : α * MulAut.conj a = MulAut.conj (α a) * α := by
  ext x
  simp

theorem inner_injective [IsSimpleGroup Φ] (hΦ : ∃ a b : Φ, a * b ≠ b * a) :
    Function.Injective (inner : (J → Φ) →* (J → MulAut Φ)) :=
  fun _ _ h => funext fun i => conj_injective hΦ (congrFun h i)

theorem mul_inner_eq (α : J → MulAut Φ) (b : J → Φ) :
    α * inner b = inner (fun i => α i (b i)) * α :=
  funext fun i => mul_conj_eq (α i) (b i)

/-- `Φ^J` is normal in `Aut(Φ)^J`. -/
theorem inner_range_normal : (inner : (J → Φ) →* (J → MulAut Φ)).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨b, rfl⟩ α
  exact ⟨fun i => α i (b i), by rw [mul_inner_eq, mul_inv_cancel_right]⟩

end Normal

end Crit.Words
