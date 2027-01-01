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

public import CubicKernel.Base
public import CubicKernel.BadBound.Point

@[expose] public section

/-! # Counting members through their translates -/

set_option linter.all false

namespace CubicKernel.Forms.B

open Matrix CubicKernel.Layers Finset
open CubicKernel.Core.BB hiding pb qf
open CubicKernel.Forms.Cusp (InCusp card_cusp_le)

noncomputable section

variable {α : Type}

/-- Counting with several distinct representatives per element. -/
theorem count_mult {β ι : Type} (S : Finset α) (I : Finset ι) (g : α → ι → β)
    (hinj : ∀ s ∈ S, ∀ i ∈ I, ∀ s' ∈ S, ∀ i' ∈ I, g s i = g s' i' → s = s' ∧ i = i')
    {M : ℝ} (hM : ∀ T : Finset β, (∀ t ∈ T, ∃ s ∈ S, ∃ i ∈ I, g s i = t) → (T.card : ℝ) ≤ M) :
    (I.card : ℝ) * S.card ≤ M := by
  classical
  have hc : ((S ×ˢ I).image fun p => g p.1 p.2).card = (S ×ˢ I).card := by
    refine card_image_of_injOn ?_
    rintro ⟨s, i⟩ h ⟨s', i'⟩ h' e
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 h)
    obtain ⟨h3, h4⟩ := mem_product.1 (mem_coe.1 h')
    obtain ⟨rfl, rfl⟩ := hinj s h1 i h2 s' h3 i' h4 e
    rfl
  have := hM ((S ×ˢ I).image fun p => g p.1 p.2) fun t ht => by
    obtain ⟨⟨s, i⟩, h, rfl⟩ := mem_image.1 ht
    exact ⟨s, (mem_product.1 h).1, i, (mem_product.1 h).2, rfl⟩
  rw [hc, card_product] at this
  push_cast at this; linarith

theorem sum_half_le (T : Finset ℕ) (K : ℕ) (h : ∀ k ∈ T, K ≤ k) :
    ∑ k ∈ T, (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2) ^ K := by
  set n := T.sup id + 1
  have hsub : T ⊆ Ico K (K + n) := fun k hk => mem_Ico.2 ⟨h k hk, by
    have : k ≤ T.sup id := le_sup (f := id) hk
    omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, pow_add, ← mul_sum]
  have := sum_geometric_two_le n
  nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) K]

/-- Summing over dyadic cells. -/
theorem card_le_dyadic (S : Finset α) (key : α → ℕ) (K : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ s ∈ S, K ≤ key s)
    (h : ∀ k, K ≤ k → (2 : ℝ) ^ k * (S.filter fun s => key s = k).card ≤ M) :
    (S.card : ℝ) ≤ 2 * M / 2 ^ K := by
  have hT : ∀ k ∈ S.image key, K ≤ k := fun k hk => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hk; exact hK s hs
  refine (Cusp.card_le_fiber S key (fun k => M * (1 / 2) ^ k) fun k hk => ?_).trans ?_
  · rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h k (hT k hk)
  · rw [← mul_sum]
    calc _ ≤ M * (2 * (1 / 2) ^ K) := mul_le_mul_of_nonneg_left (sum_half_le _ K hT) hM
      _ = _ := by rw [one_div, inv_pow]; ring

/-- The count in the cusp on one side. -/
theorem card_side_le {Y M : ℝ} (hM : 0 ≤ M) {K : ℕ} (hK : K ≠ 0)
    (hc : ∀ k, ∀ T : Finset (Mat3 ℤ), (∀ m ∈ T, InCusp 1 Y (2 ^ k) m) → (T.card : ℝ) ≤ M)
    (S : Finset α) (f : α → ℤ → ℤ) (hf : ∀ s ∈ S, ∀ s' ∈ S, (∀ x, f s x = f s' x) → s = s')
    (P : ∀ s, Side Y (f s)) (hP : ∀ s ∈ S, K ≤ (P s).k) : (S.card : ℝ) ≤ 2 * M / 2 ^ K := by
  refine card_le_dyadic S (fun s => (P s).k) K hM hP fun k hk => ?_
  have hk0 : k ≠ 0 := by omega
  have mem : ∀ s ∈ S.filter fun s => (P s).k = k, ∀ i ∈ range (2 ^ k), s ∈ S ∧ i < 2 ^ (P s).k :=
    fun s hs i hi => by
      obtain ⟨h1, rfl⟩ := mem_filter.1 hs; exact ⟨h1, mem_range.1 hi⟩
  have := count_mult (S.filter fun s => (P s).k = k) (range (2 ^ k)) (fun s => (P s).M)
    (fun s hs i hi s' hs' i' hi' e => by
      obtain ⟨a1, a2⟩ := mem s hs i hi
      obtain ⟨b1, b2⟩ := mem s' hs' i' hi'
      have c1 : (P s).k ≠ 0 := by rw [(mem_filter.1 hs).2]; exact hk0
      have c2 : (P s').k ≠ 0 := by rw [(mem_filter.1 hs').2]; exact hk0
      obtain rfl := hf s a1 s' b1 fun x => by
        rw [← (P s).pen c1 i a2, ← (P s').pen c2 i' b2]; exact congrArg (pen J · x) e
      exact ⟨rfl, (P s).inj i a2 i' b2 e⟩)
    (fun T hT => hc k T fun m hm => by
      obtain ⟨s, hs, i, hi, rfl⟩ := hT m hm
      obtain ⟨-, a2⟩ := mem s hs i hi
      obtain ⟨-, rfl⟩ := mem_filter.1 hs
      exact (P s).cusp hk0 i a2)
  simpa using this

variable {R Y X : ℝ} {Φ : Bool → Bool → GZ → Prop}

/-- The cell of a member. -/
def Pt.key {f : ℤ → ℤ} (p : Pt R Y X Φ f) : (Bool × Bool) × ℕ × ℕ := ((p.a, p.b), p.A.k, p.B.k)

theorem sum_key_le (T : Finset ((Bool × Bool) × ℕ × ℕ)) :
    ∑ c ∈ T, (1 / 2 : ℝ) ^ (c.2.1 + c.2.2) ≤ 16 := by
  set n := T.sup (fun c => c.2.1 + c.2.2) + 1
  have hsub : T ⊆ (univ : Finset (Bool × Bool)) ×ˢ range n ×ˢ range n := fun c hc => by
    have : c.2.1 + c.2.2 ≤ T.sup (fun c => c.2.1 + c.2.2) :=
      le_sup (f := fun c : (Bool × Bool) × ℕ × ℕ => c.2.1 + c.2.2) hc
    simp only [mem_product, mem_univ, mem_range, true_and]; omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have h1 := sum_geometric_two_le n
  have h0 : 0 ≤ ∑ k ∈ range n, (1 / 2 : ℝ) ^ k := by positivity
  have : ∑ c ∈ range n ×ˢ range n, (1 / 2 : ℝ) ^ (c.1 + c.2) =
      (∑ k ∈ range n, (1 / 2 : ℝ) ^ k) * ∑ k ∈ range n, (1 / 2 : ℝ) ^ k := by
    rw [sum_mul_sum, sum_product]; simp [pow_add]
  rw [sum_product]
  simp only [this, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  nlinarith

/-- The count in the main body. -/
theorem card_body_le {K : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ a b, ∀ k < K, ∀ l < K, ∀ T : Finset GZ,
      (∀ γ ∈ T, Φ a b γ ∧ InCell R X (mat (dk l)) (mat (dk k)⁻¹) (zm (mat γ))) →
      (T.card : ℝ) ≤ M)
    (S : Finset α) (f : α → ℤ → ℤ) (hf : ∀ s ∈ S, ∀ s' ∈ S, (∀ x, f s x = f s' x) → s = s')
    (P : ∀ s, Pt R Y X Φ (f s)) (hP : ∀ s ∈ S, (P s).A.k < K ∧ (P s).B.k < K) :
    (S.card : ℝ) ≤ 16 * M := by
  refine (Cusp.card_le_fiber S (fun s => (P s).key)
    (fun c => M * (1 / 2) ^ (c.2.1 + c.2.2)) fun c hcT => ?_).trans ?_
  swap
  · rw [← mul_sum, mul_comm 16]
    exact mul_le_mul_of_nonneg_left (sum_key_le _) hM
  obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hcT
  obtain ⟨k0, l0⟩ := hP s₀ hs₀
  generalize hcd : (P s₀).key = c
  obtain ⟨⟨a, b⟩, k, l⟩ := c
  simp only [Pt.key, Prod.mk.injEq] at hcd
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hcd
  set k := (P s₀).A.k; set l := (P s₀).B.k; set a := (P s₀).a; set b := (P s₀).b
  have mem : ∀ s ∈ S.filter fun s => (P s).key = ((a, b), k, l),
      ∀ i ∈ range (2 ^ k) ×ˢ range (2 ^ l), s ∈ S ∧ (P s).a = a ∧ (P s).b = b ∧
        i.1 < 2 ^ (P s).A.k ∧ i.2 < 2 ^ (P s).B.k := fun s hs i hi => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    simp only [Pt.key, Prod.mk.injEq] at h2
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := h2
    rw [e3, e4]
    obtain ⟨h3, h4⟩ := mem_product.1 hi
    exact ⟨h1, e1, e2, mem_range.1 h3, mem_range.1 h4⟩
  have := count_mult (S.filter fun s => (P s).key = ((a, b), k, l))
    (range (2 ^ k) ×ˢ range (2 ^ l)) (fun s i => (P s).z i.1 i.2)
    (fun s hs i hi s' hs' i' hi' e => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := mem s hs i hi
      obtain ⟨b1, b2, b3, b4, b5⟩ := mem s' hs' i' hi'
      obtain rfl := hf s a1 s' b1 fun x => by
        rw [← (P s).pen _ a4 _ a5, ← (P s').pen _ b4 _ b5, a2, a3, b2, b3]
        exact congrArg (fun γ => pen (std a) (pb (mat γ) (std b)) x) e
      obtain ⟨e1, e2⟩ := (P s).inj _ a4 _ a5 _ b4 _ b5 e
      exact ⟨rfl, Prod.ext e1 e2⟩)
    (fun T hT => hc a b k k0 l l0 T fun γ hγ => by
      obtain ⟨s, hs, i, hi, rfl⟩ := hT γ hγ
      obtain ⟨-, a2, a3, a4, a5⟩ := mem s hs i hi
      have h2 := (mem_filter.1 hs).2
      simp only [Pt.key, Prod.mk.injEq] at h2
      have c1 := (P s).adm _ a4 _ a5
      have c2 := (P s).cell _ a4 _ a5
      rw [a2, a3] at c1; rw [h2.2.1, h2.2.2] at c2
      exact ⟨c1, c2⟩)
  simp only [card_product, card_range] at this
  push_cast at this
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_add, mul_comm]
  exact this

end

end CubicKernel.Forms.B
