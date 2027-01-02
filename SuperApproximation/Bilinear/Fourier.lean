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

public import SuperApproximation.Multiscale.Gowers

/-!
# Fourier analysis on finite abelian groups: covering by sums of differences
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

variable {W : Type*} [AddCommGroup W] [Fintype W]

lemma addChar_sum {ι : Type*} (χ : AddChar W ℂ) (s : Finset ι) (f : ι → W) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma addChar_sub (χ : AddChar W ℂ) (a b : W) : χ (a - b) = χ a * conj (χ b) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

/-- If the nontrivial Fourier coefficients of the family `w` are small, then every element of
`W` is a sum of `C` differences of members of the family. -/
theorem exists_sum_sub_of_fourier {I : Type*} (T : Finset I) (w : I → W) (C : ℕ)
    (h : ∑ χ ∈ univ.erase (0 : AddChar W ℂ), ‖∑ i ∈ T, χ (w i)‖ ^ (2 * C) < (T.card : ℝ) ^ (2 * C))
    (z : W) :
    ∃ a b : Fin C → I, (∀ k, a k ∈ T) ∧ (∀ k, b k ∈ T) ∧ ∑ k, (w (a k) - w (b k)) = z := by
  classical
  by_contra hno
  push Not at hno
  let P := Fintype.piFinset fun _ : Fin C => T ×ˢ T
  let val : (Fin C → I × I) → W := fun p => ∑ k, (w (p k).1 - w (p k).2)
  have hzero : ∑ p ∈ P, ∑ χ : AddChar W ℂ, χ (val p - z) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    rw [AddChar.sum_apply_eq_ite, ite_eq_right]
    rw [sub_eq_zero]
    rw [Fintype.mem_piFinset] at hp
    exact hno _ _ (fun k => (mem_product.1 (hp k)).1) (fun k => (mem_product.1 (hp k)).2)
  have hcoef : ∀ χ : AddChar W ℂ, ∑ p ∈ P, χ (val p - z) =
      χ (-z) * ((∑ i ∈ T, χ (w i)) * conj (∑ i ∈ T, χ (w i))) ^ C := by
    intro χ
    have : ∀ p, χ (val p - z) = χ (-z) * ∏ k, (χ (w (p k).1) * conj (χ (w (p k).2))) := by
      intro p
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm, addChar_sum]
      simp only [addChar_sub]
    simp_rw [this]
    rw [← mul_sum]
    congr 1
    rw [← prod_univ_sum (fun _ : Fin C => T ×ˢ T) (fun _ q => χ (w q.1) * conj (χ (w q.2)))]
    simp only [prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [sum_product, map_sum, sum_mul_sum]
  rw [sum_comm] at hzero
  simp_rw [hcoef] at hzero
  rw [← add_sum_erase _ _ (mem_univ (0 : AddChar W ℂ))] at hzero
  have h0 : ‖(0 : AddChar W ℂ) (-z) * ((∑ i ∈ T, (0 : AddChar W ℂ) (w i)) *
      conj (∑ i ∈ T, (0 : AddChar W ℂ) (w i))) ^ C‖ = (T.card : ℝ) ^ (2 * C) := by
    simp [pow_mul, sq]
  have := eq_neg_of_add_eq_zero_left hzero
  rw [this, norm_neg] at h0
  rw [← h0] at h
  refine absurd h (not_lt.2 ((norm_sum_le _ _).trans (le_of_eq ?_)))
  refine sum_congr rfl fun χ _ => ?_
  rw [norm_mul, AddChar.norm_apply, one_mul, norm_pow, norm_mul, Complex.norm_conj, pow_mul, sq]

lemma natCard_eq_card_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {a // p a} = (univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
/-- The number of characters vanishing on a subgroup `R` is at most the index of `R`. -/
theorem card_addChar_vanish_mul_le (R : AddSubgroup W) :
    (univ.filter fun χ : AddChar W ℂ => ∀ r ∈ R, χ r = 1).card * Nat.card R ≤
      Fintype.card W := by
  have c : Nat.card R = (univ.filter (· ∈ R)).card := natCard_eq_card_filter _
  rw [c]
  have key : ((univ.filter fun χ : AddChar W ℂ => ∀ r ∈ R, χ r = 1).card *
      (univ.filter (· ∈ R)).card : ℂ) = Fintype.card W := by
    calc _ = ∑ χ : AddChar W ℂ, if ∀ r ∈ R, χ r = 1 then ((univ.filter (· ∈ R)).card : ℂ) else 0 := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ = ∑ χ : AddChar W ℂ, ∑ r ∈ univ.filter (· ∈ R), χ r := by
          refine sum_congr rfl fun χ _ => ?_
          split_ifs with hχ
          · rw [sum_congr rfl fun r hr => hχ r (mem_filter.1 hr).2]; simp
          · push Not at hχ
            obtain ⟨r0, hr0, hne⟩ := hχ
            have hs : ∑ r ∈ univ.filter (· ∈ R), χ (r0 + r) = ∑ r ∈ univ.filter (· ∈ R), χ r := by
              refine sum_nbij' (fun r => r0 + r) (fun r => -r0 + r) ?_ ?_ (by simp) (by simp)
                (by simp)
              · intro r hr; simp at hr ⊢; exact add_mem hr0 hr
              · intro r hr; simp at hr ⊢; exact add_mem (neg_mem hr0) hr
            simp_rw [AddChar.map_add_eq_mul, ← mul_sum] at hs
            by_contra hc
            exact hne (mul_right_cancel₀ (Ne.symm hc) (by rw [hs, one_mul]))
      _ = _ := by
          rw [sum_comm]
          simp [AddChar.sum_apply_eq_ite]
  exact le_of_eq (by exact_mod_cast key)

/-- Multiplication by `s` on an abelian group. -/
def mulBy (W : Type*) [AddCommGroup W] (s : ℕ) : W →+ W := nsmulAddMonoidHom s

@[simp] lemma mulBy_apply (s : ℕ) (w : W) : mulBy W s w = s • w := rfl

open Classical in
/-- At most `#(W[s])` characters of `W` are killed by `s`. -/
theorem card_addChar_nsmul_le (s : ℕ) :
    (univ.filter fun χ : AddChar W ℂ => s • χ = 0).card ≤ Nat.card (mulBy W s).ker := by
  have h1 := card_addChar_vanish_mul_le (mulBy W s).range
  have h2 := AddSubgroup.card_ker_mul_card_range (mulBy W s)
  rw [Nat.card_eq_fintype_card (α := W)] at h2
  rw [← h2] at h1
  refine le_trans (card_le_card fun χ hχ => ?_) (Nat.le_of_mul_le_mul_right h1 Nat.card_pos)
  simp only [mem_filter, mem_univ, true_and] at hχ ⊢
  rintro _ ⟨w, rfl⟩
  have := congrArg (fun ψ : AddChar W ℂ => ψ w) hχ
  simpa [AddChar.map_nsmul_eq_pow] using this

end Calculus
