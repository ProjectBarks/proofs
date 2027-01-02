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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# A discrete subgroup of rank at least two has more than two classes modulo `2`
-/

namespace GapTheory.QF.Squares

variable {ι : Type}

/-- Iterated halving along a functional that vanishes at `t` is impossible. -/
theorem false_of_halving (L : AddSubgroup (ι → ℝ))
    (hfin : ∀ C : ℝ, {l ∈ L | ∀ i, |l i| ≤ C}.Finite) {t : ι → ℝ}
    (hcov : ∀ l ∈ L, ∃ l' ∈ L, l = l' + l' ∨ l + t = l' + l')
    (μ : (ι → ℝ) → ℝ) (hadd : ∀ x y, μ (x + y) = μ x + μ y) (hμt : μ t = 0)
    {l : ι → ℝ} (hl : l ∈ L) (hμ : μ l ≠ 0) [Finite ι] : False := by
  classical
  have := Fintype.ofFinite ι
  set C : ℝ := ∑ i, (|l i| + |t i|) with hC
  have hle : ∀ i, |l i| + |t i| ≤ C := fun i =>
    Finset.single_le_sum (f := fun i => |l i| + |t i|) (fun _ _ => by positivity) (Finset.mem_univ i)
  let B : Set (ι → ℝ) := {l ∈ L | ∀ i, |l i| ≤ C}
  have step : ∀ x ∈ B, ∃ y ∈ B, μ x = 2 * μ y := by
    rintro x ⟨hx, hxC⟩
    obtain ⟨y, hy, h⟩ := hcov x hx
    refine ⟨y, ⟨hy, fun i => ?_⟩, ?_⟩
    · have h1 := abs_le.1 (hxC i)
      have h2 := abs_le.1 ((le_add_of_nonneg_left (abs_nonneg (l i))).trans (hle i))
      rw [abs_le]
      rcases h with h | h
      · have := congrFun h i; simp only [Pi.add_apply] at this; constructor <;> linarith
      · have := congrFun h i; simp only [Pi.add_apply] at this; constructor <;> linarith
    · rcases h with h | h
      · rw [h, hadd]; ring
      · have := congrArg μ h; rw [hadd, hadd, hμt] at this; linarith
  have seq : ∀ n : ℕ, ∃ y ∈ B, μ l = 2 ^ n * μ y := by
    intro n
    induction n with
    | zero => exact ⟨l, ⟨hl, fun i => (le_add_of_nonneg_right (abs_nonneg _)).trans (hle i)⟩, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, e⟩ := ih
      obtain ⟨z, hz, e'⟩ := step y hy
      exact ⟨z, hz, by rw [e, e']; ring⟩
  choose f hf hfe using seq
  have inj : Function.Injective f := by
    intro m n h
    have h1 := hfe m
    rw [h] at h1
    have hne : μ (f n) ≠ 0 := fun e => hμ (by rw [h1, e, mul_zero])
    have := mul_right_cancel₀ hne (h1.symm.trans (hfe n))
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast this)
  exact Set.infinite_of_injective_forall_mem inj hf (hfin C)

/-- In a discrete subgroup of `ι → ℝ` containing two independent vectors, some element lies
outside `2L ∪ (-t + 2L)`. -/
theorem exists_outside [Finite ι] (L : AddSubgroup (ι → ℝ))
    (hfin : ∀ C : ℝ, {l ∈ L | ∀ i, |l i| ≤ C}.Finite) {a b : ι → ℝ} (ha : a ∈ L) (hb : b ∈ L)
    {i j : ι} (hab : a i * b j ≠ a j * b i) (t : ι → ℝ) :
    ∃ l ∈ L, ∀ l' ∈ L, l ≠ l' + l' ∧ l + t ≠ l' + l' := by
  by_contra! H
  have hcov : ∀ l ∈ L, ∃ l' ∈ L, l = l' + l' ∨ l + t = l' + l' := by
    intro l hl
    obtain ⟨l', hl', h⟩ := H l hl
    exact ⟨l', hl', or_iff_not_imp_left.2 h⟩
  by_cases ht : t i = 0 ∧ t j = 0
  · have : a i ≠ 0 ∨ a j ≠ 0 := by
      by_contra! h; exact hab (by rw [h.1, h.2]; ring)
    rcases this with h | h
    · exact false_of_halving L hfin hcov (fun x => x i) (fun _ _ => rfl) ht.1 ha h
    · exact false_of_halving L hfin hcov (fun x => x j) (fun _ _ => rfl) ht.2 ha h
  · let μ : (ι → ℝ) → ℝ := fun x => t i * x j - t j * x i
    have hadd : ∀ x y, μ (x + y) = μ x + μ y := fun x y => by simp only [μ, Pi.add_apply]; ring
    have hμt : μ t = 0 := by simp only [μ]; ring
    by_cases h1 : μ a = 0
    · by_cases h2 : μ b = 0
      · simp only [μ] at h1 h2
        apply hab
        have e1 : t i * (a i * b j - a j * b i) = 0 := by linear_combination a i * h2 - b i * h1
        have e2 : t j * (a i * b j - a j * b i) = 0 := by linear_combination a j * h2 - b j * h1
        rw [not_and_or] at ht
        rcases ht with ht | ht
        · exact sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left ht)
        · exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left ht)
      · exact false_of_halving L hfin hcov μ hadd hμt hb h2
    · exact false_of_halving L hfin hcov μ hadd hμt ha h1

end GapTheory.QF.Squares
