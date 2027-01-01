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
public import CubicKernel.Sieve.Mid

@[expose] public section

/-! # The box of parameters and the middle range -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

/-- The first point of the progression `x₀ + d ℤ` at or after `y`. -/
theorem exists_start (x₀ : ℝ) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    ∃ k : ℤ, y ≤ x₀ + d * k ∧ x₀ + d * k < y + d := by
  refine ⟨⌈(y - x₀) / d⌉, ?_, ?_⟩
  · have := (div_le_iff₀ hd).1 (Int.le_ceil ((y - x₀) / d)); linarith
  · have := Int.ceil_lt_add_one ((y - x₀) / d)
    have := mul_lt_mul_of_pos_left this hd
    rw [mul_add, mul_div_cancel₀ _ hd.ne'] at this; linarith

/-- A rectangle of indices inside the region. -/
theorem exists_box {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (P₀ Q₀ : ℤ) {X : ℝ}
    (hX : 1000 * ((N : ℝ) ^ 3 * m) ≤ X) :
    ∃ (k l : ℤ) (I J : ℕ),
      X / (128 * ((N : ℝ) ^ 2 * m)) ≤ I ∧ X ^ 2 / (128 * ((N : ℝ) ^ 3 * m)) ≤ J ∧
      (I : ℝ) ≤ X ∧
      ∀ i < I, ∀ j < J, InRegion X (fB N (P₀ + m * (k + i)))
        (fC N (P₀ + m * (k + i)) (Q₀ + m * (l + j))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set d₁ : ℝ := (N : ℝ) ^ 2 * m with hd₁
  set d₂ : ℝ := (N : ℝ) ^ 3 * m with hd₂
  have d1 : 1 ≤ d₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) hm1
  have d12 : d₁ ≤ d₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 (by norm_num))
    (by linarith)
  have d10 : 0 < d₁ := by linarith
  have d20 : 0 < d₂ := by linarith
  have hX1 : 1000 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXX : X ≤ X ^ 2 := by nlinarith
  obtain ⟨k, k1, k2⟩ := exists_start (-3 + (N : ℝ) ^ 2 * P₀) d10 (4 * X)
  obtain ⟨l, l1, l2⟩ := exists_start ((N : ℝ) ^ 3 * Q₀) d20 (3 * X ^ 2 + 4 * X)
  have fl : ∀ {Y d : ℝ}, 0 < d → 256 * d ≤ Y →
      Y / (128 * d) ≤ ⌊Y / (64 * d)⌋₊ ∧ d * ⌊Y / (64 * d)⌋₊ ≤ Y / 64 := fun {Y d} hd hY => by
    have h4 : 4 ≤ Y / (64 * d) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have a := Nat.lt_floor_add_one (Y / (64 * d))
    have b := Nat.floor_le (show 0 ≤ Y / (64 * d) by linarith)
    constructor
    · rw [show Y / (128 * d) = Y / (64 * d) / 2 by ring]; linarith
    · rw [le_div_iff₀ (by positivity)] at b; linarith
  obtain ⟨I1, I2⟩ := fl d10 (show 256 * d₁ ≤ X by linarith)
  obtain ⟨J1, J2⟩ := fl d20 (show 256 * d₂ ≤ X ^ 2 by linarith)
  refine ⟨k, l, _, _, I1, J1, ?_, fun i hi j hj => ?_⟩
  · nlinarith [Nat.cast_nonneg (α := ℝ) ⌊X / (64 * d₁)⌋₊]
  have hi' : (i : ℝ) ≤ ⌊X / (64 * d₁)⌋₊ := by exact_mod_cast hi.le
  have hj' : (j : ℝ) ≤ ⌊X ^ 2 / (64 * d₂)⌋₊ := by exact_mod_cast hj.le
  have e1 : ((fB N (P₀ + m * (k + i)) : ℤ) : ℝ) = -3 + (N : ℝ) ^ 2 * P₀ + d₁ * k + d₁ * i := by
    simp only [fB, hd₁]; push_cast; ring
  have e2 : ((fC N (P₀ + m * (k + i)) (Q₀ + m * (l + j)) : ℤ) : ℝ) =
      (N : ℝ) ^ 3 * Q₀ + d₂ * l + d₂ * j - ((fB N (P₀ + m * (k + i)) : ℤ) : ℝ) := by
    simp only [fB, fC, hd₂]; push_cast; ring
  rw [e2, e1]
  have a1 : 0 ≤ d₁ * i := by positivity
  have a2 : d₁ * i ≤ X / 64 := (mul_le_mul_of_nonneg_left hi' d10.le).trans I2
  have b1 : 0 ≤ d₂ * j := by positivity
  have b2 : d₂ * j ≤ X ^ 2 / 64 := (mul_le_mul_of_nonneg_left hj' d20.le).trans J2
  unfold InRegion
  rw [abs_le, abs_le]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The number of index pairs deficient at some prime in `[K, M)`. -/
theorem card_mid_le {K M I J : ℕ} (hK : 3 ≤ K) {d : ℤ} (b c₀ : ℕ → ℤ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ range I ×ˢ range J)
    (hdef : ∀ ij ∈ T, ∃ p : ℕ, p.Prime ∧ K ≤ p ∧ p < M ∧ ¬ (p : ℤ) ∣ d ∧
      Def p (b ij.1) (c₀ ij.1 + d * ij.2) (-1)) :
    (T.card : ℝ) ≤ 3 * I * J / ((K : ℝ) - 1) + 3 * I * M := by
  classical
  let A : ℕ → ℕ → Finset ℕ := fun p i => (range J).filter fun j =>
    p.Prime ∧ ¬ (p : ℤ) ∣ d ∧ Def p (b i) (c₀ i + d * j) (-1)
  let U : ℕ → Finset (ℕ × ℕ) := fun p => (range I).biUnion fun i => (A p i).image (i, ·)
  have hsub : T ⊆ (Ico K M).biUnion U := fun ij hij => by
    obtain ⟨p, hp, h1, h2, hd, hdef⟩ := hdef ij hij
    obtain ⟨hi, hj⟩ := mem_product.1 (hT hij)
    exact mem_biUnion.2 ⟨p, mem_Ico.2 ⟨h1, h2⟩, mem_biUnion.2 ⟨ij.1, hi,
      mem_image.2 ⟨ij.2, mem_filter.2 ⟨hj, hp, hd, hdef⟩, rfl⟩⟩⟩
  have hU : ∀ p ∈ Ico K M, ((U p).card : ℝ) ≤ 3 * I * J * (1 / (p : ℝ) ^ 2) + 3 * I :=
    fun p hp => by
      have hpK := (mem_Ico.1 hp).1
      have : (U p).card ≤ I * (3 * (J / p ^ 2 + 1)) := by
        refine card_biUnion_le.trans ?_
        have := sum_le_card_nsmul (range I) (fun i => ((A p i).image (i, ·)).card)
          (3 * (J / p ^ 2 + 1)) fun i _ => card_image_le.trans ?_
        · simpa using this
        by_cases h : p.Prime ∧ ¬ (p : ℤ) ∣ d
        · exact card_def_le h.1 (hK.trans hpK) h.2 (b i) (c₀ i) J _ (filter_subset _ _)
            fun j hj => (mem_filter.1 hj).2.2.2
        · rw [show A p i = ∅ from filter_eq_empty_iff.2 fun j _ hj => h ⟨hj.1, hj.2.1⟩]; simp
      have h' : ((U p).card : ℝ) ≤ I * (3 * (((J / p ^ 2 : ℕ) : ℝ) + 1)) := by exact_mod_cast this
      have hdiv : ((J / p ^ 2 : ℕ) : ℝ) ≤ J / (p : ℝ) ^ 2 := by
        exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := J) (n := p ^ 2))
      have := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 3 * I by positivity)
      calc _ ≤ _ := h'
        _ = 3 * I * ((J / p ^ 2 : ℕ) : ℝ) + 3 * I := by ring
        _ ≤ 3 * I * (J / (p : ℝ) ^ 2) + 3 * I := by linarith
        _ = _ := by ring
  calc (T.card : ℝ) ≤ ∑ p ∈ Ico K M, ((U p).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ p ∈ Ico K M, (3 * I * J * (1 / (p : ℝ) ^ 2) + 3 * I) := sum_le_sum hU
    _ = 3 * I * J * ∑ p ∈ Ico K M, (1 / (p : ℝ) ^ 2) + ((Ico K M).card : ℝ) * (3 * I) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ 3 * I * J * (1 / ((K : ℝ) - 1)) + (M : ℝ) * (3 * I) := by
        gcongr
        · exact sum_inv_sq_le (by omega) M
        · rw [Nat.card_Ico]; exact Nat.sub_le _ _
    _ = _ := by ring

end

end CubicKernel.Arith.Sv
