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

public import OddDegreeKernel.Sieve.Box
import all OddDegreeKernel.Sieve.Box

/-! The number of points deficient at some prime in `[K, M)`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset Inputs Filter

noncomputable section

/-- Points of the grid whose polynomial is deficient at a prime in `[K, M)` prime to the
steps. -/
theorem exists_mid_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : ℝ) (q₀ : ℕ), 0 ≤ A ∧ ∀ (G : Grid (n - 1)) (f : (ℕ → ℕ) → ℤ[X]) (K M : ℕ) (J : ℝ),
      q₀ < K → 2 ≤ K → 1 ≤ J → J ≤ G.I 0 → (∀ j < n - 1, (1 : ℝ) ≤ G.I j) →
      (∀ v j, j < n - 1 → (f v).coeff (j + 1) = G.val v j) →
      (∀ v, (f v).Monic ∧ (f v).natDegree = n ∧ (f v).coeff 0 = -1) →
      ∀ T ⊆ ibox (n - 1) G.I,
      (∀ v ∈ T, ∃ q d, q.Prime ∧ K ≤ q ∧ q < M ∧ (∀ j < n - 1, IsCoprime (q : ℤ) (G.step j)) ∧
        1 ≤ d ∧ d + d ≤ n ∧ Def q d (f v)) →
      (T.card : ℝ) ≤ A * (∏ j ∈ range (n - 1), (G.I j : ℝ)) * (1 / ((K : ℝ) - 1) + M / J) := by
  classical
  obtain ⟨C, q₀, hC⟩ := exists_deficient_le n
  refine ⟨n * C * 2 ^ n, q₀, by positivity, fun G f K M J hK hK2 hJ hJ0 hI hf hfm T hT hdef => ?_⟩
  set B : ℝ := ∏ j ∈ range (n - 1), (G.I j : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  let P : ℕ → ℕ → (ℕ → ℕ) → Prop := fun q d v => q.Prime ∧
    (∀ j < n - 1, IsCoprime (q : ℤ) (G.step j)) ∧ d + 1 + (d + 1) ≤ n ∧ Def q (d + 1) (f v)
  let U : ℕ → ℕ → Finset (ℕ → ℕ) := fun q d => T.filter (P q d)
  have hsub : T ⊆ (Ico K M).biUnion fun q => (range n).biUnion (U q) := fun v hv => by
    obtain ⟨q, d, hq, h1, h2, hc, hd, hdn, hD⟩ := hdef v hv
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact mem_biUnion.2 ⟨q, mem_Ico.2 ⟨h1, h2⟩, mem_biUnion.2 ⟨d, mem_range.2 (by omega),
      mem_filter.2 ⟨hv, hq, hc, hdn, hD⟩⟩⟩
  have hU : ∀ q ∈ Ico K M, ∀ d ∈ range n,
      ((U q d).card : ℝ) ≤ C * B * (2 ^ n * (1 / (q : ℝ) ^ 2 + 1 / J)) := fun q hq d _ => by
    have hqK := (mem_Ico.1 hq).1
    rcases (U q d).eq_empty_or_nonempty with he | ⟨v₀, hv₀⟩
    · rw [he, card_empty, Nat.cast_zero]; positivity
    obtain ⟨-, hqp, hc, hdn, -⟩ := mem_filter.1 hv₀
    have hdm : d + 1 ≤ n - 1 := by omega
    have hcop : ∀ j < n - 1, IsCoprime ((q ^ 2 : ℕ) : ℤ) (G.step j) := fun j hj => by
      push_cast; exact (hc j hj).pow_left
    have hcount := G.card_le_classes (C := C) (d := d + 1) hcop hdm (U q d)
      ((filter_subset _ _).trans hT) fun W hW hhi => by
        have hP : ∀ v ∈ W, P q d v := fun v hv => (mem_filter.1 (hW hv)).2
        obtain ⟨κ, hκ, hκ'⟩ := hC q hqp (by omega) (d + 1) (by omega) hdn (W.image f)
          (fun g hg => by
            obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
            exact ⟨(hfm v).2.1, (hfm v).2.2, (hP v hv).2.2.2⟩) fun g hg g' hg' i hi => by
            obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
            obtain ⟨w, hw, rfl⟩ := mem_image.1 hg'
            obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            rcases lt_trichotomy (i + 1) n with h | h | h
            · rw [hf v i (by omega), hf w i (by omega)]
              exact G.dep v w i (by omega) fun l a b => hhi v hv w hw l (by omega) b
            · have a := (hfm v).1.coeff_natDegree
              have b := (hfm w).1.coeff_natDegree
              rw [(hfm v).2.1] at a; rw [(hfm w).2.1] at b
              rw [h, a, b]
            · rw [coeff_eq_zero_of_natDegree_lt (by rwa [(hfm v).2.1]),
                coeff_eq_zero_of_natDegree_lt (by rwa [(hfm w).2.1])]
        refine ⟨fun v => κ (f v), fun v hv => hκ _ (mem_image_of_mem f hv),
          fun v hv w hw e j hj => ?_⟩
        rw [← hf v j (by omega), ← hf w j (by omega)]
        push_cast
        exact hκ' _ (mem_image_of_mem f hw) _ (mem_image_of_mem f hv) e.symm _
    have hreal := G.count_le (M := q ^ 2) (C := C) (Nat.one_le_pow _ _ hqp.pos) hJ hdm hJ0 fun j hj => hI j (by omega)
    refine (Nat.cast_le.2 hcount).trans (hreal.trans ?_)
    push_cast
    have : (2 : ℝ) ^ d ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
    gcongr
  have hsum : (T.card : ℝ) ≤ ∑ q ∈ Ico K M, ∑ d ∈ range n, ((U q d).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun q _ => card_biUnion_le))
  calc (T.card : ℝ) ≤ _ := hsum
    _ ≤ ∑ q ∈ Ico K M, ∑ _d ∈ range n, C * B * (2 ^ n * (1 / (q : ℝ) ^ 2 + 1 / J)) :=
        sum_le_sum fun q hq => sum_le_sum (hU q hq)
    _ = n * C * 2 ^ n * B * (∑ q ∈ Ico K M, (1 : ℝ) / (q : ℝ) ^ 2 + (Ico K M).card / J) := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        rw [mul_add, mul_sum, show (n : ℝ) * C * 2 ^ n * B * ((Ico K M).card / J) =
          ∑ _q ∈ Ico K M, (n : ℝ) * C * 2 ^ n * B * (1 / J) by rw [sum_const, nsmul_eq_mul]; ring,
          ← sum_add_distrib]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ _ := by
        gcongr
        · exact sum_inv_sq_le hK2 M
        · rw [Nat.card_Ico]; exact Nat.sub_le _ _

end

end CountPart.Sv
