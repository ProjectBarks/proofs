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
# The lower bound

For every `n ≥ 2` some order on the `n × n` pairs is realized in no dimension below `n - 1`
(`lower_bound`). This is Theorem 2 and Proposition 10 of V. H. Almendra-Hernández and
L. Martínez-Sandoval, arXiv:2111.08895v2. The proof uses their cyclic order and replaces their
argument with Helly's theorem by an affine relation and a sum of signs.
-/

@[expose] public section

namespace RankedDistances.Proof.LowerBound

open Finset

/-- No points in dimension `m ≤ n - 2`, `n = k + 2`, have, in every column `j`, the distances going up along the
cyclic order of the rows that starts at row `j`. `i + 1` is the cyclic successor in `Fin (k + 2)`. -/
theorem no_cyclic {k m : ℕ} (hm : m < k + 1) (p q : Fin (k + 2) → EuclideanSpace ℝ (Fin m))
    (h : ∀ i j : Fin (k + 2), i + 1 ≠ j → dist (p i) (q j) < dist (p (i + 1)) (q j)) : False := by
  -- Step 1: an affine relation of the points `q j`.
  obtain ⟨μ, hμ0, hμsum, hμq⟩ : ∃ μ : Fin (k + 2) → ℝ, μ ≠ 0 ∧ ∑ j, μ j = 0 ∧ ∑ j, μ j • q j = 0 := by
    let f : (Fin (k + 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ) :=
      { toFun := fun μ => (∑ j, μ j • q j, ∑ j, μ j)
        map_add' := by
          intro a b
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro c a
          simp [mul_smul, Finset.smul_sum, Finset.mul_sum] }
    have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) < Module.finrank ℝ (Fin (k + 2) → ℝ) := by
      rw [Module.finrank_prod, finrank_euclideanSpace, Module.finrank_self, Module.finrank_fin_fun, Fintype.card_fin]
      omega
    obtain ⟨μ, hμker, hμ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (f.ker_ne_bot_of_finrank_lt hlt)
    have h0 : (∑ j, μ j • q j, ∑ j, μ j) = (0 : EuclideanSpace ℝ (Fin m) × ℝ) := LinearMap.mem_ker.1 hμker
    exact ⟨μ, hμ0, (Prod.ext_iff.1 h0).2, (Prod.ext_iff.1 h0).1⟩
  -- Step 2: the squared distances `D i j`; `∑ j, μ j * D i j` is the same for all rows `i`.
  obtain ⟨D, hD⟩ : ∃ D : Fin (k + 2) → Fin (k + 2) → ℝ, ∀ i j, D i j = dist (p i) (q j) ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  have hK : ∀ i, ∑ j, μ j * D i j = ∑ j, μ j * ‖q j‖ ^ 2 := by
    intro i
    have e : ∀ j, μ j * D i j = μ j * ‖p i‖ ^ 2 - 2 * inner ℝ (p i) (μ j • q j) + μ j * ‖q j‖ ^ 2 := by
      intro j
      rw [hD, dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
      ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hμsum, ← Finset.mul_sum, ← inner_sum, hμq,
      inner_zero_right]
    ring
  have hrow : ∀ i, ∑ j, μ j * (D (i + 1) j - D i j) = 0 := by
    intro i
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hK, hK, sub_self]
  -- the cyclic sum over the rows
  have hcyc : ∀ j, ∑ i, (D (i + 1) j - D i j) = 0 := by
    intro j
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 2))) fun i => D i j
  have hpos : ∀ i j, i + 1 ≠ j → 0 < D (i + 1) j - D i j := by
    intro i j hij
    rw [hD, hD]
    exact sub_pos.2 (pow_lt_pow_left₀ (h i j hij) dist_nonneg (by norm_num))
  -- Step 3: signs
  obtain ⟨sg, hsgdef⟩ : ∃ sg : Fin (k + 2) → ℝ, ∀ j, sg j = if 0 < μ j then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hsg : ∀ j l, μ j * (sg l - sg j) ≤ 0 := by
    intro j l
    rw [hsgdef, hsgdef]
    split_ifs <;> nlinarith
  have hT : ∑ j, ∑ i, μ j * (sg (i + 1) - sg j) * (D (i + 1) j - D i j) = 0 := by
    calc ∑ j, ∑ i, μ j * (sg (i + 1) - sg j) * (D (i + 1) j - D i j)
        = ∑ j, (∑ i, sg (i + 1) * (μ j * (D (i + 1) j - D i j)) - μ j * sg j * ∑ i, (D (i + 1) j - D i j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ j, ∑ i, sg (i + 1) * (μ j * (D (i + 1) j - D i j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hcyc j]
          ring
      _ = ∑ i, ∑ j, sg (i + 1) * (μ j * (D (i + 1) j - D i j)) := Finset.sum_comm
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [← Finset.mul_sum, hrow i, mul_zero]
  have hle : ∀ j i, μ j * (sg (i + 1) - sg j) * (D (i + 1) j - D i j) ≤ 0 := by
    intro j i
    by_cases hij : i + 1 = j
    · rw [hij, sub_self, mul_zero, zero_mul]
    · exact mul_nonpos_iff.2 (Or.inr ⟨hsg j (i + 1), (hpos i j hij).le⟩)
  -- a positive and a negative entry of `μ`
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < μ j := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hcon j).1 hμsum
    exact hμ0 (funext fun j => h1 j (Finset.mem_univ j))
  obtain ⟨k0, hk0⟩ : ∃ j, μ j < 0 := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hcon j).1 hμsum
    exact hμ0 (funext fun j => h1 j (Finset.mem_univ j))
  have hne : k0 - 1 + 1 ≠ j0 := by
    rw [sub_add_cancel]
    rintro rfl
    linarith
  have hstrict : μ j0 * (sg (k0 - 1 + 1) - sg j0) * (D (k0 - 1 + 1) j0 - D (k0 - 1) j0) < 0 := by
    have hA := hpos (k0 - 1) j0 hne
    have h1 : sg (k0 - 1 + 1) = -1 := by
      rw [sub_add_cancel, hsgdef, ite_eq_right (not_lt.2 hk0.le)]
    have h2 : sg j0 = 1 := by rw [hsgdef, ite_eq_left hj0]
    rw [h1, h2]
    nlinarith [mul_pos hj0 hA]
  have hneg0 : ∑ i, μ j0 * (sg (i + 1) - sg j0) * (D (i + 1) j0 - D i j0) < 0 := by
    have h1 := Finset.sum_lt_sum (fun i _ => hle j0 i) ⟨k0 - 1, Finset.mem_univ _, hstrict⟩
    simpa using h1
  have hneg : ∑ j, ∑ i, μ j * (sg (i + 1) - sg j) * (D (i + 1) j - D i j) < 0 := by
    have h1 := Finset.sum_lt_sum (fun j _ => Finset.sum_nonpos fun i _ => hle j i)
      ⟨j0, Finset.mem_univ _, hneg0⟩
    simpa using h1
  linarith

/-- A strict total order in which every column `j` increases along the cyclic order of the rows starting at row `j`. -/
theorem cyclic_order (k : ℕ) : ∃ r : Fin (k + 2) × Fin (k + 2) → Fin (k + 2) × Fin (k + 2) → Prop,
    IsStrictTotalOrder _ r ∧ ∀ i j : Fin (k + 2), i + 1 ≠ j → r (i, j) (i + 1, j) := by
  let key : Fin (k + 2) × Fin (k + 2) → Lex (Fin (k + 2) × Fin (k + 2)) := fun x => toLex (x.2, x.1 - x.2)
  have hkey : Function.Injective key := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (toLex.injective h)
    exact Prod.ext (sub_left_injective h2) rfl
  refine ⟨fun x y => key x < key y,
    { irrefl := fun x => lt_irrefl _
      trans := fun x y z => lt_trans
      trichotomous := fun x y h1 h2 => hkey (le_antisymm (not_lt.1 h2) (not_lt.1 h1)) }, fun i j hij => ?_⟩
  refine Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, ?_⟩)
  change i - j < i + 1 - j
  rw [add_sub_right_comm, Fin.lt_add_one_iff, Fin.lt_last_iff_ne_last]
  intro h
  apply hij
  have h1 : i - j + 1 = 0 := by rw [h]; exact Fin.last_add_one _
  rwa [← sub_eq_zero, add_sub_right_comm]

/-- The lower bound: for every `n ≥ 2` one strict total order on `Fin n × Fin n` is induced by no points in any dimension
`m` with `m + 1 < n`. -/
theorem lower_bound : ∀ n : ℕ, 2 ≤ n → ∃ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r ∧
    ∀ m : ℕ, m + 1 < n → ¬ ∃ p q : Fin n → EuclideanSpace ℝ (Fin m),
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, hr, hcyc⟩ := cyclic_order k
  refine ⟨r, hr, ?_⟩
  rintro m hm ⟨p, q, hpq⟩
  exact no_cyclic (by omega) p q fun i j hij => (hpq i j (i + 1) j).2 (hcyc i j hij)

end RankedDistances.Proof.LowerBound
