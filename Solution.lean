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

public import RankedDistances.ExactDimension
public import RankedDistances.AllDistances

/-!
# Solution

The three theorems stated in `Challenge.lean`, with their proofs.
-/

public section

namespace RankedDistances

/-- Every strict total order on the `(d + 1) × (d + 1)` pairs is realized in dimension `d` by points in general position. -/
theorem realizable_generalPosition : ∀ d : ℕ, 1 ≤ d → ∀ r : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) × Fin (d + 1) → Prop,
    IsStrictTotalOrder _ r → ∃ p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d), GeneralPosition (Sum.elim p q) ∧
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) :=
  Proof.ExactDimension.upper

/-- The same, with all distances among the `2d + 2` points different. -/
theorem realizable_uniqueDistances : ∀ d : ℕ, 1 ≤ d → ∀ r : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) × Fin (d + 1) → Prop,
    IsStrictTotalOrder _ r → ∃ p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d), GeneralPosition (Sum.elim p q) ∧
      UniqueDistances (Sum.elim p q) ∧ ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) := by
  intro d hd r hr
  obtain ⟨M, hM, hMr⟩ := Proof.exists_matrix r
  obtain ⟨p, q, h, hg, hu⟩ := Proof.AllDistances.general_position_unique hd hM (Proof.realizable_all d hd M hM)
  refine ⟨p, q, ?_, fun s u a b h1 h2 h3 => Set.pair_eq_pair_iff.2 (hu s u a b h1 h2 h3), fun i j k l => (h i j k l).trans (hMr i j k l)⟩
  rintro s hs ⟨a, b, ha, hab⟩
  let f : Fin (d + 1) ↪ Fin (d + 1) ⊕ Fin (d + 1) :=
    (s.equivFinOfCardEq hs).symm.toEmbedding.trans (Function.Embedding.subtype _)
  exact ha (hg f a b fun i => hab _ ((s.equivFinOfCardEq hs).symm i).2)

/-- For `n ≥ 2`, the least dimension in which every order on the `n × n` pairs is realized by `2n` different points
is `n - 1`. -/
theorem isLeast_realizesAll : ∀ n : ℕ, 2 ≤ n → IsLeast {m : ℕ | RealizesAll n m} (n - 1) := by
  intro n hn
  refine ⟨?_, fun m h => Proof.ExactDimension.le_of_all hn fun r hr => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    intro r hr
    obtain ⟨p, q, hg, h⟩ := Proof.ExactDimension.upper (d + 1) (by omega) r hr
    exact ⟨p, q, Proof.ExactDimension.injective_of_generalPosition (by omega) (by simp) hg, h⟩
  · obtain ⟨p, q, -, h'⟩ := h r hr
    exact ⟨p, q, h'⟩

end RankedDistances
