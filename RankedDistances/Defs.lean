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

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions

The definitions of `Challenge.lean`, repeated for the proof.
-/

@[expose] public section

namespace RankedDistances

/-- The points `x i` of `ℝ^d` are in general position: no `d + 1` of them lie on the same hyperplane
`{y | ⟪a, y⟫ = b}`, `a ≠ 0`. This is the notion of general position in Section 1 of [arXiv:2304.05535v4](https://arxiv.org/abs/2304.05535v4). -/
def GeneralPosition {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s : Finset ι, s.card = d + 1 → ¬ ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ ∀ i ∈ s, inner ℝ a (x i) = b

/-- Every pair of the points `x i` defines a unique distance: two pairs of different points with the same distance are the
same pair. This is the condition in the abstract of [arXiv:2304.05535v4](https://arxiv.org/abs/2304.05535v4). -/
def UniqueDistances {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s u a b : ι, s ≠ u → a ≠ b → dist (x s) (x u) = dist (x a) (x b) → ({s, u} : Set ι) = {a, b}

/-- Every strict total order `r` on the `n × n` pairs is the order of the distances `‖p i - q j‖` of `2n` different points
`p 0, …, p (n-1), q 0, …, q (n-1)` of `ℝ^m`.
This says that the complete bipartite graph $K_{n,n}$ is realizable in $\mathbb{R}^m$ in the sense of
Section 1.1 of [arXiv:2608.15853v3](https://arxiv.org/abs/2608.15853v3). -/
def RealizesAll (n m : ℕ) : Prop :=
  ∀ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r →
    ∃ p q : Fin n → EuclideanSpace ℝ (Fin m), Function.Injective (Sum.elim p q) ∧
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l)

end RankedDistances
