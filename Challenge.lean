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
# Realizable distance orders for balanced complete bipartite graphs

Consider two groups of $n$ points $p_i$ and $q_j$ in Euclidean space and the $n^2$ distances
$\|p_i - q_j\|$ between the groups. For every $n \ge 2$, every total order on these pairs is the
order of the distances for some placement in $\mathbb{R}^{n-1}$, and no smaller dimension suffices
for all orders. In the notation of Maldonado, Martínez-Sandoval, Raggi and Roldán-Pensado,
$R(K_{n,n}) = n - 1$.

Almendra-Hernández and Martínez-Sandoval proved that $n - 1 \le R(K_{n,m}) \le n$ for
$2 \le n \le m$ and asked which value is correct (Problem 1 of arXiv:2111.08895v2). Maldonado,
Raggi and Roldán-Pensado proved $R(K_{n,m}) = n$ for $2 \le n < m$, left the case $n = m$ open
and conjectured that $n - 1$ suffices. The question was listed again as Problem 6.4 of
arXiv:2608.15853v3.

The proof of the upper bound $R(K_{n,n}) \le n - 1$ for general $n$ and the Lean proofs of all
three theorems below were first presented in an earlier public write-up by the same project. The
lower bound $R(K_{n,n}) \ge n - 1$ is a published theorem of Almendra-Hernández and
Martínez-Sandoval (Theorem 2 and Proposition 10 of arXiv:2111.08895v2). For $n \le 3$ the upper
bound was known from an exhaustive computer analysis reported in arXiv:2304.05535v4.

*References:*
- V. H. Almendra-Hernández and L. Martínez-Sandoval, *On prescribing total orders and preorders
  to pairwise distances of points in Euclidean space*, Comput. Geom. 107 (2022), 101898.
  Preprint version: [arXiv:2111.08895v2](https://arxiv.org/abs/2111.08895v2)
- G. L. Maldonado, M. Raggi and E. Roldán-Pensado, *Total orders realizable as the distances
  between two sets of points*, Discrete Appl. Math. 378 (2026), 755–761.
  [arXiv:2304.05535v4](https://arxiv.org/abs/2304.05535v4)
- G. L. Maldonado, L. Martínez-Sandoval, M. Raggi and E. Roldán-Pensado, *Disconnected graphs
  and extremal bounds for realizable distance orders*,
  [arXiv:2608.15853v3](https://arxiv.org/abs/2608.15853v3) (2026).
- *Every ranking of distances, in one dimension less*, earlier public write-up of this work
  (2026). [ProjectBarks/proofs](https://github.com/ProjectBarks/proofs/tree/f84bfabdf99b46712a1ece534757f9043ac29ee8/proofs/geometry/ranked-distances)
-/

@[expose] public section

namespace RankedDistances

/-- The points `x i` of `ℝ^d` are in general position: no `d + 1` of them lie on the same hyperplane
`{y | ⟪a, y⟫ = b}`, `a ≠ 0`. This is the notion of general position in Section 1 of [arXiv:2304.05535v4](https://arxiv.org/abs/2304.05535v4). -/
def GeneralPosition {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s : Finset ι, s.card = d + 1 → ¬ ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ ∀ i ∈ s, inner ℝ a (x i) = b

/-- For every $d \ge 1$, every strict total order on $[d+1] \times [d+1]$ is the order of the
distances $\|p_i - q_j\|$ of points $p_0, \dots, p_d$ and $q_0, \dots, q_d$ of $\mathbb{R}^d$,
all $2d+2$ of which are together in general position. That different pairs have different
distances follows because the order is total.

This is the conjecture in the last sentence of Section 5 of [arXiv:2304.05535v4](https://arxiv.org/abs/2304.05535v4):
"we conjecture that all permutations of $[d+1]\times[d+1]$ can be realized in $\mathbb{R}^d$".
With $n = d + 1$ it gives the upper bound $R(K_{n,n}) \le n - 1$. -/
theorem realizable_generalPosition : ∀ d : ℕ, 1 ≤ d → ∀ r : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) × Fin (d + 1) → Prop,
    IsStrictTotalOrder _ r → ∃ p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d), GeneralPosition (Sum.elim p q) ∧
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) := by
  sorry

/-- Every pair of the points `x i` defines a unique distance: two pairs of different points with the same distance are the
same pair. This is the condition in the abstract of [arXiv:2304.05535v4](https://arxiv.org/abs/2304.05535v4). -/
def UniqueDistances {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s u a b : ι, s ≠ u → a ≠ b → dist (x s) (x u) = dist (x a) (x b) → ({s, u} : Set ι) = {a, b}

/-- The statement of `realizable_generalPosition` with the further requirement that all
distances among the $2d+2$ points are different, including those inside each group.

Section 1 of [arXiv:2304.05535v4](https://arxiv.org/abs/2304.05535v4) asks for different distances only between the two
groups. Its abstract asks that "every pair of points in $X\cup Y$ defines a unique distance";
this theorem covers that wider reading. -/
theorem realizable_uniqueDistances : ∀ d : ℕ, 1 ≤ d → ∀ r : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) × Fin (d + 1) → Prop,
    IsStrictTotalOrder _ r → ∃ p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d), GeneralPosition (Sum.elim p q) ∧
      UniqueDistances (Sum.elim p q) ∧ ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) := by
  sorry

/-- Every strict total order `r` on the `n × n` pairs is the order of the distances `‖p i - q j‖` of `2n` different points
`p 0, …, p (n-1), q 0, …, q (n-1)` of `ℝ^m`.
This says that the complete bipartite graph $K_{n,n}$ is realizable in $\mathbb{R}^m$ in the sense of
Section 1.1 of [arXiv:2608.15853v3](https://arxiv.org/abs/2608.15853v3). -/
def RealizesAll (n m : ℕ) : Prop :=
  ∀ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r →
    ∃ p q : Fin n → EuclideanSpace ℝ (Fin m), Function.Injective (Sum.elim p q) ∧
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l)

/-- For every $n \ge 2$, $R(K_{n,n}) = n - 1$: the least dimension in which every strict total
order on the $n \times n$ pairs is realized by $2n$ different points is $n - 1$. General position
is not required here.

This answers Problem 6.4 of [arXiv:2608.15853v3](https://arxiv.org/abs/2608.15853v3), "For $n\geq 4$, determine
$R(K_{n,n})$", and the balanced case of Problem 1 of [arXiv:2111.08895v2](https://arxiv.org/abs/2111.08895v2).
The upper half follows from `realizable_generalPosition`. The lower half, that no dimension below
$n - 1$ suffices, is the published lower bound of Almendra-Hernández and Martínez-Sandoval
(Theorem 2 and Proposition 10 of arXiv:2111.08895v2). -/
theorem isLeast_realizesAll : ∀ n : ℕ, 2 ≤ n → IsLeast {m : ℕ | RealizesAll n m} (n - 1) := by
  sorry

end RankedDistances
