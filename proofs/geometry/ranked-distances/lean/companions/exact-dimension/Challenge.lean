import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
G. L. Maldonado, L. Martínez-Sandoval, M. Raggi, E. Roldán-Pensado, "Disconnected graphs and extremal bounds for realizable
distance orders", arXiv:2608.15853v3, Problem 6.4: "For `n ≥ 4`, determine `R(K_{n,n})`."

The paper defines, for a graph `G = (V, E)`: a placement is an injection `p : V → ℝ^d` such that the lengths
`‖p u - p v‖`, `uv ∈ E`, are pairwise distinct. It induces the total order `uv ≺ xy ↔ ‖p u - p v‖ < ‖p x - p y‖` on `E`. A total
order on `E` is realizable in `ℝ^d` if some placement in `ℝ^d` induces it, and
`R(G) = min {d : every total order on E(G) is realizable in ℝ^d}`.

For `G = K_{n,n}` the vertices are `n` points `p i` and `n` points `q j`, and the edges are the pairs `(i, j)`. All `2n` points
must be different. General position is NOT part of this definition, and it is not asked for here. That different edges have
different lengths follows, as the order is total. `Sanity.lean` proves that `RealizesAll n m` is the paper's condition for the
graph `completeBipartiteGraph (Fin n) (Fin n)`.

The target says `R(K_{n,n}) = n - 1` for every `n ≥ 2`. It has two halves.
* `R(K_{n,n}) ≤ n - 1`: the conjecture of arXiv:2304.05535v4, Section 5.
* `R(K_{n,n}) ≥ n - 1`: published, V. H. Almendra-Hernández and L. Martínez-Sandoval, Comput. Geom. 107 (2022), 101898,
  arXiv:2111.08895, Theorem 2 and Proposition 10.
-/

namespace PSChallenge

/-- Every strict total order `r` on the `n × n` pairs is the order of the distances `‖p i - q j‖` of `2n` different points
`p 0, …, p (n-1), q 0, …, q (n-1)` of `ℝ^m`. -/
def RealizesAll (n m : ℕ) : Prop :=
  ∀ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r →
    ∃ p q : Fin n → EuclideanSpace ℝ (Fin m), Function.Injective (Sum.elim p q) ∧
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l)

/-- `R(K_{n,n}) = n - 1` for every `n ≥ 2`: the least dimension in which all orders occur is `n - 1`. -/
theorem target : ∀ n : ℕ, 2 ≤ n → IsLeast {m : ℕ | RealizesAll n m} (n - 1) := sorry

end PSChallenge
