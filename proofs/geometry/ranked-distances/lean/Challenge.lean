import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
G. L. Maldonado, M. Raggi, E. Roldán-Pensado, "Total orders realizable as the distances between two sets of points",
arXiv:2304.05535v4. The last sentence of Section 5 says: "we conjecture that all permutations of `[d+1] × [d+1]` can be
realized in `ℝ^d`." The question is also Problem 6.4 of arXiv:2608.15853v3 ("For `n ≥ 4`, determine `R(K_{n,n})`").

The paper considers sets `P = {p 0, …}` and `Q = {q 0, …}` in `ℝ^d` "in general position", with different distances for
different pairs. They induce the order `(i, j) < (k, l) ↔ ‖p i - q j‖ < ‖p k - q l‖`, and an order is realizable in `ℝ^d` if
there are such sets that induce it. The paper explains general position for one set of points: no `d + 1` of them lie on the
same hyperplane. For two sets this can be read for `P` and for `Q`, or for `P ∪ Q`. The target asks for it for all `2d + 2`
points together, which implies both readings. That different pairs have different distances follows, as the order is total.

With `n = d + 1`, the target says `R(K_{n,n}) ≤ n - 1` for every `n ≥ 2`. The inequality `R(K_{n,n}) ≥ n - 1` is a published
theorem of V. H. Almendra-Hernández and L. Martínez-Sandoval (Comput. Geom. 107, 2022, arXiv:2111.08895). It is not part of
the target.
-/

namespace PSChallenge

/-- The points `x i` of `ℝ^d` are in general position: no `d + 1` of them lie on the same hyperplane
`{y | ⟪a, y⟫ = b}`, `a ≠ 0`. -/
def GeneralPosition {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s : Finset ι, s.card = d + 1 → ¬ ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ ∀ i ∈ s, inner ℝ a (x i) = b

/-- For every `d ≥ 1`, every strict total order `r` on `[d+1] × [d+1]` is the order of the distances `‖p i - q j‖` of points
`p 0, …, p d` and `q 0, …, q d` of `ℝ^d` in general position. -/
theorem target : ∀ d : ℕ, 1 ≤ d → ∀ r : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) × Fin (d + 1) → Prop,
    IsStrictTotalOrder _ r → ∃ p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d), GeneralPosition (Sum.elim p q) ∧
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) := sorry

end PSChallenge
