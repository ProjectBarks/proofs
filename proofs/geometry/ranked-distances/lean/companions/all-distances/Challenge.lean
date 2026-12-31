import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
A stronger form of the conjecture of G. L. Maldonado, M. Raggi, E. Roldán-Pensado, "Total orders realizable as the distances
between two sets of points", arXiv:2304.05535v4: "we conjecture that all permutations of `[d+1] × [d+1]` can be realized in
`ℝ^d`" (last sentence of Section 5).

In the text of the paper, realizable asks for different distances for different pairs in `P × Q` only. The abstract says more:
"such that every pair of points in `X ∪ Y` defines a unique distance". Here all distances between the `2d + 2` points are
different, also those inside `P` and inside `Q`. General position and the order are the same as in the frozen statement
`internal`.
-/

namespace PSChallenge

/-- The points `x i` of `ℝ^d` are in general position: no `d + 1` of them lie on the same hyperplane
`{y | ⟪a, y⟫ = b}`, `a ≠ 0`. -/
def GeneralPosition {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s : Finset ι, s.card = d + 1 → ¬ ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ ∀ i ∈ s, inner ℝ a (x i) = b

/-- Every pair of the points `x i` defines a unique distance: two pairs of different points with the same distance are the
same pair. -/
def UniqueDistances {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s u a b : ι, s ≠ u → a ≠ b → dist (x s) (x u) = dist (x a) (x b) → ({s, u} : Set ι) = {a, b}

/-- For every `d ≥ 1`, every strict total order `r` on `[d+1] × [d+1]` is the order of the distances `‖p i - q j‖` of points
`p 0, …, p d` and `q 0, …, q d` of `ℝ^d` in general position such that all distances between the `2d + 2` points are
different. -/
theorem target : ∀ d : ℕ, 1 ≤ d → ∀ r : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) × Fin (d + 1) → Prop,
    IsStrictTotalOrder _ r → ∃ p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d), GeneralPosition (Sum.elim p q) ∧
      UniqueDistances (Sum.elim p q) ∧ ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) := sorry

end PSChallenge
