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

public import CriticalFPP.Main

/-!
# Solution

The theorems stated in `Challenge.lean`, with their proofs.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace CriticalFPP

universe u v

/-- **Passage times on finite graphs.** Let `G` be a finite directed or undirected multigraph,
`S` and `A` sets of vertices, and `T` the passage time from `S` to `A`. Suppose the edge weights
are independent, either `0` with probability `p e ∈ (0, 1]` and `1` otherwise, or Poisson with
mean `lam e ≥ 0`. If `g = P(T = 0) > 0` and `μ = -log g`, then `E T ≤ μ`,
`E z^T ≥ g^(1-z)` for `0 < z < 1`, `E z^T ≤ g^(1-z)` for `z > 1`, and
`P(T ≥ k) ≤ exp(-μ) (e μ / k)^k` for every real `k > μ`. -/
theorem graph_passage_time_bounds :
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] (G : Multigraph V E) (S A : Set V),
    (∀ p : E → ℝ, (∀ e, 0 < p e ∧ p e ≤ 1) →
      GraphBounds (bernoulliWeights p) (fun w => passageTime G w S A)) ∧
    (∀ lam : E → ℝ, (∀ e, 0 ≤ lam e) →
      GraphBounds (poissonWeights lam) (fun w => passageTime G w S A)) := Proof.finite_graph

/-- **Critical first-passage percolation on `ℤ^d`.** For every `d ≥ 2` one has `0 < p_c < 1`,
and at `p = p_c` there are constants `C`, `C'` such that, with `T_n = T(0, ∂B(n))`,
`π(n) = P(T_n = 0)` and `τ(x) = P(T(0, x) = 0)`:
(a) `π(n) > 0` and `E T_n ≤ -log π(n) ≤ ((d-1)/2) log n + C` for `n ≥ 2`;
(b) `P(T_n ≥ k) ≤ exp(-μ) (e μ / k)^k` for `n ≥ 2` and `k > μ = -log π(n)`;
(c) `limsup (-log π(n)) / log n ≤ (d-1)/2`, and for every `L` at least this limsup and every
`ε > 0`, almost surely `T_n ≤ (L + ε) log n` for all large `n`;
(d) for `x ∈ ∂B(n)`, `n ≥ 2`, `τ(x) > 0`, `E T(0, x) ≤ -log τ(x) ≤ C log n`, and the tail bound
of (b) holds for `T(0, x)` with `μ = -log τ(x)`;
(e) almost surely `T(0, x) ≤ C' log ‖x‖_∞` for all but finitely many `x`.
This gives the upper half of Question 19 of arXiv:1511.03262v2. -/
theorem critical_passage_time_le_log :
  ∀ d : ℕ, 2 ≤ d →
    0 < pc d ∧ pc d < 1 ∧
    ∃ C C' : ℝ,
      -- (a) the mean passage time to the boundary
      (∀ n : ℕ, 2 ≤ n →
        0 < oneArm d n ∧
        Integrable (fun ω => (boxTime n ω : ℝ)) (perc d (pc d)) ∧
        ∫ ω, (boxTime n ω : ℝ) ∂(perc d (pc d)) ≤ -Real.log (oneArm d n) ∧
        -Real.log (oneArm d n) ≤ ((d : ℝ) - 1) / 2 * Real.log n + C) ∧
      -- (b) its tail
      (∀ n : ℕ, 2 ≤ n → TailControl (perc d (pc d)) (boxTime n) (-Real.log (oneArm d n))) ∧
      -- (c) almost sure growth
      (IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => -Real.log (oneArm d n) / Real.log n) ∧
        IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => -Real.log (oneArm d n) / Real.log n) ∧
        limsupRatio d ≤ ((d : ℝ) - 1) / 2 ∧
        ∀ L : ℝ, limsupRatio d ≤ L → ∀ ε : ℝ, 0 < ε →
          ∀ᵐ ω ∂(perc d (pc d)), ∀ᶠ n : ℕ in atTop,
            (boxTime n ω : ℝ) ≤ (L + ε) * Real.log n) ∧
      -- (d) point-to-point passage times
      (∀ n : ℕ, 2 ≤ n → ∀ x ∈ boundary d n,
        0 < twoPoint x ∧
        Integrable (fun ω => (siteTime x ω : ℝ)) (perc d (pc d)) ∧
        ∫ ω, (siteTime x ω : ℝ) ∂(perc d (pc d)) ≤ -Real.log (twoPoint x) ∧
        -Real.log (twoPoint x) ≤ C * Real.log n ∧
        TailControl (perc d (pc d)) (siteTime x) (-Real.log (twoPoint x))) ∧
      -- (e) almost sure point-to-point growth
      (∀ᵐ ω ∂(perc d (pc d)),
        {x : Site d | ¬ (siteTime x ω : ℝ) ≤ C' * Real.log (supNorm x)}.Finite) := Proof.lattice

end CriticalFPP
