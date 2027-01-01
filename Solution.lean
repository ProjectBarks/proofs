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

public import SparseCorners.Reduction
public import SparseCorners.Linear
public import SparseCorners.Decomposition
public import SparseCorners.Tree

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

@[expose] public section

namespace SparseCorners

open MeasureTheory Filter Topology

universe u

/-- For every real `c` with `1 < c < 2`, every `l ≥ 1`, all commuting invertible
measure-preserving transformations `T_i` of a probability space and all `f_i ∈ L^∞(μ)`,
the averages along `⌊n ^ c⌋` and the linear averages along `n` converge in `L^2(μ)` to one
and the same limit `g`. This is Problem 5 of Frantzikinakis (arXiv:0903.0042) restricted to
exponents between `1` and `2`. -/
theorem tendsto_sparse_average : ∀ c : ℝ, 1 < c → c < 2 → ∀ l : ℕ, 1 ≤ l →
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T : Fin l → X ≃ᵐ X), (∀ i, MeasurePreserving (T i) μ μ) →
      (∀ i j, Function.Commute (T i) (T j)) →
    ∀ f : Fin l → X → ℂ, (∀ i, MemLp (f i) ⊤ μ) →
    ∃ g : X → ℂ, MemLp g 2 μ ∧
      Tendsto (fun N : ℕ => eLpNorm (multipleAverage T f (fun n => ⌊(n : ℝ) ^ c⌋₊) N - g) 2 μ)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => eLpNorm (multipleAverage T f id N - g) 2 μ) atTop (𝓝 0) :=
  Core.main Control.sparse Core.linear Decomp.ext

end SparseCorners

end
