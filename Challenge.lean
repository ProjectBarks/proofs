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
# Mean convergence of commuting multiple averages along `⌊n ^ c⌋` for `1 < c < 2`

Let `T_1, …, T_l` be commuting invertible measure-preserving transformations of a probability
space `(X, μ)` and let `f_1, …, f_l ∈ L^∞(μ)`. The theorem below states that for every real
`c` with `1 < c < 2` the averages `(1/N) ∑_{n=1}^N ∏_i f_i(T_i^{⌊n ^ c⌋} x)` converge in
`L^2(μ)` to the limit of the linear averages `(1/N) ∑_{n=1}^N ∏_i f_i(T_i^n x)`.

Frantzikinakis posed this question in 2009 (published 2010) for every positive real `c`, and
restated it in his survey of open problems for every non-integer `c > 1`. The case `0 < c < 1`
reduces to `c = 1`. The theorem is a partial solution: non-integer exponents `c > 2` remain
open. No ergodicity is assumed, and the existence of the linear limit (Tao's theorem) is part
of the conclusion.

Known special cases: one transformation, and powers of a single transformation
(Frantzikinakis); equal iterates under joint ergodicity assumptions (Donoso, Koutsogiannis
and Sun); two transformations with `1 < c < 23/22` (Daskalakis). For two transformations
Frantzikinakis and Kuca proved the identity of weak limits for every non-integer `c`. The
concluding part of the proof follows Host's scheme.

## References

* N. Frantzikinakis, *Multiple recurrence and convergence for Hardy sequences of polynomial
  growth*, J. Anal. Math. 112 (2010), 79–135; arXiv:0903.0042, Problem 5.
* N. Frantzikinakis, *Some open problems on multiple ergodic averages*,
  Bull. Hellenic Math. Soc. 60 (2016), 41–90; arXiv:1103.3808, Problem 29.
* T. Tao, *Norm convergence of multiple ergodic averages for commuting transformations*,
  Ergodic Theory Dynam. Systems 28 (2008), 657–688.
* B. Host, *Ergodic seminorms for commuting transformations and applications*,
  Studia Math. 195 (2009), 31–49; arXiv:0811.3703.
* S. Donoso, A. Koutsogiannis, W. Sun, *Joint ergodicity for functions of polynomial growth*,
  Israel J. Math. 268 (2025), 315–363; arXiv:2301.06911.
* L. Daskalakis, *Ergodic theorems for bilinear averages, Roth's theorem and corners along
  fractional powers*, arXiv:2504.18307.
* N. Frantzikinakis, B. Kuca, *Ergodic averages for sparse corners*, arXiv:2510.27627.
* B. Kuca, *Joint ergodicity – 40 years on*, arXiv:2603.18974, Problems 29–31.
-/

@[expose] public section

namespace SparseCorners

open MeasureTheory Filter Topology

universe u

/-- The multiple ergodic average `(1/N) ∑_{n=1}^N ∏_i f_i(T_i^{a(n)} x)`. Here `T^m f = f ∘ T^m`.
The value at `N = 0` is `0` and plays no role in limits as `N → ∞`. -/
noncomputable def multipleAverage {X : Type u} [MeasurableSpace X] {l : ℕ} (T : Fin l → X ≃ᵐ X) (f : Fin l → X → ℂ)
    (a : ℕ → ℕ) (N : ℕ) (x : X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i, f i ((⇑(T i))^[a n] x)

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
      Tendsto (fun N : ℕ => eLpNorm (multipleAverage T f id N - g) 2 μ) atTop (𝓝 0) := by
  sorry

end SparseCorners

end
