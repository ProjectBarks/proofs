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
# Definitions

The definitions of `Challenge.lean`, repeated verbatim for the proof.
-/

@[expose] public section

namespace WidomContinuum

open MeasureTheory Polynomial

/-- The logarithmic capacity of `K`: the supremum of `exp (-E(μ))` over the Borel probability
measures `μ` on `K`, where `E(μ) = ∬ log (1 / ‖z - w‖) dμ(z) dμ(w)` is the energy. Measures of
infinite energy contribute `exp (-∞) = 0` and are left out, so the value is `0` when there is
no measure of finite energy. Finite energy on a compact set means that the diagonal is null
for `μ × μ` and that `log ‖z - w‖` is integrable. -/
noncomputable def capacity (K : Set ℂ) : ℝ :=
  sSup {x : ℝ | ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
    (μ.prod μ) {p | p.1 = p.2} = 0 ∧
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod μ) ∧
    x = Real.exp (∫ p, Real.log ‖p.1 - p.2‖ ∂(μ.prod μ))}

/-- The supremum norm `sup_{z ∈ K} ‖p(z)‖`. -/
noncomputable def maxNorm (K : Set ℂ) (p : ℂ[X]) : ℝ :=
  sSup ((fun z => ‖p.eval z‖) '' K)

/-- The Chebyshev number `t_n(K)`: the infimum of `sup_{z ∈ K} ‖p(z)‖` over the monic complex
polynomials `p` of degree `n`. -/
noncomputable def chebyshev (K : Set ℂ) (n : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ t = maxNorm K p}

/-- The Widom factor `W_n(K) = t_n(K) / cap(K)^n`. -/
noncomputable def widom (K : Set ℂ) (n : ℕ) : ℝ :=
  chebyshev K n / capacity K ^ n

end WidomContinuum
