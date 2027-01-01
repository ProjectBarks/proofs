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
# Bounded Widom factors on plane continua

For a compact set `K ⊂ ℂ` let `t_n(K)` be the infimum of `sup_K |p|` over the monic complex
polynomials `p` of degree `n`, and let `cap(K)` be the logarithmic capacity of `K`. The ratio
`W_n(K) = t_n(K) / cap(K)^n` is the `n`-th Widom factor of `K`.

At an Oberwolfach meeting in 1970 Ch. Pommerenke asked for a plane continuum of capacity one
on which `t_n` is unbounded, and added that a proof that no such continuum exists would be
preferable (Problem 4.4 in the two lists below). V. V. Andrievskii proved `W_n(K) = O(log n)`
for every continuum. J. S. Christiansen, B. Simon and M. Zinchenko revived the question, and
O. Rubin restated it as Problem 5.1 of his survey: "Let `E ⊂ ℂ` be a compact connected set with
positive logarithmic capacity. Is the sequence `{W_n(E)}_{n=1}^∞` bounded?" The definitions of the
capacity and of the Widom factor follow Section 3.3 of that survey.

The theorem below answers the question affirmatively with one absolute constant for all
continua and all degrees.

## References

* Ch. Pommerenke (compiler), *Probleme aus der Funktionentheorie*, Jahresber. Deutsch.
  Math.-Verein. 73 (1971), 2. Abt., 1–5, Problem 4.4.
* Ch. Pommerenke, *Problems in complex function theory*, Bull. London Math. Soc. 4 (1972),
  354–366, Problem 4.4.
* V. V. Andrievskii, *On Chebyshev polynomials in the complex plane*, Acta Math. Hungar. 152
  (2017), 505–524; arXiv:1701.06202.
* J. S. Christiansen, B. Simon, M. Zinchenko, *Asymptotics of Chebyshev polynomials, IV.
  Comments on the complex case*, J. Anal. Math. 141 (2020), 207–223; arXiv:1812.10667.
* O. Rubin, *Chebyshev polynomials in the complex plane and on the real line*,
  arXiv:2411.14175v2, Sections 3.3 and 3.4 and Problem 5.1.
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

/-- There is an absolute constant `C` such that `W_n(K) ≤ C` for every compact connected set
`K ⊂ ℂ` with more than one point and every `n ≥ 1`. The conjunct `0 < capacity K` records
that such a set has positive capacity, so that the quotient defining `W_n(K)` is genuine. -/
theorem widom_bounded : ∃ C : ℝ, ∀ K : Set ℂ, IsCompact K → IsConnected K → K.Nontrivial →
    0 < capacity K ∧ ∀ n : ℕ, 1 ≤ n → widom K n ≤ C := sorry

end WidomContinuum
