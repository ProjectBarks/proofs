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

public import SuperApproximation.Assembly.Assemble
public import SuperApproximation.PerfectMult.Closed
public import SuperApproximation.Local.Closed
public import SuperApproximation.AffineBuild.Main
public import SuperApproximation.Return.Closed

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

open MeasureTheory
open scoped commutatorElement

namespace SuperApproximation

noncomputable section

/-- **The super-approximation conjecture over `ℚ`.** For a finite symmetric set `Ω` in
`GL_d(ℤ[1/q₀])` generating an infinite group `Γ`, the reductions of `Γ` modulo all positive
integers prime to `q₀` form a family of expanders if and only if the identity component `G⁰`
of the Zariski closure of `Γ` is perfect, and in that case the random walk on the profinite
closure of `Γ` has a one-sided spectral gap and the lazy walk a two-sided one. For every
finite symmetric `Ω`, expansion holds when `G⁰` is semisimple or absolutely almost simple.

This answers Question 2 of Salehi Golsefidy and Varjú (arXiv:1108.4900) and proves
Conjecture 5 of Salehi Golsefidy and Zhang (arXiv:1802.03561). -/
theorem super_approximation_iff_isPerfect :
    ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), 1 ≤ q₀ →
      (∀ g ∈ Ω, InGL q₀ g) → (∀ g ∈ Ω, g⁻¹ ∈ Ω) →
      (1 ≤ d → Infinite (gen Ω) →
        (SuperApprox q₀ Ω ↔ IsPerfect (G0 Ω)) ∧ (IsPerfect (G0 Ω) → SpectralGap q₀ Ω)) ∧
      (IsSemisimple (G0 Ω) → SuperApprox q₀ Ω) ∧
      (IsAbsAlmostSimple (G0 Ω) → SuperApprox q₀ Ω) :=
  Shared.conclude_of StrongApprox.deepCover'
    (Shared.affSetup_of ModelSetup.affBuild' SumProduct.affMult' ProductTheory.affRet)

end

end SuperApproximation
