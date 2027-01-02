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

public import ThinPart.Shared.Join2
public import ThinPart.Shared.Tm.Torus
public import ThinPart.Shared.Asm.Core

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThinPart

noncomputable section

/-- **Power saving for the thin part.** For every connected adjoint semisimple Lie group
without compact factors and every invariant metric on `X = G/K` satisfying
`IsNormalizedMetric`, with Haar measure normalized as in Section 2.3 of arXiv:2602.01784,
there are `α, β, V₀ > 0` such that each irreducible congruence arithmetic lattice `Γ` of
covolume `V ≥ V₀` has `vol(M_{≤ β log V}) ≤ V^(1-α)`. This is Conjecture 1.1 of Frączyk,
Hurtado and Raimbault for irreducible lattices. -/
theorem power_saving_thin_part :
    ∀ (n : ℕ) (c : Bracket n ℝ), IsAdmissible c →
    ∀ K : Subgroup (AdjointGroup c), IsMaxCompact K →
    ∀ μ : Measure (AdjointGroup c), IsNormalizedHaar c μ →
    ∀ Q : Mat n ℝ, IsInvMetric c K Q → IsNormalizedMetric c K μ Q →
    ∃ α β V₀ : ℝ, 0 < α ∧ 0 < β ∧ 0 < V₀ ∧
      ∀ Γ : Subgroup (AdjointGroup c), ContainsCongruenceSubgroup c Γ →
      DiscreteTopology Γ →
      ∀ F : Set (AdjointGroup c), IsFundamentalDomain Γ F μ → μ F ≠ ∞ →
        V₀ ≤ (μ F).toReal →
        μ (F ∩ thinPart c K Q Γ (β * Real.log (μ F).toReal)) ≤
          ENNReal.ofReal ((μ F).toReal ^ (1 - α)) := 
  Shared.conclude_of_shell Shared.Tm.torusC Shared.Asm.shellC

end

end ThinPart
