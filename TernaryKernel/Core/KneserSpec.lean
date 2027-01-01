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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Core.Defs

/-! # The statement of the core of Kneser's induction -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CoreLib

open TernaryKernel

/-- Kneser's induction: a subgroup `M` of `G(ℚ)` normalized by `G_V(m)` and containing
`H ∩ G_V(n₀)` contains some `G_V(n)`. The statement asserts the existence of a minimal set `V₀` of places and a minimal depth `m₀`. -/
def KneserCore : Prop :=
  ∀ Z : Setup, OrderApi Z → StrongApprox Z → ∃ (V₀ : Finset Place) (m₀ : ℕ),
    ∀ V : Finset Place, V₀ ⊆ V → ∀ m : ℕ, m₀ ≤ m → ∀ (n₀ : ℕ) (M : Subgroup Z.G),
      (∀ u, DeepOn Z V m u → ∀ x ∈ M, u * x * u⁻¹ ∈ M) →
      (∀ h, InH (mat h) → DeepOn Z V n₀ h → h ∈ M) →
      ∃ n : ℕ, ∀ g, DeepOn Z V n g → g ∈ M

end CoreLib
