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

public import SuperApproximation.Shared.Definitions

/-!
# The congruence tower of a perfect group
-/

@[expose] public section

set_option linter.all false

namespace Shared

open scoped commutatorElement

/-- The congruence filtration of a group with perfect Zariski closure whose closure is open
in the adelic points. Primes dividing `c` are the small primes. -/
structure PerfTower {Γ : Type} [Group Γ] (q₀ : ℕ) (K : ℕ → Subgroup Γ) (N c s : ℕ)
    (κ : ℝ) : Prop where
  fam : KFam (moduli q₀) K N
  top : K 1 = ⊤
  c_mem : c ∈ moduli q₀
  κ_pos : 0 < κ
  /-- Depths add under commutators. -/
  comm : ∀ p i j : ℕ, p.Prime → ¬ p ∣ q₀ → 1 ≤ i → 1 ≤ j →
    ⁅K (p ^ i), K (p ^ j)⁆ ≤ K (p ^ (i + j))
  pow : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → 1 ≤ j → ∀ g ∈ K (p ^ j), g ^ p ∈ K (p ^ (j + 1))
  /-- Below depth `2 + c_p` every layer consists of `p`-th powers. -/
  root : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → 2 + c.factorization p ≤ j →
    ∀ h ∈ K (p ^ (j + 1)), ∃ g ∈ K (p ^ j), (g ^ p)⁻¹ * h ∈ K (p ^ (j + 2))
  /-- Below depth `2 + c_p` commutators generate, up to a slack `s`. -/
  gen : ∀ p i j n : ℕ, p.Prime → ¬ p ∣ q₀ → 2 + c.factorization p ≤ i →
    2 + c.factorization p ≤ j →
    K (p ^ (i + j + s)) ≤ ⁅K (p ^ i), K (p ^ j)⁆ ⊔ K (p ^ n)
  /-- At large primes the reductions are perfect and the reduction mod `p` is
  quasirandom. -/
  perfect : ∀ p n : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c →
    commutator Γ ⊔ K (p ^ n) = ⊤
  quasi : ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c →
    ∀ (G : Type) [Group G] [Fintype G] (π : Γ →* G), Presents (K p) π →
      Quasirandom G ((p : ℝ) ^ κ)

end Shared
