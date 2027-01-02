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

public import SuperApproximation.SumProduct.Interface

/-!
# A cardinality-based sum-product statement over finitely many local fields

A form of the sum-product theorem of Tang and Zhang (arXiv:2308.08867v3, Theorem 1.3).
-/

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

/-- Sum-product bounded generation over finitely many `p`-adic fields of degree at most `D`
with distinct residue characteristics. Write `W = ∑ u i log p i`. If the points `x ω` meet at
least `exp (δ k W)` classes modulo `∏ p^{k u i}`, then differences of elements of
`∑_{C₃} x^{C₂}` realize the progression `ℤ t` modulo `p^{s i + Lw u i}` on a set `J` of weight
at least `τ W`, where `t i ∈ p^{s i} O \ p^{s i + 1} O`. -/
def SumProdCardC : Prop :=
  ∀ (D : ℕ) (δ : ℝ) (Lw : ℕ), 0 < δ →
    ∃ τ W₀ : ℝ, 0 < τ ∧ ∃ k C₁ C₂ C₃ : ℕ, 0 < k ∧ 0 < C₂ ∧
    ∀ (m : ℕ) (p : Fin m → ℕ) [∀ i, Fact (p i).Prime] (L : Fin m → Type) [∀ i, Field (L i)]
      [∀ i, Algebra ℚ_[p i] (L i)] [∀ i, FiniteDimensional ℚ_[p i] (L i)] (u : Fin m → ℕ),
      Function.Injective p → (∀ i, Module.finrank ℚ_[p i] (L i) ≤ D) → (∀ i, 1 ≤ u i) →
      W₀ ≤ ∑ i, (u i : ℝ) * Real.log (p i) →
    ∀ (Ω : Type) [Fintype Ω] (x : Ω → ∀ i, L i), (∀ ω i, PDeep (p i) 0 (x ω i)) →
      (∀ B : Finset Ω, (∀ ω, ∃ ω' ∈ B, ∀ i, PDeep (p i) (k * u i) (x ω i - x ω' i)) →
        Real.exp (δ * k * ∑ i, (u i : ℝ) * Real.log (p i)) ≤ #B) →
      ∃ (J : Finset (Fin m)) (t : ∀ i, L i) (s : Fin m → ℕ),
        τ * ∑ i, (u i : ℝ) * Real.log (p i) ≤ ∑ i ∈ J, (u i : ℝ) * Real.log (p i) ∧
        (∀ i ∈ J, PDeep (p i) (s i) (t i) ∧ ¬ PDeep (p i) (s i + 1) (t i) ∧
          s i + Lw * u i ≤ C₁ * u i) ∧
        ∀ z : ℤ, ∃ a ∈ Shared.sumProd (Set.range x) C₂ C₃,
          ∃ a' ∈ Shared.sumProd (Set.range x) C₂ C₃,
            ∀ i ∈ J, PDeep (p i) (s i + Lw * u i) ((z : L i) * t i - (a i - a' i))

end SumProduct
