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

public import Fried.Full.Final.CoreMain
public import Fried.Full.Final.Glue
public import Fried.Full.Homology.Main
public import Fried.Full.Twists.Main
public import Fried.Fields.Main
public import Fried.Core.FriedCondition

/-! Theorem 1 and Corollaries 2–4, with every hypothesis discharged. -/

@[expose] public section


namespace Fried.Full.Final

/-- Theorem 4.2. -/
theorem direct : Contract.Direct := direct_of Cover.buildFibre Homology.shapes Twists.recut

/-- **Theorem 1.** -/
theorem realizes_mu : ∀ lam : ℝ, IsBiPerron lam → Realizes (mu lam) := realizes_mu_of core direct

/-- **Corollary 2.** -/
theorem realizes_pow : ∀ lam : ℝ, IsBiPerron lam → ∃ k : ℕ, 1 ≤ k ∧ Realizes (lam ^ k) :=
  realizes_pow_of realizes_mu

/-- **Corollary 3**, the affirmative answer to Fried's Problem 2 in Fried's own terms. -/
theorem fried_problem_two : ∀ β : ℝ, FriedCondition β → ∃ p : ℕ, 1 ≤ p ∧ Realizes (β ^ p) :=
  fun β h => realizes_pow β ((isBiPerron_iff_fried β).2 h)

/-- **Corollary 4.** -/
theorem realizes_traceField :
    ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K → ∃ α : ℝ, Realizes α ∧ traceField α = K :=
  realizes_traceField_of realizes_mu Fields.fields

end Fried.Full.Final
