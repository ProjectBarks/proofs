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

public import Fried.Full.Final.Main

/-!
# Solution

The four theorems stated in `Challenge.lean`, with their proofs.
-/

public section

namespace Fried

/-- **Answer to Fried's Problem 2** (Corollary 3 of `PROOF.md`). Every `β` satisfying Fried's
condition has a power `β ^ p`, `p ≥ 1`, that is the stretch factor of an orientation-preserving
pseudo-Anosov homeomorphism, with orientable invariant foliations, of a closed connected
orientable surface of genus at least 2. The surface may depend on `β`.

This answers Problem 2 of Fried (1985), pp. 543–544: "Is there a power $\beta^p$, $p=1,2,\dots$
that is the expansion constant of a pseudo-Anosov homeomorphism?" -/
theorem fried_problem_two :
    ∀ β : ℝ, FriedCondition β → ∃ p : ℕ, 1 ≤ p ∧ Realizes (β ^ p) :=
  Full.Final.fried_problem_two

/-- **Theorem 1.** For every bi-Perron number `lam`, the number `mu lam` is realized. This is
`lam` itself, or `lam ^ 2` when `-1/lam` is a conjugate of `lam`. -/
theorem realizes_mu :
    ∀ lam : ℝ, IsBiPerron lam → Realizes (mu lam) :=
  Full.Final.realizes_mu

/-- **Corollary 2.** Every bi-Perron number has a positive power that is realized. This is the
form of the conjecture stated by Liechti and Pankau, arXiv:2009.03647, §1, who proved it when
all conjugates are real or lie on the unit circle. -/
theorem exists_pow_realizes :
    ∀ lam : ℝ, IsBiPerron lam → ∃ k : ℕ, 1 ≤ k ∧ Realizes (lam ^ k) :=
  Full.Final.realizes_pow

/-- **Corollary 4.** Every real number field `K` is the trace field `ℚ(α + 1/α)` of some realized
stretch factor `α`. For totally real fields this is due to Pankau, arXiv:1711.06374, Theorem B. -/
theorem exists_realizes_traceField :
    ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K → ∃ α : ℝ, Realizes α ∧ traceField α = K :=
  Full.Final.realizes_traceField

end Fried
