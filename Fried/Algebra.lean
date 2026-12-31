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

public import Fried.Defs.Algebra

/-! Further algebraic vocabulary and the algebraic statement behind Corollary 4. -/

@[expose] public section


namespace Fried

open Polynomial

/-- No Galois conjugate lies on the unit circle. -/
def OffCircle (lam : ℝ) : Prop := ∀ z : ℂ, IsConj lam z → ‖z‖ ≠ 1

/-- The algebraic degree over `ℚ`. -/
noncomputable def degree (lam : ℝ) : ℕ := (minpoly ℚ lam).natDegree

end Fried

namespace Fried.Contract

/-- Lemma 10.2: every real number field is the trace field of a bi-Perron number `α` without
conjugates on the unit circle and with `mu α = α`. -/
def Fields : Prop :=
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K →
    ∃ α : ℝ, IsBiPerron α ∧ OffCircle α ∧ mu α = α ∧ traceField α = K

end Fried.Contract
