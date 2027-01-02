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

public import SuperApproximation.Affine.Kernels

/-!
# Two independent pieces of the return trip `AffRetC`
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Shared

/-- Uniqueness of `p`-power roots of matrices that are unipotent modulo a large prime `p`:
if `a ^ p ^ E ≡ b ^ p ^ E` modulo `p ^ (E + m)` then `a ≡ b` modulo `p ^ m`. The matrices
`a'`, `b'` are inverses. -/
def RootC : Prop := ∀ q₀ d : ℕ, ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p →
  ∀ a a' b b' : Expansion.SMat q₀ d, a * a' = 1 → b * b' = 1 →
    Expansion.Dv p ((a - 1) ^ d) → Expansion.Dv p ((b - 1) ^ d) → ∀ E m : ℕ,
    Expansion.Dv (p ^ (E + m)) (a ^ p ^ E - b ^ p ^ E) → Expansion.Dv (p ^ m) (a - b)

/-- Every multiple of a fixed `c₀` is realized as a pure vector modulo every `q`. -/
def VecFillC : Prop := ForAff fun {q₀ _ _} M => ∃ c₀ : ℕ, 0 < c₀ ∧
  ∀ q ∈ moduli q₀, ∀ w : Fin M.n → ℤ, ∃ g, M.IsVec q (fun i => (c₀ : ℚ) * w i) g

end ProductTheory.Ret
