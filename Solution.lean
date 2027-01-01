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

public import WidomContinuum.Assembly

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

@[expose] public section

namespace WidomContinuum

/-- There is an absolute constant `C` such that `W_n(K) ≤ C` for every compact connected set
`K ⊂ ℂ` with more than one point and every `n ≥ 1`. The conjunct `0 < capacity K` records
that such a set has positive capacity, so that the quotient defining `W_n(K)` is genuine. -/
theorem widom_bounded : ∃ C : ℝ, ∀ K : Set ℂ, IsCompact K → IsConnected K → K.Nontrivial →
    0 < capacity K ∧ ∀ n : ℕ, 1 ≤ n → widom K n ≤ C := Proof.main

end WidomContinuum
