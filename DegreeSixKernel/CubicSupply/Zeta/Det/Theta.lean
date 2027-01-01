/-
Original code: Peter W. Murphy, The Boundaries of Class (2026),
https://github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CubicSupply.Zeta.Det.Numerics
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
-- Adapted from github.com/DrMurphyIsIn/boundaries-of-class (commit d7d82c36, Apache-2.0), file ELEM/Primes/Theta.lean.
-- Changes: module and namespace names, linter options.
-- This file was also given a `module` header and its declarations were made public.

/-!
# Chebyshev's bound in the form `θ(x) < (3/2) x`

Mathlib proves `θ x ≤ log 4 * x` (`Chebyshev.theta_le_log4_mul_x`, from the primorial bound
`primorial_le_four_pow`). With `log 4 < 3/2` this gives the strict bound used by the
elementary companion (twinheterodox/tenth-discriminant, companions/elementary, commit
64694aae), Lemma 2.
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Zeta.Det.Primes

open Real Finset

/-- Chebyshev's bound with the companion's constant: `θ(x) < (3/2) x` for `x > 0`. -/
theorem theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

/-- A sum of `log p` over a set of primes at most `n` is at most `θ(n)`. -/
theorem sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

/-- A sum of `log p` over a set of primes at most `n`, `n ≥ 1`, is below `(3/2) n`. -/
theorem sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end CubicSupply.Zeta.Det.Primes
end
