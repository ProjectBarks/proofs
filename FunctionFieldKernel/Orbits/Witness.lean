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

public import FunctionFieldKernel.Orbits.Power
public import FunctionFieldKernel.Defs.Two

/-!
# Integrality of elements of `K(√F)`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OrbitCount

open KernelCore

open IsDedekindDomain WithZero Polynomial

noncomputable section

variable {K : Type} [Field K] [FFld K]

/-- `x + y ω`. -/
def ev {A : Type} [Ring A] [_root_.Algebra K A] (ω : A) (s : K × K) : A := algebraMap K A s.1 + s.2 • ω

/-- Powers preserve integrality of the trace. -/
theorem qpow_trace_le (v : Valuation K ℤᵐ⁰) {F : K} {s : K × K}
    (hs : s.1 ^ 2 - F * s.2 ^ 2 = 1) (ht : v (2 * s.1) ≤ 1) (n : ℕ) :
    v (2 * (qpow F s n).1) ≤ 1 ∧ v (2 * (qpow F s (n + 1)).1) ≤ 1 := by
  induction n with
  | zero =>
    rw [qpow_one]
    refine ⟨?_, ht⟩
    simpa [qpow] using natCast_le_one' v 2
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e : 2 * (qpow F s (n + 1 + 1)).1 =
        2 * s.1 * (2 * (qpow F s (n + 1)).1) - 2 * (qpow F s n).1 := by
      rw [qpow, qpow]; simp only [qmul]
      linear_combination (-2 * (qpow F s n).1) * hs
    rw [e]
    exact v.map_sub_le (by rw [map_mul]; exact mul_le_one' ht ih.2) ih.1

theorem isIntegral_quad {L : Type} [Field L] [FFld L] [_root_.Algebra K L] {z : L} (t n : OInt K)
    (h : z * z = algebraMap K L t * z - algebraMap K L n) : IsIntegral (OInt K) z := by
  refine ⟨X ^ 2 - (C t * X - C n), by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  rw [sq, h, sub_eq_zero]; rfl

end

end OrbitCount
