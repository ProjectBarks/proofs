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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Choice of parameters for the count
-/

set_option autoImplicit false

namespace CountCover.Cnt

/-- The numerical conditions for one cell, with `N = q ^ 30` and `ρ = 1 / q ^ 20`. -/
theorem num_cell {A q H θ P : ℝ} (hA : 1 ≤ A) (hq : A + 2 ≤ q) (hH : q ^ 100 ≤ H)
    (hθ : 1 ≤ θ) (hθq : θ ≤ q ^ 2) (hP : 1 ≤ P) (hPq : P ≤ q) :
    0 < 1 / q ^ 20 ∧ 1 / q ^ 20 ≤ 1 ∧ P ≤ q ^ 30 * (1 / q ^ 20) ∧
      A * (θ * (P * q ^ 30)) ^ 2 ≤ H ∧
      A * (1 / q ^ 20 * θ + θ * (P * q ^ 30) / H) ≤ 1 ∧
      (P * θ) ^ 7 * (1 / q ^ 20 * θ + θ * (P * q ^ 30) / H) ^ 2 ≤ 1 / q := by
  have q2 : 2 ≤ q := by linarith
  have q1 : 1 ≤ q := by linarith
  have q0 : 0 < q := by linarith
  have pw : ∀ {m n : ℕ}, m ≤ n → q ^ m ≤ q ^ n := fun h => pow_le_pow_right₀ q1 h
  have H0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have Aq : A ≤ q := by linarith
  have L : θ * (P * q ^ 30) ≤ q ^ 33 := by
    calc _ ≤ q ^ 2 * (q * q ^ 30) := by gcongr
      _ = _ := by ring
  have d : θ * (P * q ^ 30) / H ≤ 1 / q ^ 18 := by
    rw [div_le_div_iff₀ H0 (by positivity), one_mul]
    calc _ ≤ q ^ 33 * q ^ 18 := by gcongr
      _ = q ^ 51 := by ring
      _ ≤ H := (pw (by norm_num)).trans hH
  have r : 1 / q ^ 20 * θ ≤ 1 / q ^ 18 := by
    calc _ ≤ 1 / q ^ 20 * q ^ 2 := by gcongr
      _ = _ := by field_simp
  have s : 1 / q ^ 20 * θ + θ * (P * q ^ 30) / H ≤ 1 / q ^ 17 := by
    refine le_trans (add_le_add r d) ?_
    calc 1 / q ^ 18 + 1 / q ^ 18 = 2 / q ^ 18 := by ring
      _ ≤ q / q ^ 18 := by gcongr
      _ = _ := by field_simp
  have s0 : 0 ≤ 1 / q ^ 20 * θ + θ * (P * q ^ 30) / H := by positivity
  have l0 : 0 ≤ θ * (P * q ^ 30) := by positivity
  generalize 1 / q ^ 20 * θ + θ * (P * q ^ 30) / H = e at *
  generalize θ * (P * q ^ 30) = l at *
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · exact (div_le_one (by positivity)).2 (one_le_pow₀ q1)
  · rw [mul_one_div, le_div_iff₀ (by positivity)]
    calc P * q ^ 20 ≤ q * q ^ 20 := by gcongr
      _ = q ^ 21 := by ring
      _ ≤ _ := pw (by norm_num)
  · calc A * l ^ 2 ≤ q * (q ^ 33) ^ 2 := by gcongr
      _ = q ^ 67 := by ring
      _ ≤ H := (pw (by norm_num)).trans hH
  · calc A * e ≤ q * (1 / q ^ 17) := by gcongr
      _ ≤ q ^ 17 * (1 / q ^ 17) := by gcongr; exact le_self_pow₀ q1 (by norm_num)
      _ = 1 := mul_one_div_cancel (by positivity)
  · calc (P * θ) ^ 7 * e ^ 2 ≤ (q * q ^ 2) ^ 7 * (1 / q ^ 17) ^ 2 := by gcongr
      _ = 1 / q ^ 13 := by field_simp
      _ ≤ 1 / q := one_div_le_one_div_of_le q0 (le_self_pow₀ q1 (by norm_num))

end CountCover.Cnt
end
