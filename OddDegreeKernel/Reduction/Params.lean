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

public import OddDegreeKernel.Reduction.Basic

/-! Choice of the parameters separating the main body from the cusp. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

open Filter

/-- A positive power eventually beats any constant. -/
lemma ev_le_rpow {s : ℝ} (hs : 0 < s) (c : ℝ) : ∀ᶠ X : ℝ in atTop, c ≤ X ^ s :=
  (tendsto_rpow_atTop hs).eventually_ge_atTop c

/-- Choice of the exponent `s`. -/
lemma exists_params {θ p₁ K c₁ c₂ : ℝ} (hθ : 0 < θ) (hp : 0 < p₁) (hK : 0 < K) (h1 : 0 < c₁)
    (h2 : 0 < c₂) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ X : ℝ in atTop, 1 ≤ X ^ s ∧ (X ^ s) ^ (-3 : ℝ) ≤ 1 ∧
      (X ^ s) ^ 2 * (X ^ s) ^ (-3 : ℝ) ≤ c₁ ∧
      K * ((X ^ s) ^ (-3 : ℝ)) ^ (-p₁) ≤ c₂ * X / (X ^ s) ^ 2 := by
  set s := 1 / (2 * (3 * p₁ + 2)) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s * (3 * p₁ + 2) = 1 / 2 := by rw [hs]; field_simp
  refine ⟨s, hs0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), ev_le_rpow hs0 (1 / c₁),
    ev_le_rpow (s := 1 / 2) (by norm_num) (K / c₂)] with X hX ha hb
  have hX0 : 0 < X := by linarith
  have ht : 1 ≤ X ^ s := Real.one_le_rpow hX hs0.le
  have ht0 : 0 < X ^ s := by linarith
  have e3 : (X ^ s) ^ (-3 : ℝ) = ((X ^ s) ^ 3)⁻¹ := by
    rw [Real.rpow_neg ht0.le]; norm_cast
  refine ⟨ht, ?_, ?_, ?_⟩
  · rw [e3]; exact inv_le_one_of_one_le₀ (one_le_pow₀ ht)
  · rw [e3, show (X ^ s) ^ 2 * ((X ^ s) ^ 3)⁻¹ = 1 / X ^ s by field_simp, div_le_comm₀ ht0 h1]
    exact ha
  · rw [← Real.rpow_mul ht0.le, le_div_iff₀ (by positivity), ← Real.rpow_natCast (X ^ s) 2,
      mul_assoc, ← Real.rpow_add ht0, ← Real.rpow_mul hX0.le,
      show s * (-3 * -p₁ + ((2 : ℕ) : ℝ)) = 1 / 2 by rw [← hs1]; push_cast; ring]
    have : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hX0]; norm_num
    rw [div_le_iff₀ h2] at hb
    calc K * X ^ (1 / 2 : ℝ) ≤ X ^ (1 / 2 : ℝ) * c₂ * X ^ (1 / 2 : ℝ) := by gcongr
      _ = c₂ * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [this]

/-- The cusp contribution is eventually small. -/
lemma ev_cusp {θ s W : ℝ} (hθ : 0 < θ) (hs : 0 < s) (hW : 0 < W) (K : ℝ) (P : ℕ) :
    ∀ᶠ X : ℝ in atTop, K * (X ^ ((P : ℝ) + θ * s / 2) * (X ^ s) ^ (-θ)) ≤ W * X ^ P := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), ev_le_rpow (s := θ * s / 2) (by positivity)
    (K / W)] with X hX h
  have hX0 : 0 < X := by linarith
  have e : X ^ ((P : ℝ) + θ * s / 2) * (X ^ s) ^ (-θ) * X ^ (θ * s / 2) = X ^ P := by
    rw [← Real.rpow_mul hX0.le, ← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_natCast]
    congr 1; ring
  rw [div_le_iff₀ hW] at h
  rw [← e]
  have : 0 ≤ X ^ ((P : ℝ) + θ * s / 2) * (X ^ s) ^ (-θ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h this]

end
end Inputs.BB
