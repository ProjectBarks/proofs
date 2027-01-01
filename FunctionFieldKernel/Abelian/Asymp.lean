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

public import Mathlib

/-!
# Asymptotics for Proposition 17

Numerical core of the criterion allowing levels and indices of size `exp(ε X)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace AbelianLayer

open Real Filter

/-- `K + M log X ≤ d X` for large `X`. -/
theorem eventually_log_le (K M : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop, K + M * log X ≤ d * X := by
  have hM : 0 < |M| + 1 := by positivity
  filter_upwards [(isLittleO_log_id_atTop).bound (c := d / 2 / (|M| + 1)) (by positivity),
    eventually_ge_atTop (2 * K / d), eventually_ge_atTop (1 : ℝ)] with X hX hK hX1
  have hlog : 0 ≤ log X := log_nonneg hX1
  rw [id, norm_of_nonneg hlog, norm_of_nonneg (by linarith)] at hX
  have h3 : (|M| + 1) * log X ≤ d / 2 * X := by
    calc (|M| + 1) * log X ≤ (|M| + 1) * (d / 2 / (|M| + 1) * X) := by gcongr
      _ = d / 2 * X := by field_simp
  have h4 : M * log X ≤ (|M| + 1) * log X :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hlog
  have h5 : 2 * K ≤ X * d := (div_le_iff₀ hd).1 hK
  linarith

theorem le_exp' (a : ℝ) : a ≤ exp a := by linarith [add_one_le_exp a]

/-- The bound of Lemma 15 for one test. -/
noncomputable def testBound (C₀ C₂ c₄ n₀ h θ η : ℝ) (T : ℕ) : ℝ :=
  C₀ * θ + C₂ * √(n₀ * h) * exp (-c₄ * η ^ 2 / n₀ ^ 3 * T)

/-- The lower bound of Proposition 16 for the mass of good elements at a level whose
logarithm is `L`. -/
noncomputable def supplyBound (C₃ L : ℝ) (T : ℕ) : ℝ := exp (-C₃ * (L + log T))

/-- The decay exponent for a long enough walk. -/
theorem le_decay {X d n₀ η W T : ℝ} {E : ℕ} (hX1 : 1 ≤ X) (hE : 2 * d + 2 ≤ (E : ℝ))
    (hn1 : 1 ≤ n₀) (hn : n₀ ≤ W) (hη : X ^ (-d) ≤ η) (hT : W ^ 3 * X ^ E ≤ T) :
    X ^ 2 ≤ η ^ 2 / n₀ ^ 3 * T := by
  have hX0 : 0 < X := by linarith
  have hn0 : 0 < n₀ := by linarith
  have hW0 : 0 < W := by linarith
  have hXd : 0 < X ^ d := rpow_pos_of_pos hX0 d
  rw [rpow_neg hX0.le] at hη
  have hη1 : 1 ≤ η * X ^ d := (inv_le_iff_one_le_mul₀ hXd).1 hη
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hXE : X ^ 2 * (X ^ d) ^ 2 ≤ X ^ E := by
    rw [← rpow_natCast X 2, ← rpow_natCast (X ^ d) 2, ← rpow_mul hX0.le, ← rpow_add hX0,
      ← rpow_natCast X E]
    exact rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  calc X ^ 2 * n₀ ^ 3 = X ^ 2 * 1 ^ 2 * n₀ ^ 3 := by ring
    _ ≤ X ^ 2 * (η * X ^ d) ^ 2 * W ^ 3 := by gcongr
    _ = η ^ 2 * (W ^ 3 * (X ^ 2 * (X ^ d) ^ 2)) := by ring
    _ ≤ η ^ 2 * (W ^ 3 * X ^ E) := by gcongr
    _ ≤ η ^ 2 * T := mul_le_mul_of_nonneg_left hT (sq_nonneg _)

/-- Bounding one test. -/
theorem testBound_le {C₀ C₂ c₄ n₀ h θ η A B D V : ℝ} {T : ℕ} (hC₀ : 0 ≤ C₀)
    (hn1 : 1 ≤ n₀) (h1 : 1 ≤ h) (hθ : θ ≤ exp (-A)) (hnh : n₀ * h ≤ exp B)
    (hD : D ≤ c₄ * (η ^ 2 / n₀ ^ 3 * T)) (hV1 : C₀ - A ≤ V) (hV2 : C₂ + B - D ≤ V) :
    testBound C₀ C₂ c₄ n₀ h θ η T ≤ exp (V + 1) := by
  have hfirst : C₀ * θ ≤ exp V := by
    calc C₀ * θ ≤ C₀ * exp (-A) := mul_le_mul_of_nonneg_left hθ hC₀
      _ ≤ exp C₀ * exp (-A) := mul_le_mul_of_nonneg_right (le_exp' _) (exp_pos _).le
      _ ≤ exp V := by rw [← exp_add, exp_le_exp]; linarith
  have hsecond : C₂ * √(n₀ * h) * exp (-c₄ * η ^ 2 / n₀ ^ 3 * T) ≤ exp V := by
    have hnh1 : 1 ≤ n₀ * h := one_le_mul_of_one_le_of_one_le hn1 h1
    have hsq : √(n₀ * h) ≤ exp B := (sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩).trans hnh
    have hex : exp (-c₄ * η ^ 2 / n₀ ^ 3 * T) ≤ exp (-D) := by
      rw [exp_le_exp, show -c₄ * η ^ 2 / n₀ ^ 3 * (T : ℝ) = -(c₄ * (η ^ 2 / n₀ ^ 3 * T)) by ring]
      linarith
    calc _ ≤ exp C₂ * exp B * exp (-D) := by
          gcongr
          exact le_exp' _
      _ ≤ exp V := by rw [← exp_add, ← exp_add, exp_le_exp]; linarith
  calc testBound C₀ C₂ c₄ n₀ h θ η T ≤ exp V + exp V := add_le_add hfirst hsecond
    _ = 2 * exp V := by ring
    _ ≤ exp 1 * exp V := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1 : ℝ)])
        (exp_pos _).le
    _ = exp (V + 1) := by rw [← exp_add, add_comm]

/-- **Numerical core of Proposition 17.** Tests have `θ ≤ exp(-a X)`, `log |Q| ≤ b X` and
`η ≥ X^(-d)`; levels have logarithm at most `ε X`, and the index and the number of tests
are at most `exp(ε X)`. -/
theorem exists_eps {ε₁ C₃ a b d C₀ C₂ c₄ : ℝ} (T₁ : ℕ) (hε₁ : 0 < ε₁) (hC₃ : 0 ≤ C₃)
    (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hc₄ : 0 < c₄) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∃ T : ℕ, T₁ ≤ T ∧ 1 ≤ T ∧ ε * X ≤ ε₁ * T ∧
      ∃ U : ℝ, 0 ≤ U ∧ (∀ L, L ≤ ε * X → exp (ε * X) * U < supplyBound C₃ L T) ∧
        ∀ n₀ h θ η : ℝ, 1 ≤ n₀ → n₀ ≤ exp (ε * X) → 1 ≤ h → log h ≤ b * X →
          θ ≤ exp (-a * X) → X ^ (-d) ≤ η → testBound C₀ C₂ c₄ n₀ h θ η T ≤ U := by
  set ε := min ε₁ (a / 2 / (4 * C₃ + 1)) with hεdef
  have hε : 0 < ε := lt_min hε₁ (by positivity)
  have hε1 : ε ≤ ε₁ := min_le_left _ _
  have hε2 : (4 * C₃ + 1) * ε ≤ a / 2 := by
    have := min_le_right ε₁ (a / 2 / (4 * C₃ + 1))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  set E : ℕ := ⌈2 * d⌉₊ + 2 with hEdef
  have hE : 2 * d + 2 ≤ (E : ℝ) := by
    rw [hEdef]; push_cast; linarith [Nat.le_ceil (2 * d)]
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (T₁ : ℝ),
    eventually_log_le (C₀ + C₂ + C₃ + 2) (C₃ * E) (half_pos ha),
    eventually_ge_atTop ((b + 2 * a) / c₄)] with X hX1 hXT hlog hXc
  have hX0 : 0 < X := by linarith
  have hlog0 : 0 ≤ log X := log_nonneg hX1
  have hεX : 0 ≤ ε * X := by positivity
  set W := exp (3 * (ε * X) + E * log X) with hWdef
  have hW : W = exp (ε * X) ^ 3 * X ^ E := by
    rw [hWdef, exp_add, exp_nat_mul, exp_log hX0, ← exp_nat_mul]; norm_num
  have hWX : X ≤ W := by
    rw [hW]
    calc X ≤ X ^ E := le_self_pow₀ hX1 (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_exp hεX))
  set T : ℕ := ⌈W⌉₊
  have hT1 : W ≤ T := Nat.le_ceil _
  have hXT2 : X ≤ T := hWX.trans hT1
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : log T ≤ 3 * (ε * X) + E * log X + 1 := by
    have h2 : (T : ℝ) ≤ exp 1 * W := by
      have : (T : ℝ) < W + 1 := Nat.ceil_lt_add_one (exp_pos _).le
      nlinarith [add_one_le_exp (1 : ℝ)]
    have := log_le_log hT0 h2
    rw [hWdef, ← exp_add, log_exp] at this
    linarith
  set V := -(ε * X) - C₃ * (4 * (ε * X) + E * log X + 1) - 2 with hVdef
  have hbase : C₀ + C₂ ≤ a * X + V := by
    have := mul_le_mul_of_nonneg_right hε2 hX0.le
    rw [hVdef]; nlinarith
  refine ⟨T, Nat.cast_le.1 (hXT.trans hXT2), ?_, mul_le_mul hε1 hXT2 hX0.le hε₁.le, exp (V + 1), (exp_pos _).le,
    fun L hL => ?_, ?_⟩
  · exact Nat.cast_le (α := ℝ) |>.1 (by rw [Nat.cast_one]; linarith)
  · rw [supplyBound, ← exp_add, exp_lt_exp, hVdef]
    have := mul_le_mul_of_nonneg_left (add_le_add hL hlogT) hC₃
    linarith
  intro n₀ h θ η hn1 hn h1 hh hθ hη
  have hh0 : 0 < h := by linarith
  rw [neg_mul] at hθ
  refine testBound_le (B := ε * X + b * X) (D := ε * X + b * X + a * X) hC₀ hn1 h1 hθ ?_ ?_
    (by linarith) (by linarith)
  · rw [exp_add]
    exact mul_le_mul hn ((log_le_iff_le_exp hh0).1 hh) hh0.le (exp_pos _).le
  · have h1' : b + 2 * a ≤ X * c₄ := (div_le_iff₀ hc₄).1 hXc
    have h2' : ε ≤ a := by nlinarith
    calc ε * X + b * X + a * X ≤ a * X + b * X + a * X := by
          linarith [mul_le_mul_of_nonneg_right h2' hX0.le]
      _ = (b + 2 * a) * X := by ring
      _ ≤ X * c₄ * X := mul_le_mul_of_nonneg_right h1' hX0.le
      _ = c₄ * X ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_decay hX1 hE hn1 hn hη (hW ▸ hT1)) hc₄.le

end AbelianLayer
