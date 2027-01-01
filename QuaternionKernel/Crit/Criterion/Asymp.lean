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
# Asymptotics for Proposition 20

Purely numerical core of Proposition 20. For large `X` there is a walk length `T`, polynomial
in `X`, at which the total mass allowed by the bound of Lemma 14 for an admissible family of
tests is smaller than the polynomial lower bound `T ^ (-C₃)` on the mass of good elements.
-/

@[expose] public section

namespace Crit.Criterion

open Real Filter

/-- Any fixed multiple of `log X` plus a constant is eventually below a fixed positive
multiple of `√X`. -/
theorem eventually_log_le_sqrt (K M : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop, K + M * log X ≤ d * √X := by
  have hM : 0 < |M| + 1 := by positivity
  have h1 := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (c := d / 2 / (|M| + 1)) (by positivity)
  have h2 : ∀ᶠ X : ℝ in atTop, 2 * |K| / d ≤ √X :=
    tendsto_sqrt_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with X hX hK hX1
  have hlog : 0 ≤ log X := log_nonneg hX1
  have hs : 0 ≤ √X := sqrt_nonneg X
  rw [← sqrt_eq_rpow, norm_of_nonneg hlog, norm_of_nonneg hs] at hX
  have h3 : (|M| + 1) * log X ≤ d / 2 * √X := by
    calc (|M| + 1) * log X ≤ (|M| + 1) * (d / 2 / (|M| + 1) * √X) := by gcongr
      _ = d / 2 * √X := by field_simp
  have h4 : M * log X ≤ (|M| + 1) * log X :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hlog
  have h5 : 2 * |K| ≤ √X * d := (div_le_iff₀ hd).1 hK
  linarith [le_abs_self K]

theorem le_exp_self (a : ℝ) : a ≤ exp a := by linarith [add_one_le_exp a]

/-- The exponent of `X` used for the walk length. -/
noncomputable def walkExp (A B : ℝ) : ℕ := ⌈3 * A + 2 * B + 2⌉₊

/-- The walk length attached to the scale `X`. -/
noncomputable def walkLen (A B X : ℝ) : ℕ := ⌈X ^ walkExp A B⌉₊

/-- The size parameter `kk = ⌈√X⌉` of Proposition 20. -/
noncomputable def kk (X : ℝ) : ℕ := ⌈√X⌉₊

/-- The bound of Lemma 14 for one test. -/
noncomputable def testBound (C₀ C₂ c₄ n₀ h th η : ℝ) (T : ℕ) : ℝ :=
  C₀ * th + C₂ * √(n₀ * h) * exp (-(c₄ * η ^ 2 / n₀ ^ 3) * T)

/-- The decay exponent `η² T / n₀³` is at least `X` for the chosen walk length. -/
theorem le_decay {A B X n₀ η : ℝ} (hB : 0 ≤ B) (hX16 : 16 ≤ X)
    (hn1 : 1 ≤ n₀) (hnA : n₀ ≤ X ^ A) (hη : (2 * (kk X : ℝ)) ^ (-B) ≤ η) :
    X ≤ η ^ 2 / n₀ ^ 3 * walkLen A B X := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hs4 : 4 ≤ √X := le_sqrt_of_sq_le (by linarith)
  have hss : √X * √X = X := mul_self_sqrt hX0.le
  have hk1 : √X ≤ kk X := Nat.le_ceil _
  have hk2 : (kk X : ℝ) < √X + 1 := Nat.ceil_lt_add_one (sqrt_nonneg X)
  have hk0 : 0 < 2 * (kk X : ℝ) := by linarith
  have hkX : 2 * (kk X : ℝ) ≤ X := by nlinarith
  set P := (2 * (kk X : ℝ)) ^ B with hPdef
  have hP0 : 0 < P := rpow_pos_of_pos hk0 B
  have hPX : P ≤ X ^ B := rpow_le_rpow hk0.le hkX hB
  have hηP : 1 ≤ η * P := by
    rw [rpow_neg hk0.le] at hη
    exact (inv_le_iff_one_le_mul₀ hP0).1 hη
  have hη0 : 0 < η := by
    by_contra hc
    nlinarith
  have hηX : 1 ≤ η * X ^ B := hηP.trans (mul_le_mul_of_nonneg_left hPX hη0.le)
  have hXB : 0 < X ^ B := rpow_pos_of_pos hX0 B
  have hn0 : 0 < n₀ := by linarith
  have hE : 3 * A + 2 * B + 2 ≤ (walkExp A B : ℝ) := Nat.le_ceil _
  have hT : X * (X ^ B) ^ 2 * (X ^ A) ^ 3 ≤ walkLen A B X := by
    calc X * (X ^ B) ^ 2 * (X ^ A) ^ 3 = X ^ (1 + B * 2 + A * 3) := by
          rw [rpow_add hX0, rpow_add hX0, rpow_one, rpow_mul hX0.le, rpow_mul hX0.le]
          norm_num
      _ ≤ X ^ (walkExp A B : ℝ) := rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X ^ walkExp A B := rpow_natCast _ _
      _ ≤ walkLen A B X := Nat.le_ceil _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc X * n₀ ^ 3 ≤ X * 1 ^ 2 * (X ^ A) ^ 3 := by
        rw [one_pow, mul_one]; gcongr
    _ ≤ X * (η * X ^ B) ^ 2 * (X ^ A) ^ 3 := by gcongr
    _ = η ^ 2 * (X * (X ^ B) ^ 2 * (X ^ A) ^ 3) := by ring
    _ ≤ η ^ 2 * walkLen A B X := by gcongr

/-- The numerical content of Proposition 20. For all large `X` the walk length
`T = walkLen A B X` is at least `T₁` and `X`, and there is `U ≥ 0` dominating the bound of
Lemma 14 for every admissible test, with `X ^ A * U < T ^ (-C₃)`. -/
theorem eventually_testBound_lt {A B c₁₀ C₀ C₂ c₄ : ℝ} (C₃ : ℝ) (T₁ : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc₁₀ : 0 < c₁₀) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hc₄ : 0 < c₄) :
    ∀ᶠ X : ℝ in atTop, T₁ ≤ walkLen A B X ∧ X ≤ walkLen A B X ∧ 1 ≤ walkLen A B X ∧
      ∃ U : ℝ, 0 ≤ U ∧ X ^ A * U < (walkLen A B X : ℝ) ^ (-C₃) ∧
        ∀ n₀ h th η : ℝ, 1 ≤ n₀ → n₀ ≤ X ^ A → 1 ≤ h → log h ≤ B * kk X →
          th ≤ exp (-c₁₀ * kk X) → (2 * (kk X : ℝ)) ^ (-B) ≤ η →
          testBound C₀ C₂ c₄ n₀ h th η (walkLen A B X) ≤ U := by
  set E := walkExp A B with hEdef
  have hE : 3 * A + 2 * B + 2 ≤ (E : ℝ) := Nat.le_ceil _
  have hE1 : 1 ≤ E := by
    have : (1 : ℝ) ≤ E := by linarith
    exact_mod_cast this
  set d := min c₁₀ 1 with hddef
  have hd : 0 < d := lt_min hc₁₀ one_pos
  have hd1 : d ≤ c₁₀ := min_le_left _ _
  have hd2 : d ≤ 1 := min_le_right _ _
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop (T₁ : ℝ),
    eventually_log_le_sqrt (C₀ + C₂ + |C₃| + 2) (A + |C₃| * E) hd,
    eventually_log_le_sqrt (2 * B + 1) A hc₄] with X hX16 hXT hmain hdecay
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog : 0 ≤ log X := log_nonneg hX1
  set s := √X with hsdef
  have hs4 : 4 ≤ s := le_sqrt_of_sq_le (by linarith)
  have hs0 : 0 < s := by linarith
  have hss : s * s = X := mul_self_sqrt hX0.le
  set k : ℝ := (kk X : ℝ) with hkdef
  have hk1 : s ≤ k := Nat.le_ceil _
  have hk2 : k ≤ 2 * s := by
    have : k < s + 1 := Nat.ceil_lt_add_one hs0.le
    linarith
  set T : ℝ := (walkLen A B X : ℝ) with hTdef
  have hXE : X ≤ X ^ E := le_self_pow₀ hX1 (by omega)
  have hT1 : X ^ E ≤ T := Nat.le_ceil _
  have hT2 : T ≤ 2 * X ^ E := by
    have : T < X ^ E + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hXT' : X ≤ T := hXE.trans hT1
  have hT0 : 0 < T := by linarith
  have hlogT : log T ≤ 1 + E * log X := by
    have h := log_le_log hT0 hT2
    rw [log_mul (by norm_num) (by positivity), log_pow] at h
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogT0 : 0 ≤ log T := log_nonneg (by linarith)
  have hXA : X ^ A = exp (log X * A) := rpow_def_of_pos hX0 A
  have hCT : C₃ * log T ≤ |C₃| * log T := mul_le_mul_of_nonneg_right (le_abs_self C₃) hlogT0
  have hCT2 : |C₃| * log T ≤ |C₃| * (1 + E * log X) :=
    mul_le_mul_of_nonneg_left hlogT (abs_nonneg _)
  set V := -(A * log X) - |C₃| * log T - 2 with hVdef
  have hbase : C₀ + C₂ ≤ d * s + V := by rw [hVdef]; linarith
  refine ⟨?_, hXT', ?_, exp (V + 1), (exp_pos _).le, ?_, ?_⟩
  · exact Nat.cast_le.1 (hXT.trans hXT')
  · exact Nat.cast_le (α := ℝ) |>.1 (by rw [Nat.cast_one]; exact hX1.trans hXT')
  · rw [hXA, ← exp_add, rpow_def_of_pos hT0, exp_lt_exp, hVdef]
    linarith
  intro n₀ h th η hn1 hnA hh1 hhB hth hη
  have hfirst : C₀ * th ≤ exp V := by
    have hC : C₀ ≤ exp C₀ := le_exp_self _
    calc C₀ * th ≤ C₀ * exp (-c₁₀ * k) := by gcongr
      _ ≤ exp C₀ * exp (-c₁₀ * k) := by gcongr
      _ = exp (C₀ + -c₁₀ * k) := (exp_add _ _).symm
      _ ≤ exp V := by
        rw [exp_le_exp]
        have := mul_le_mul hd1 hk1 hs0.le hc₁₀.le
        linarith
  have hsecond : C₂ * √(n₀ * h) * exp (-(c₄ * η ^ 2 / n₀ ^ 3) * T) ≤ exp V := by
    have hC : C₂ ≤ exp C₂ := le_exp_self _
    have hn0 : 0 < n₀ := by linarith
    have hh0 : 0 < h := by linarith
    have hsq : √(n₀ * h) ≤ exp (A * log X + B * k) := by
      have hnh : 1 ≤ n₀ * h := one_le_mul_of_one_le_of_one_le hn1 hh1
      calc √(n₀ * h) ≤ n₀ * h := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
        _ ≤ X ^ A * exp (B * k) := by
          gcongr
          exact (log_le_iff_le_exp hh0).1 hhB
        _ = exp (A * log X + B * k) := by rw [hXA, ← exp_add, mul_comm (log X)]
    have hdec : exp (-(c₄ * η ^ 2 / n₀ ^ 3) * T) ≤ exp (-(c₄ * X)) := by
      rw [exp_le_exp]
      have := mul_le_mul_of_nonneg_left (le_decay hB hX16 hn1 hnA hη) hc₄.le
      calc -(c₄ * η ^ 2 / n₀ ^ 3) * T = -(c₄ * (η ^ 2 / n₀ ^ 3 * T)) := by ring
        _ ≤ -(c₄ * X) := neg_le_neg this
    have hgap : A * log X + B * k + s ≤ c₄ * X := by
      have h1 : (2 * B + 1 + A * log X) * s ≤ c₄ * s * s :=
        mul_le_mul_of_nonneg_right hdecay hs0.le
      have h2 : A * log X ≤ A * log X * s :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have h3 : B * k ≤ B * (2 * s) := mul_le_mul_of_nonneg_left hk2 hB
      rw [mul_assoc c₄, hss] at h1
      linarith
    calc C₂ * √(n₀ * h) * exp (-(c₄ * η ^ 2 / n₀ ^ 3) * T)
        ≤ exp C₂ * exp (A * log X + B * k) * exp (-(c₄ * X)) := by gcongr
      _ = exp (C₂ + (A * log X + B * k) + -(c₄ * X)) := by rw [← exp_add, ← exp_add]
      _ ≤ exp V := by
        rw [exp_le_exp]
        have := mul_le_mul_of_nonneg_right hd2 hs0.le
        linarith
  calc testBound C₀ C₂ c₄ n₀ h th η (walkLen A B X) ≤ exp V + exp V := add_le_add hfirst hsecond
    _ = 2 * exp V := by ring
    _ ≤ exp 1 * exp V := by
      gcongr
      linarith [add_one_le_exp (1 : ℝ)]
    _ = exp (V + 1) := by rw [← exp_add, add_comm]

end Crit.Criterion
