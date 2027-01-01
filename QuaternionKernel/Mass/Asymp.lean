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
# Asymptotics for Proposition 19

Comparisons between polynomial and exponential functions of the walk length `T`.
-/

@[expose] public section

namespace QuaternionKernel.Mass

open Real Filter

/-- A constant is eventually below `T`. -/
theorem eventually_le_cast (K : ℝ) : ∀ᶠ T : ℕ in atTop, K ≤ (T : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop K

/-- Any fixed multiple of a fixed power of `T` is eventually below `a exp (b T)`. -/
theorem eventually_pow_le_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (K : ℝ) (k : ℕ) :
    ∀ᶠ T : ℕ in atTop, K * (T : ℝ) ^ k ≤ a * exp (b * T) := by
  have hK : 0 < |K| + 1 := by positivity
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (r := exp b) (one_lt_exp_iff.2 hb)).bound (c := a / (|K| + 1)) (by positivity)
  filter_upwards [h] with T hT
  have h0 : (0 : ℝ) ≤ (T : ℝ) ^ k := by positivity
  rw [norm_of_nonneg h0, norm_of_nonneg (by positivity), ← exp_nat_mul, mul_comm (T : ℝ) b,
    div_mul_eq_mul_div, le_div_iff₀ hK] at hT
  have : K * (T : ℝ) ^ k ≤ (|K| + 1) * (T : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) h0
  linarith

/-- Exponential growth of a quantity `S` in `T`, with a two-sided bound. -/
structure Growth where
  /-- `a exp (b T) ≤ S`. -/
  a : ℝ
  b : ℝ
  /-- `S ≤ exp (B T)`. -/
  B : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  B_pos : 0 < B

/-- `S` lies in the exponential range at `T`. -/
def Growth.Holds (G : Growth) (T : ℕ) (S : ℝ) : Prop :=
  G.a * exp (G.b * T) ≤ S ∧ S ≤ exp (G.B * T)

theorem Growth.Holds.pos {G : Growth} {T : ℕ} {S : ℝ} (h : G.Holds T S) : 0 < S :=
  lt_of_lt_of_le (mul_pos G.a_pos (exp_pos _)) h.1

/-- Logarithms of quantities polynomially comparable to `S` are `O(T)`. -/
theorem Growth.Holds.log_le {G : Growth} {T : ℕ} {S x C : ℝ} (h : G.Holds T S) (hC : 0 < C)
    (hx : 0 < x) (n : ℕ) (hxS : x ≤ C * S ^ n) : log x ≤ log C + n * G.B * T := by
  have hS := h.pos
  calc log x ≤ log (C * exp (G.B * T) ^ n) :=
        log_le_log hx (hxS.trans (by gcongr; exact h.2))
    _ = log C + n * G.B * T := by
        rw [log_mul hC.ne' (by positivity), log_pow, log_exp]; ring

theorem Growth.eventually (G : Growth) (K : ℝ) (k : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ S, G.Holds T S → K * (T : ℝ) ^ k ≤ S := by
  filter_upwards [eventually_pow_le_exp G.a_pos G.b_pos K k] with T hT S hS
  exact hT.trans hS.1

/-- If `S ≤ D T^m X`, then eventually any fixed multiple of a power of `T` is below `X`. -/
theorem Growth.eventually_le (G : Growth) (K D : ℝ) (k m : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ S X : ℝ, G.Holds T S → S ≤ D * (T : ℝ) ^ m * X → 0 ≤ X →
      K * (T : ℝ) ^ k ≤ X := by
  filter_upwards [G.eventually ((|D| + 1) * (|K| + 1)) (k + m), eventually_ge_atTop 1] with
    T hT hT1 S X hS hX hX0
  have hD : 0 < |D| + 1 := by positivity
  have h1 : (|D| + 1) * (T : ℝ) ^ m * ((|K| + 1) * (T : ℝ) ^ k) ≤
      (|D| + 1) * (T : ℝ) ^ m * X := by
    calc _ = (|D| + 1) * (|K| + 1) * (T : ℝ) ^ (k + m) := by rw [pow_add]; ring
      _ ≤ S := hT S hS
      _ ≤ D * (T : ℝ) ^ m * X := hX
      _ ≤ _ := by gcongr; linarith [le_abs_self D]
  exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)).trans
    (le_of_mul_le_mul_left h1 (by positivity))

/-- The same with `X ^ η` for any fixed `η > 0`. -/
theorem Growth.eventually_le_rpow (G : Growth) (K D : ℝ) (k m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ S X : ℝ, G.Holds T S → S ≤ D * (T : ℝ) ^ m * X → 0 ≤ X →
      K * (T : ℝ) ^ k ≤ X ^ η := by
  set n : ℕ := ⌈1 / η⌉₊ + 1 with hn
  have hnη : 1 ≤ η * n := by
    have : 1 / η ≤ n := by
      rw [hn]; push_cast; linarith [Nat.le_ceil (1 / η)]
    rw [div_le_iff₀ hη] at this; linarith
  set K' : ℝ := |K| + 1 with hK'
  have hK1 : 1 ≤ K' := by rw [hK']; linarith [abs_nonneg K]
  filter_upwards [G.eventually_le (K' ^ n) D (k * n) m, eventually_ge_atTop 1] with
    T hT hT1 S X hS hX hX0
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  set B : ℝ := K' * (T : ℝ) ^ k with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hT1')
  have hBX : B ^ n ≤ X := by
    rw [hB, mul_pow, ← pow_mul]; exact hT S X hS hX hX0
  calc K * (T : ℝ) ^ k ≤ B :=
        mul_le_mul_of_nonneg_right (by rw [hK']; linarith [le_abs_self K]) (by positivity)
    _ = B ^ (1 : ℝ) := (rpow_one B).symm
    _ ≤ B ^ (η * n) := rpow_le_rpow_of_exponent_le hB1 hnη
    _ = (B ^ n) ^ η := by
        rw [mul_comm, rpow_mul (by linarith), rpow_natCast]
    _ ≤ X ^ η := rpow_le_rpow (by positivity) hBX hη.le

/-- A lower bound `κ / T ^ k` gives a lower bound `T ^ (-(k+1))` for large `T`. -/
theorem eventually_rpow_neg_le {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ∀ᶠ T : ℕ in atTop, (T : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ κ / (T : ℝ) ^ k := by
  filter_upwards [eventually_le_cast (1 / κ), eventually_ge_atTop 1] with T hT hT1
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  rw [rpow_neg hT0.le, rpow_natCast, pow_succ, ← one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  have : 1 ≤ κ * T := by rw [div_le_iff₀ hκ] at hT; linarith
  have hk : (0 : ℝ) < (T : ℝ) ^ k := by positivity
  nlinarith

/-- Every real exponent is dominated by a natural one. -/
theorem exists_nat_exponent (C : ℝ) :
    ∃ k : ℕ, ∀ T : ℕ, 1 ≤ T → (T : ℝ) ^ C ≤ (T : ℝ) ^ k :=
  ⟨⌈C⌉₊, fun T hT => by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hT) (Nat.le_ceil C)⟩

/-- The form of `Crit.Supply` from a polynomial bound. -/
theorem supply_of_poly {L : Type*} {size : L → ℝ} {mass : ℕ → L → ℝ}
    (h : ∀ k : ℕ, ∃ (κ : ℝ) (e : ℕ), 0 < κ ∧ ∀ᶠ T : ℕ in atTop, ∀ l : L,
      size l ≤ (T : ℝ) ^ k → κ / (T : ℝ) ^ e ≤ mass T l) :
    ∀ C₁ : ℝ, ∃ (C₃ : ℝ) (T₁ : ℕ), ∀ T : ℕ, T₁ ≤ T → ∀ l : L,
      size l ≤ (T : ℝ) ^ C₁ → (T : ℝ) ^ (-C₃) ≤ mass T l := by
  intro C₁
  obtain ⟨k, hk⟩ := exists_nat_exponent C₁
  obtain ⟨κ, e, hκ, h⟩ := h k
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    ((h.and (eventually_rpow_neg_le hκ e)).and (eventually_ge_atTop 1))
  refine ⟨((e + 1 : ℕ) : ℝ), T₁, fun T hT l hl => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hT₁ T hT
  exact h2.trans (h1 l (hl.trans (hk T h3)))

end QuaternionKernel.Mass
