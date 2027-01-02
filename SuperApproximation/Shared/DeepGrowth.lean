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

public import SuperApproximation.Return.CoverLift
public import SuperApproximation.Bounded.ModelKernels

/-!
# From exact covers to growth at large exponents
-/

@[expose] public section

set_option linter.all false

namespace Shared

/-- Exact covers at large exponents give growth at large exponents. -/
theorem deepGrowth_of_cover {Γ : Type} [Group Γ] {F : Set ℕ} {K : ℕ → Subgroup Γ} {N : ℕ}
    {Ω : Finset Γ} (hF : KFam F K N) (hG : DeepCover Ω F K) : DeepGrowth Ω F K := by
  intro τ hτ
  have ht0 : 0 < τ / (N + 1) := by positivity
  obtain ⟨ε, hε, C, L₀, N₀, hG⟩ := hG _ ht0
  refine ⟨ε, hε, C, L₀, N₀, fun q hq hN l hl hL A hA => ?_⟩
  obtain ⟨l', e, ⟨⟨r, rfl⟩, hc⟩, he, h3, h4⟩ := hG q hq hN l hl hL A hA
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (hF.pos q hq)
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (hF.pos q hq)
  have hlF := hF.mem_of_dvd hq hl.1
  have hl0 := hF.pos _ hlF
  have hl'0 : 0 < l' := Nat.pos_of_ne_zero fun h => by simp [h] at hl0
  rw [Nat.mul_div_cancel_left _ hl'0] at hc
  have hf := hF.mem_of_dvd hlF (dvd_mul_right l' r)
  have hr := hF.mem_of_dvd hlF (dvd_mul_left r l')
  have heF := hF.mem_of_dvd hf he
  have := hF.fin _ hf
  have := hF.fin _ heF
  have := hF.fin _ hlF
  have hl'r : (0 : ℝ) < l' := Nat.cast_pos.2 hl'0
  have h5 : (e : ℝ) * r ≤ (q : ℝ) ^ (τ / (N + 1)) := by
    refine le_of_mul_le_mul_right ?_ hl'r
    push_cast at h3
    linarith
  have h6 : ((e : ℝ) * r) ^ N ≤ (q : ℝ) ^ τ := by
    calc ((e : ℝ) * r) ^ N ≤ ((q : ℝ) ^ (τ / (N + 1))) ^ N := by gcongr
      _ = (q : ℝ) ^ (τ / (N + 1) * N) := by rw [Real.rpow_mul hq0.le, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith)
  have h7 : ((K (l' * r)).index : ℝ) ≤
      ((e : ℝ) * r) ^ N * kcard (K (l' * r)) (ball (A : Set Γ) C) := by
    calc ((K (l' * r)).index : ℝ) ≤ (K l').index * (K r).index := hF.index_mul_le hlF hc
      _ ≤ ((e : ℝ) ^ N * kcard (K l') (ball (A : Set Γ) C)) * (r : ℝ) ^ N :=
        mul_le_mul (ProductTheory.Ret.index_le_mul_kcard.trans (mul_le_mul (hF.index_le heF)
          (ProductTheory.Ret.kcard_le_of_covers h4) kcard_nonneg (by positivity))) (hF.index_le hr)
          (by positivity) (mul_nonneg (by positivity) kcard_nonneg)
      _ ≤ ((e : ℝ) ^ N * kcard (K (l' * r)) (ball (A : Set Γ) C)) * (r : ℝ) ^ N := by
        gcongr
        exact kcard_le_kcard_of_le (hF.anti _ hlF _ (dvd_mul_right _ _))
      _ = _ := by rw [mul_pow]; ring
  have h8 := h7.trans (mul_le_mul_of_nonneg_right h6 kcard_nonneg)
  rw [Real.rpow_neg hq0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hq0 _)]
  exact h8

theorem deep_of_cover (h : DeepCoverC) : DeepC := fun q₀ d Ω M =>
  deepGrowth_of_cover (Expansion.mfam M) (h q₀ d Ω M)

end Shared
