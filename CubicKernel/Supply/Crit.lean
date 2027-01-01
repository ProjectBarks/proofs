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

public import CubicKernel.Base
public import CubicKernel.Interface

@[expose] public section

/-! # The mass criterion -/

set_option linter.all false

namespace CubicKernel.Arith.Sup

open NumberField Module Finset Real Filter CubicKernel.Defs CubicKernel.Core

noncomputable section

section Mass

variable {Γ : Type} {μ : Γ →₀ ℝ}

theorem mass_nonneg (hμ : ∀ g, 0 ≤ μ g) (A : Set Γ) : 0 ≤ mass μ A :=
  sum_nonneg fun g _ => by split_ifs; exacts [hμ g, le_rfl]

theorem mass_mono (hμ : ∀ g, 0 ≤ μ g) {A B : Set Γ} (h : A ⊆ B) : mass μ A ≤ mass μ B :=
  sum_le_sum fun g _ => by
    by_cases hg : g ∈ A
    · simp [hg, h hg]
    · simp only [hg, ↓reduceIte]; split_ifs; exacts [hμ g, le_rfl]

/-- Masses of pairwise disjoint subsets add up to at most the mass of the ambient set. -/
theorem sum_mass_le {ι : Type} (hμ : ∀ g, 0 ≤ μ g) (S : Finset ι) (A : ι → Set Γ) {B : Set Γ}
    (hsub : ∀ i ∈ S, A i ⊆ B)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, ∀ g, g ∈ A i → g ∈ A j → i = j) :
    ∑ i ∈ S, mass μ (A i) ≤ mass μ B := by
  classical
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  by_cases h : ∃ i ∈ S, g ∈ A i
  · obtain ⟨i, hi, hg⟩ := h
    rw [sum_eq_single_of_mem i hi fun j hj hji => by
      simp [show g ∉ A j from fun h => hji (hdisj j hj i hi g h hg)]]
    simp [hg, hsub i hi hg]
  · push Not at h
    rw [sum_eq_zero fun i hi => by simp [h i hi]]
    split_ifs; exacts [hμ g, le_rfl]

end Mass

/-- `K T^k < c exp T` for large `T`. -/
theorem eventually_pow_lt_exp (K : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, K * T ^ k < c * exp T := by
  filter_upwards [(tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul K |>.eventually_lt_const
    (show K * 0 < c by simpa using hc)] with T hT
  rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos T)] at hT
  exact hT

/-- The criterion: an equidistributing measure giving the sets `good v` total mass
`≫ (log X)^(-k)` yields `NoCover`. -/
theorem noCover_of_mass {Γ ι : Type} [Group Γ] {s : Finset ι} (hs : s.Nonempty)
    {good : ι → Set Γ} {μ : ℝ → Γ →₀ ℝ} (hμ : ∀ X g, 0 ≤ μ X g) (heq : Equidistributes μ)
    {c : ℝ} {k : ℕ} (hc : 0 < c)
    (hmass : ∀ᶠ X in atTop, c / log X ^ k ≤ ∑ v ∈ s, mass (μ X) (good v)) :
    NoCover s good := by
  intro C₅ hC₅
  obtain ⟨C₃, c₃, a, hC₃, hc₃, heq⟩ := heq
  set n : ℕ := ⌈C₅⌉₊ with hn
  set K : ℝ := (a + 1) / c₃ with hK
  have hK0 : 0 < K := by positivity
  have hm : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have htend : Tendsto (fun T : ℝ => exp (K * T ^ (n + 1))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_pow_atTop n.succ_ne_zero).const_mul_atTop hK0)
  filter_upwards [htend.eventually (heq.and hmass), eventually_ge_atTop (1 : ℝ),
    eventually_pow_lt_exp (s.card * (1 + C₃) * K ^ k) ((n + 1) * k) hc] with T ⟨hE, hM⟩ hT hlt
  rw [log_exp] at hM
  have hT0 : 0 < T := by linarith
  obtain ⟨v, hv, hmax⟩ := exists_max_image s (fun v => mass (μ (exp (K * T ^ (n + 1)))) (good v)) hs
  refine ⟨v, hv, fun Q _ _ pr hpr Inv hQ hInv hsub => ?_⟩
  have h1 := hE Q pr hpr Inv
  have h2 := mass_mono (hμ (exp (K * T ^ (n + 1)))) hsub
  have h3 : ∑ w ∈ s, mass (μ (exp (K * T ^ (n + 1)))) (good w) ≤
      s.card * mass (μ (exp (K * T ^ (n + 1)))) (good v) := by
    simpa using sum_le_card_nsmul s _ _ hmax
  have hQ0 : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos
  have h4 : (Nat.card Inv : ℝ) / Nat.card Q ≤ exp (-T) := by rwa [div_le_iff₀ hQ0]
  have hTn : T ^ C₅ ≤ T ^ n := by
    rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hT (Nat.le_ceil C₅)
  have h5 : (Nat.card Q : ℝ) ^ a * exp (K * T ^ (n + 1)) ^ (-c₃) ≤ exp (-T) := by
    rw [← exp_log hQ0, ← exp_nat_mul, ← exp_mul, ← exp_add, exp_le_exp]
    have e1 : K * T ^ (n + 1) * -c₃ = -((a + 1) * (T ^ n * T)) := by
      rw [hK, pow_succ]; field_simp
    have e2 : T ^ n ≤ T ^ n * T := le_mul_of_one_le_right (by positivity) hT
    have e3 : T ≤ T ^ n * T := le_mul_of_one_le_left hT0.le (one_le_pow₀ hT)
    have e4 : (a : ℝ) * log (Nat.card Q) ≤ a * (T ^ n * T) :=
      mul_le_mul_of_nonneg_left (hQ.trans (hTn.trans e2)) (by positivity)
    rw [e1]; linarith
  have h6 : mass (μ (exp (K * T ^ (n + 1)))) (good v) ≤ (1 + C₃) * exp (-T) := by
    have := mul_le_mul_of_nonneg_left h5 hC₃.le
    rw [mul_assoc] at h1
    linarith
  have h7 : c / (K * T ^ (n + 1)) ^ k ≤ s.card * ((1 + C₃) * exp (-T)) :=
    hM.trans (h3.trans (mul_le_mul_of_nonneg_left h6 hm.le))
  rw [div_le_iff₀ (by positivity), exp_neg] at h7
  have h8 : c * exp T ≤ s.card * (1 + C₃) * K ^ k * T ^ ((n + 1) * k) := by
    calc c * exp T ≤ _ * exp T := mul_le_mul_of_nonneg_right h7 (exp_pos T).le
      _ = s.card * (1 + C₃) * K ^ k * T ^ ((n + 1) * k) * ((exp T)⁻¹ * exp T) := by
        rw [mul_pow, ← pow_mul]; ring
      _ = _ := by rw [inv_mul_cancel₀ (exp_pos T).ne', mul_one]
  linarith

end

end CubicKernel.Arith.Sup
