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

public import TernaryKernel.Core.Defs

/-! # The mass criterion -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Sup

noncomputable section

open Finset Real Filter CoreLib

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

/-- A fixed-parameter form of the criterion. -/
theorem noCover_of_mass {Γ : Type} [Group Γ] {μ : Γ →₀ ℝ} (hμ : ∀ g, 0 ≤ μ g)
    {good : Set Γ} {c C₃ c₃ X L T : ℝ} {a : ℕ} (hC₃ : 0 < C₃) (hc₃ : 0 < c₃) (hX : 0 < X)
    (heq : ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr →
      ∀ Ev : Set Q, mass μ (pr ⁻¹' Ev) ≤
        Nat.card Ev / Nat.card Q + C₃ * (Nat.card Q : ℝ) ^ a * X ^ (-c₃))
    (hm : c ≤ mass μ good) (hlt : (1 + C₃) * exp (-T) < c) (hL : a * L + T ≤ c₃ * log X) :
    NoCover good L T := by
  intro Q _ _ pr hpr Inv hQ hInv hsub
  have h1 := heq Q pr hpr Inv
  have h2 := mass_mono hμ hsub
  have hQ0 : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos
  have h4 : (Nat.card Inv : ℝ) / Nat.card Q ≤ exp (-T) := by rwa [div_le_iff₀ hQ0]
  have h5 : (Nat.card Q : ℝ) ^ a * X ^ (-c₃) ≤ exp (-T) := by
    rw [← exp_log hQ0, rpow_def_of_pos hX, ← exp_nat_mul, ← exp_add, exp_le_exp]
    have := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) a)
    linarith
  have := mul_le_mul_of_nonneg_left h5 hC₃.le
  rw [mul_assoc] at h1
  linarith

/-- A power of `v` just above `x`. -/
theorem exists_pow_near {v : ℕ} (hv : 1 < v) {x : ℝ} (hx : 0 ≤ x) :
    ∃ m : ℕ, x ≤ (v : ℝ) ^ m ∧ (v : ℝ) ^ m ≤ v * x + 1 := by
  have hv' : (1 : ℝ) < v := by exact_mod_cast hv
  have hex : ∃ m : ℕ, x ≤ (v : ℝ) ^ m :=
    (pow_unbounded_of_one_lt x hv').imp fun _ h ↦ h.le
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hv0 : (0 : ℝ) ≤ v * x := by positivity
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, pow_zero]; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have := not_le.1 (Nat.find_min hex (m := k) (by omega))
  rw [hk, pow_succ']
  have := mul_le_mul_of_nonneg_left this.le (Nat.cast_nonneg (α := ℝ) v)
  linarith

/-- The abstract supply statement. -/
theorem supply_abs {Γ : Type} [Group Γ] {p v : ℕ} (hp : 1 < p) (hv : 1 < v)
    (good : ℕ → Set Γ) (hmono : ∀ {m n}, m ≤ n → good m ⊆ good n)
    {μ : ℕ → Γ →₀ ℝ} (hμ : ∀ J g, 0 ≤ μ J g)
    (heq : Equidistributes (fun J ↦ ((p ^ J : ℕ) : ℝ)) μ)
    (hmass : ∀ κ : ℝ, 0 < κ → ∃ (c C : ℝ), 0 < c ∧ ∀ᶠ J : ℕ in atTop, ∃ lv : ℕ,
      (v : ℝ) ^ lv ≤ C * (J : ℝ) ^ κ ∧ c ≤ mass (μ J) (good lv))
    (k0 : ℕ) (C D : ℝ) (e : ℕ) :
    ∀ᶠ T in atTop, ∃ lv : ℕ, k0 < lv ∧ C * T ≤ (v : ℝ) ^ lv ∧
      NoCover (good lv) (D * ((v : ℝ) ^ lv) ^ e) T := by
  obtain ⟨C₃, c₃, a, hC₃, hc₃, heq⟩ := heq
  -- scale: `J = N ^ (e + 2)`, `κ = 1 / (e + 2)`
  set n : ℕ := e + 2 with hn
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨c, C', hc, hmass⟩ := hmass (1 / n) (by positivity)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hv' : (1 : ℝ) < v := by exact_mod_cast hv
  have hlp : 0 < log p := log_pos hp'
  set K : ℝ := |C'| + v * |C| + 1 + (v : ℝ) ^ (k0 + 1) with hK
  have hK0 : 0 < K := by positivity
  have htend : Tendsto (fun T : ℝ ↦ ⌈T⌉₊ ^ n) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp tendsto_nat_ceil_atTop
  filter_upwards [htend.eventually (heq.and hmass), eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((a * |D| * K ^ e + 1) / (c₃ * log p)),
    eventually_pow_lt_exp (1 + C₃) 0 hc] with T ⟨hE, lv, hlv, hm⟩ hT hT2 hlt
  set N : ℕ := ⌈T⌉₊ with hN
  have hTN : T ≤ N := Nat.le_ceil T
  have hN1 : (1 : ℝ) ≤ N := hT.trans hTN
  have hN0 : (0 : ℝ) < N := by linarith
  have hJ : ((N ^ n : ℕ) : ℝ) ^ (1 / (n : ℝ)) = N := by
    rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul hN0.le, mul_one_div_cancel hn0.ne', rpow_one]
  rw [hJ] at hlv
  obtain ⟨m, hm1, hm2⟩ := exists_pow_near hv (x := |C| * N) (by positivity)
  refine ⟨max lv (max m (k0 + 1)), by omega, ?_, ?_⟩
  · calc C * T ≤ |C| * N := (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans
          (mul_le_mul_of_nonneg_left hTN (abs_nonneg C))
      _ ≤ (v : ℝ) ^ m := hm1
      _ ≤ _ := pow_le_pow_right₀ hv'.le (le_max_of_le_right (le_max_left _ _))
  have hup : (v : ℝ) ^ max lv (max m (k0 + 1)) ≤ K * N := by
    have a1 : (v : ℝ) ^ lv ≤ |C'| * N :=
      hlv.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN0.le)
    have a2 : (0 : ℝ) ≤ (v : ℝ) ^ (k0 + 1) := by positivity
    have a3 : (0 : ℝ) ≤ v * |C| := by positivity
    have a4 := abs_nonneg C'
    have a5 : K * N = |C'| * N + v * (|C| * N) + N + (v : ℝ) ^ (k0 + 1) * N := by rw [hK]; ring
    have a6 : (v : ℝ) ^ (k0 + 1) ≤ (v : ℝ) ^ (k0 + 1) * N := le_mul_of_one_le_right a2 hN1
    have a7 : 0 ≤ |C'| * N := by positivity
    have a8 : 0 ≤ (v : ℝ) * (|C| * N) := by positivity
    rcases max_choice lv (max m (k0 + 1)) with h | h <;> rw [h]
    · linarith
    rcases max_choice m (k0 + 1) with h | h <;> rw [h] <;> linarith
  have hL : D * ((v : ℝ) ^ max lv (max m (k0 + 1))) ^ e ≤ |D| * K ^ e * (N : ℝ) ^ e := by
    rw [mul_assoc, ← mul_pow]
    exact (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hup e) (abs_nonneg D))
  refine noCover_of_mass (hμ _) hC₃ hc₃ (by positivity) hE
    (hm.trans (mass_mono (hμ _) (hmono (le_max_left _ _)))) ?_ ?_
  · rw [pow_zero, mul_one] at hlt
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos T)]; exact hlt
  · rw [Nat.cast_pow, log_pow, Nat.cast_pow]
    rw [div_le_iff₀ (by positivity)] at hT2
    have b1 : (N : ℝ) ^ (e + 1) ≤ (N : ℝ) ^ n := pow_le_pow_right₀ hN1 (by omega)
    have b2 : (N : ℝ) ≤ (N : ℝ) ^ (e + 1) := le_self_pow₀ hN1 e.succ_ne_zero
    have b3 := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) a)
    have b4 : (a * |D| * K ^ e + 1) * (N : ℝ) ^ (e + 1) ≤
        N * (c₃ * log p) * (N : ℝ) ^ (e + 1) :=
      mul_le_mul_of_nonneg_right (hT2.trans (by gcongr)) (by positivity)
    have b5 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ c₃ * log p by positivity)
    have b6 : (a : ℝ) * (|D| * K ^ e * (N : ℝ) ^ e) ≤
        a * |D| * K ^ e * (N : ℝ) ^ (e + 1) := by
      rw [pow_succ, mul_assoc (a : ℝ), mul_assoc (a : ℝ)]
      gcongr; exact le_mul_of_one_le_right (by positivity) hN1
    have b7 : (N : ℝ) ^ n = N * (N : ℝ) ^ (e + 1) := by rw [pow_succ']
    rw [b7] at b5 ⊢
    linarith

end

end ShellLib.Sup
