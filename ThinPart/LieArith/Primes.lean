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

public import ThinPart.LieArith.Regulator
public import ThinPart.LieArith.Different

@[expose] public section

set_option linter.all false

/-!
# Sets of prime ideals and the index bound

* A constant factor per prime in a finite set `P` of prime ideals is absorbed by
  `e^{B d} (∏ N q) ^ ε` (used in Propositions 6.4 and 7.1).
* The number of prime divisors of a nonzero ideal `I` is at most `log N I / log 2`.
* The bound `I ≤ e^{C d} Δ_k^{ι + ε} N_ℓ^{1/2 + ε} Π^ε` for the index of Lemma 3.1(2).
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField Module Finset Real Ideal

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

theorem two_le_norm {q : Ideal (𝓞 K)} (hq : Prime q) : (2 : ℝ) ≤ absNorm q := by
  exact_mod_cast two_le_absNorm hq

theorem log_norm_nonneg {q : Ideal (𝓞 K)} (hq : Prime q) : 0 ≤ log (absNorm q) :=
  log_nonneg (one_le_two.trans (two_le_norm hq))

/-- `c #P ≤ B [K:ℚ] + ε ∑_{q ∈ P} log N q`. -/
theorem mul_card_primes_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type*) [Field K] [NumberField K] (P : Finset (Ideal (𝓞 K))),
      (∀ q ∈ P, Prime q) → c * P.card ≤ B * finrank ℚ K + ε * ∑ q ∈ P, log (absNorm q) := by
  set c' := max c 0
  have hc' : 0 ≤ c' := le_max_right _ _
  set M := exp (c' / ε)
  have hM : 0 < M := exp_pos _
  have hz := rzeta_nonneg 2
  refine ⟨c' * M ^ 2 * rzeta 2, by positivity, fun K _ _ P hP => ?_⟩
  have hpt : ∀ q ∈ P, c ≤ c' * M ^ 2 * wt 2 q + ε * log (absNorm q) := fun q hq => by
    have h2 := two_le_norm (hP q hq)
    have hl := log_norm_nonneg (hP q hq)
    have hw := wt_nonneg 2 q
    refine (le_max_left c 0).trans ?_
    rcases le_total (M : ℝ) (absNorm q) with h | h
    · have : c' / ε ≤ log (absNorm q) := (le_log_iff_exp_le (by linarith)).2 h
      rw [div_le_iff₀ hε] at this
      have : 0 ≤ c' * M ^ 2 * wt 2 q := by positivity
      linarith
    · have : 1 ≤ M ^ 2 * wt 2 q := by
        rw [wt, rpow_two, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_left₀ (by linarith) h 2
      nlinarith
  calc c * P.card = ∑ _q ∈ P, c := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ P, (c' * M ^ 2 * wt 2 q + ε * log (absNorm q)) := sum_le_sum hpt
    _ = c' * M ^ 2 * ∑ q ∈ P, wt 2 q + ε * ∑ q ∈ P, log (absNorm q) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ c' * M ^ 2 * (finrank ℚ K * rzeta 2) + ε * ∑ q ∈ P, log (absNorm q) := by
        gcongr; exact sum_wt_primes_le one_lt_two P hP
    _ = _ := by ring

/-- The sum of `log N q` over distinct prime divisors of `I ≠ 0` is at most `log N I`. -/
theorem sum_log_norm_le {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (P : Finset (Ideal (𝓞 K)))
    (hP : ∀ q ∈ P, Prime q ∧ q ∣ I) : ∑ q ∈ P, log (absNorm q) ≤ log (absNorm I) := by
  have hd : ∏ q ∈ P, q ∣ I := prod_primes_dvd _ (fun q hq => (hP q hq).1) fun q hq => (hP q hq).2
  have h1 := map_dvd absNorm hd
  rw [map_prod] at h1
  have hI0 : 0 < absNorm I := Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.1 hI)
  have hpos : ∀ q ∈ P, (absNorm q : ℝ) ≠ 0 := fun q hq => by
    have := two_le_norm (hP q hq).1; positivity
  rw [← log_prod hpos, ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos h1 hI0))
    (Nat.cast_le.2 (Nat.le_of_dvd hI0 h1))

theorem card_primes_le_log {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (P : Finset (Ideal (𝓞 K)))
    (hP : ∀ q ∈ P, Prime q ∧ q ∣ I) : P.card * log 2 ≤ log (absNorm I) := by
  refine le_trans ?_ (sum_log_norm_le hI P hP)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun q hq => log_le_log two_pos (two_le_norm (hP q hq).1)

/-- A constant factor per prime divisor of `I ≠ 0` costs `e^{B d} (N I)^ε`. -/
theorem mul_card_divisors_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K))
      (P : Finset (Ideal (𝓞 K))), I ≠ ⊥ → (∀ q ∈ P, Prime q ∧ q ∣ I) →
      c * P.card ≤ B * finrank ℚ K + ε * log (absNorm I) := by
  obtain ⟨B, hB, h⟩ := mul_card_primes_le c hε
  refine ⟨B, hB, fun K _ _ I P hI hP => (h K P fun q hq => (hP q hq).1).trans ?_⟩
  gcongr
  exact sum_log_norm_le hI P hP

/-- Logarithmic form of the class number bound. -/
theorem log_classNumber_le {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type*) [Field K] [NumberField K],
      log (classNumber K) ≤ B * finrank ℚ K + (1 / 2 + ε) * log (dsc K) := by
  obtain ⟨C, hC, h⟩ := classNumber_le hε
  refine ⟨max (log C) 0, le_max_right _ _, fun K _ _ => ?_⟩
  have hD := dsc_pos (K := K)
  have h0 : (0 : ℝ) < classNumber K := Nat.cast_pos.2 Fintype.card_pos
  have h' : (classNumber K : ℝ) ≤ C ^ finrank ℚ K * dsc K ^ (1 / 2 + ε) := h K
  refine (log_le_log h0 h').trans ?_
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow hD, mul_comm (finrank ℚ K : ℝ)]
  gcongr
  exact le_max_left _ _

/-- The index bound in the form used in Proposition 7.1. Here `ℓ/k` has degree at most `m`,
`P` is any finite set of primes of `k` (the set `S_U`), `R` is a set of primes of `k` whose
norms multiply to at most `N_ℓ`, and `I ≤ C ^ (d + #P + #R) h_ℓ`. -/
theorem log_index_le (c : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k ℓ : Type*) [Field k] [NumberField k] [Field ℓ] [NumberField ℓ]
      [Algebra k ℓ], finrank k ℓ ≤ m → ∀ (P R : Finset (Ideal (𝓞 k))) (I : ℝ),
      (∀ q ∈ P, Prime q) → (∀ q ∈ R, Prime q) →
      ∑ q ∈ R, log (absNorm q) ≤ log (relDisc k ℓ) → 0 < I →
      log I ≤ c * (finrank ℚ k + P.card + R.card) + log (classNumber ℓ) →
      log I ≤ B * finrank ℚ k + (finrank k ℓ / 2 + ε) * log (dsc k) +
        (1 / 2 + ε) * log (relDisc k ℓ) + ε * ∑ q ∈ P, log (absNorm q) := by
  have hε' : 0 < ε / (2 * (m + 1)) := by positivity
  obtain ⟨B₁, hB₁, h₁⟩ := mul_card_primes_le c (half_pos hε)
  obtain ⟨B₂, hB₂, h₂⟩ := log_classNumber_le hε'
  refine ⟨max c 0 + 2 * B₁ + B₂ * m, by positivity,
    fun k ℓ _ _ _ _ _ hm P R I hP hR hRN hI h => ?_⟩
  have a1 := h₁ k P hP
  have a2 := h₁ k R hR
  have a3 := h₂ ℓ
  rw [log_dsc_eq (k := k)] at a3
  have hdeg : (finrank ℚ ℓ : ℝ) = finrank ℚ k * finrank k ℓ := by
    rw [← finrank_mul_finrank ℚ k ℓ]; push_cast; rfl
  rw [hdeg] at a3
  have hm' : (finrank k ℓ : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hD : 0 ≤ log (dsc k) := log_nonneg one_le_dsc
  have hN : 0 ≤ log (relDisc k ℓ) := log_nonneg one_le_relDisc
  have hS : 0 ≤ ∑ q ∈ P, log (absNorm q) := sum_nonneg fun q hq => log_norm_nonneg (hP q hq)
  have e1 : ε / (2 * (m + 1)) * (m + 1) = ε / 2 := by field_simp
  have e2 : ε / (2 * (m + 1)) * finrank k ℓ ≤ ε := by nlinarith
  have e3 : ε / (2 * (m + 1)) ≤ ε / 2 := by nlinarith
  have f1 := mul_le_mul_of_nonneg_right e2 hD
  have f2 := mul_le_mul_of_nonneg_right e3 hN
  have f3 : c * finrank ℚ k ≤ max c 0 * finrank ℚ k :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hd
  have f4 : B₂ * (finrank ℚ k * finrank k ℓ) ≤ B₂ * (finrank ℚ k * m) := by gcongr
  have f5 := mul_le_mul_of_nonneg_left hRN (half_pos hε).le
  have f6 := mul_nonneg hε.le hS
  linarith

/-- The variant `I ≤ C ^ (d + #P) h_k ^ 2` for inner type `D_{2m}`. -/
theorem log_index_le_sq (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : Type*) [Field k] [NumberField k] (P : Finset (Ideal (𝓞 k)))
      (I : ℝ), (∀ q ∈ P, Prime q) →
      log I ≤ c * (finrank ℚ k + P.card) + 2 * log (classNumber k) →
      log I ≤ B * finrank ℚ k + (1 + ε) * log (dsc k) + ε * ∑ q ∈ P, log (absNorm q) := by
  obtain ⟨B₁, hB₁, h₁⟩ := mul_card_primes_le c hε
  obtain ⟨B₂, hB₂, h₂⟩ := log_classNumber_le (half_pos hε)
  refine ⟨max c 0 + B₁ + 2 * B₂, by positivity, fun k _ _ P I hP h => ?_⟩
  have f3 : c * finrank ℚ k ≤ max c 0 * finrank ℚ k :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  linarith [h₁ k P hP, h₂ k]

end

end LieArith
