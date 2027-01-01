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
public import TauCeti.NumberTheory.Chebyshev.Mertens

/-!
# Mertens' estimates for the sieve

Consequences of Mertens' second theorem (`Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le`
from TauCeti) .
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Sv

open Finset Real

/-- The sum of `1 / p` over the primes `p ≤ x`. -/
noncomputable def primeInvSum (x : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)

theorem primeInvSum_bound :
    ∃ B : ℝ, ∀ x : ℝ, 2 ≤ x → |primeInvSum x - log (log x) - B| ≤ 20 := by
  obtain ⟨B, hB⟩ := Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le
  refine ⟨B, fun x hx => (hB x hx).trans ?_⟩
  have h2 : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have h2' : log 2 < 0.7 := lt_trans log_two_lt_d9 (by norm_num)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hl : log 2 ≤ log x := log_le_log (by norm_num) hx
  rw [div_le_iff₀ (by linarith), h4]
  linarith

theorem log_pos_of_two_le {x : ℝ} (hx : 2 ≤ x) : 0 < log x := log_pos (by linarith)

/-- Mertens' second theorem on an interval. -/
theorem sum_inv_primes_le {y y' : ℝ} (hy : 2 ≤ y) (hyy : y ≤ y') (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ y ≤ p ∧ (p : ℝ) ≤ y') :
    ∑ p ∈ P, 1 / (p : ℝ) ≤ log (log y' / log y) + 41 := by
  obtain ⟨B, hB⟩ := primeInvSum_bound
  have h1 := abs_le.mp (hB y hy)
  have h2 := abs_le.mp (hB y' (hy.trans hyy))
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊y'⌋₊ := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_le_floor hyy), hp.2⟩
  have hPsub : P ⊆ insert ⌊y⌋₊ (Nat.primesLE ⌊y'⌋₊ \ Nat.primesLE ⌊y⌋₊) := fun p hp => by
    obtain ⟨hp1, hp2, hp3⟩ := hP p hp
    rw [mem_insert, mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    have : ⌊y⌋₊ ≤ p := Nat.floor_le_of_le hp2
    rcases this.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨⟨Nat.le_floor hp3, hp1⟩, fun h' => absurd h'.1 (not_le.mpr h)⟩
  have hnot : ⌊y⌋₊ ∉ Nat.primesLE ⌊y'⌋₊ \ Nat.primesLE ⌊y⌋₊ := by
    simp only [mem_sdiff, Nat.mem_primesLE]; tauto
  have h3 : ∑ p ∈ P, 1 / (p : ℝ) ≤
      ∑ p ∈ insert ⌊y⌋₊ (Nat.primesLE ⌊y'⌋₊ \ Nat.primesLE ⌊y⌋₊), 1 / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity
  rw [sum_insert hnot, sum_sdiff_eq_sub hsub] at h3
  have hfl : (2 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hy)
  have h4 : 1 / ((⌊y⌋₊ : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  rw [log_div (log_pos_of_two_le (hy.trans hyy)).ne' (log_pos_of_two_le hy).ne']
  unfold primeInvSum at h1 h2
  linarith

/-- The bound `Λ₀` on the mass of a block `[y, y²]`. -/
theorem sum_two_div_primes_le {y : ℝ} (hy : 2 ≤ y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ y ≤ p ∧ (p : ℝ) ≤ y ^ 2) :
    ∑ p ∈ P, 2 / (p : ℝ) ≤ 90 := by
  have h := sum_inv_primes_le hy (by nlinarith : y ≤ y ^ 2) P hP
  have hl := log_pos_of_two_le hy
  rw [log_pow, mul_div_cancel_right₀ _ hl.ne'] at h
  push_cast at h
  have h2 : log 2 ≤ 2 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : ∑ p ∈ P, 2 / (p : ℝ) = 2 * ∑ p ∈ P, 1 / (p : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]; linarith

/-- A crude bound on partial sums of `1 / n²`. -/
theorem sum_inv_sq_le (P : Finset ℕ) (hP : ∀ n ∈ P, 2 ≤ n) :
    ∑ n ∈ P, 1 / (n : ℝ) ^ 2 ≤ 1 := by
  have key : ∀ N : ℕ, ∑ n ∈ Ico 2 (N + 2), 1 / (n : ℝ) ^ 2 ≤ 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show N + 1 + 2 = N + 2 + 1 by ring, sum_Ico_succ_top (by omega)]
      push_cast
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have : 1 / ((N : ℝ) + 2) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  refine (sum_le_sum_of_subset_of_nonneg (t := Ico 2 (P.sup id + 2)) (fun n hn => ?_)
    fun _ _ _ => by positivity).trans ((key _).trans ?_)
  · rw [mem_Ico]
    have : n ≤ P.sup id := le_sup (f := id) hn
    exact ⟨hP n hn, by omega⟩
  · have : (0 : ℝ) ≤ 1 / (((P.sup id : ℕ) : ℝ) + 1) := by positivity
    linarith

theorem inv_one_sub_le_exp {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1 / 2) :
    (1 - g)⁻¹ ≤ exp (g + 2 * g ^ 2) := by
  have hpos : 0 < 1 - g := by linarith
  refine le_trans ?_ (add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

/-- Products of `(1 - g p)` are bounded below exponentially in the mass of `g`. -/
theorem exp_le_prod_one_sub (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2) :
    exp (-(2 * ∑ p ∈ P, g p)) ≤ ∏ p ∈ P, (1 - g p) := by
  rw [exp_neg, mul_sum, exp_sum]
  have hpos : 0 < ∏ p ∈ P, (1 - g p) := prod_pos fun p hp => by linarith [(hg p hp).2]
  rw [inv_le_iff_one_le_mul₀ (prod_pos fun _ _ => exp_pos _), ← prod_mul_distrib]
  refine one_le_prod₀ fun p hp => ?_
  obtain ⟨h0, h1⟩ := hg p hp
  have hpos : 0 < 1 - g p := by linarith
  have h := inv_one_sub_le_exp h0 h1
  have h' : exp (g p + 2 * g p ^ 2) ≤ exp (2 * g p) := exp_le_exp.mpr (by nlinarith)
  have := h.trans h'
  rw [inv_le_iff_one_le_mul₀ hpos] at this
  linarith

/-- Upper bound for `∏ (1 - g p)⁻¹` when `g p ≤ r / p`. -/
theorem prod_inv_one_sub_le {y y' : ℝ} (hy : 5 ≤ y) (hyy : y ≤ y') (r : ℕ) (hr : r ≤ 2)
    (P : Finset ℕ) (g : ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime ∧ y ≤ p ∧ (p : ℝ) ≤ y')
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ r / p) :
    ∏ p ∈ P, (1 - g p)⁻¹ ≤ exp 100 * (log y' / log y) ^ r := by
  have hy2 : 2 ≤ y := by linarith
  have hl := log_pos_of_two_le hy2
  have hl' := log_pos_of_two_le (hy2.trans hyy)
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hloc : ∀ p ∈ P, (1 - g p)⁻¹ ≤ exp (r * (1 / (p : ℝ)) + 8 * (1 / (p : ℝ) ^ 2)) := by
    intro p hp
    obtain ⟨h0, h1⟩ := hg p hp
    have hp5 : (5 : ℝ) ≤ p := hy.trans (hP p hp).2.1
    have hp0 : (0 : ℝ) < p := by linarith
    have hhalf : g p ≤ 1 / 2 := h1.trans (by rw [div_le_iff₀ hp0]; linarith)
    refine (inv_one_sub_le_exp h0 hhalf).trans (exp_le_exp.mpr ?_)
    have hsq : g p ^ 2 ≤ (2 / (p : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h0 (h1.trans (div_le_div_of_nonneg_right hr2 hp0.le)) 2
    have e1 : (r : ℝ) * (1 / p) = r / p := by ring
    have e2 : 8 * (1 / (p : ℝ) ^ 2) = 2 * (2 / (p : ℝ)) ^ 2 := by ring
    rw [e1, e2]; linarith
  have hnn : ∀ p ∈ P, 0 ≤ (1 - g p)⁻¹ := by
    intro p hp
    have hp5 : (5 : ℝ) ≤ p := hy.trans (hP p hp).2.1
    have : g p ≤ 1 / 2 := (hg p hp).2.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
    exact inv_nonneg.mpr (by linarith)
  refine (prod_le_prod₀ hnn hloc).trans ?_
  rw [← exp_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := sum_inv_primes_le hy2 hyy P hP
  have h2 := sum_inv_sq_le P fun p hp => (hP p hp).1.two_le
  have h3 := mul_le_mul_of_nonneg_left h1 hr0
  calc exp _ ≤ exp (100 + r * log (log y' / log y)) := exp_le_exp.mpr (by nlinarith)
    _ = _ := by rw [exp_add, exp_nat_mul, exp_log (div_pos hl' hl)]

/-- Lower bound for `∏ (1 - g p)` when `g p ≤ r / p` on `[y, y']`. -/
theorem le_prod_one_sub {y y' : ℝ} (hy : 5 ≤ y) (hyy : y ≤ y') (r : ℕ) (hr : r ≤ 2)
    (P : Finset ℕ) (g : ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime ∧ y ≤ p ∧ (p : ℝ) ≤ y')
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ r / p) :
    exp (-100) * (log y / log y') ^ r ≤ ∏ p ∈ P, (1 - g p) := by
  have h := prod_inv_one_sub_le hy hyy r hr P g hP hg
  rw [prod_inv_distrib] at h
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  have hpos : 0 < ∏ p ∈ P, (1 - g p) := prod_pos fun p hp => by
    have hp5 : (5 : ℝ) ≤ p := hy.trans (hP p hp).2.1
    have : g p ≤ 1 / 2 := (hg p hp).2.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
    linarith
  have hl := log_pos_of_two_le (by linarith : 2 ≤ y)
  have hl' := log_pos_of_two_le (by linarith : 2 ≤ y')
  have : exp (-100) * (log y / log y') ^ r = (exp 100 * (log y' / log y) ^ r)⁻¹ := by
    rw [mul_inv, ← exp_neg, ← inv_pow, inv_div]
  rw [this]
  exact inv_le_of_inv_le₀ hpos h

/-- Upper bound for `∏_{p < y} (1 - 1 / p)`. -/
theorem exists_prod_primesBelow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) ≤ C / log y := by
  obtain ⟨B, hB⟩ := primeInvSum_bound
  refine ⟨exp (21 - B), exp_pos _, fun y hy => ?_⟩
  have h1 := abs_le.mp (hB y hy)
  have hl := log_pos_of_two_le hy
  have hinv : ∀ p ∈ Nat.primesBelow ⌈y⌉₊, 0 ≤ 1 - 1 / (p : ℝ) := fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h2 : primeInvSum y ≤ (∑ p ∈ Nat.primesBelow ⌈y⌉₊, 1 / (p : ℝ)) + 1 := by
    have hsub : Nat.primesLE ⌊y⌋₊ ⊆ insert ⌊y⌋₊ (Nat.primesBelow ⌈y⌉₊) := fun p hp => by
      rw [Nat.mem_primesLE] at hp
      rw [mem_insert, Nat.mem_primesBelow]
      have := Nat.floor_le_ceil y
      rcases hp.1.eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hp.2⟩
    have hfl : (2 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hy)
    have h4 : 1 / ((⌊y⌋₊ : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    by_cases hm : ⌊y⌋₊ ∈ Nat.primesBelow ⌈y⌉₊
    · rw [insert_eq_of_mem hm]; linarith
    · rw [sum_insert hm]; linarith
  calc ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ Nat.primesBelow ⌈y⌉₊, exp (-(1 / (p : ℝ))) :=
        prod_le_prod₀ hinv fun p _ => by linarith [add_one_le_exp (-(1 / (p : ℝ)))]
    _ = exp (-∑ p ∈ Nat.primesBelow ⌈y⌉₊, 1 / (p : ℝ)) := by rw [← exp_sum, sum_neg_distrib]
    _ ≤ exp (21 - B - log (log y)) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_sub, exp_log hl]

/-- The completely multiplicative function `n ↦ 1 / n`. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

/-- A finite sum of `1 / n` over numbers composed of the primes in `P` is at most the
corresponding Euler product. -/
theorem sum_inv_le_prod (P F : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hF : ∀ n ∈ F, n ≠ 0 ∧ n.primeFactors ⊆ P) :
    ∑ n ∈ F, 1 / (n : ℝ) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := invHom) (fun {p} hp => by
      have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ this) P).2
  rw [filter_true_of_mem hP] at h
  simp only [one_div]
  change ∑ n ∈ F, invHom n ≤ ∏ p ∈ P, (1 - invHom p)⁻¹
  rw [← sum_subtype_of_mem invHom (p := fun n => n ∈ Nat.factoredNumbers P)
    fun n hn => Nat.mem_factoredNumbers_of_primeFactors_subset (hF n hn).1 (hF n hn).2]
  exact sum_le_hasSum _ (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg _)) h

end PlaneLib.Sv
