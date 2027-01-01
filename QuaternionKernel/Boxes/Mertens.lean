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

public import QuaternionKernel.Boxes.Euler
public import QuaternionKernel.Ham.Sieve.Mertens

/-!
# Mertens' estimates for prime ideals
-/

@[expose] public section

namespace QuaternionKernel.Boxes

open NumberField Ideal Finset Real IsDedekindDomain Module

variable {K : Type*} [Field K] [NumberField K]

/-- The rational prime below a prime ideal. -/
noncomputable def ratPrime (q : HeightOneSpectrum (𝓞 K)) : ℕ := (absNorm q.asIdeal).minFac

theorem ratPrime_spec (q : HeightOneSpectrum (𝓞 K)) :
    ∃ n, 0 < n ∧ (ratPrime q : 𝓞 K) ∈ q.asIdeal ∧ (ratPrime q).Prime ∧
      absNorm q.asIdeal = ratPrime q ^ n := by
  obtain ⟨p, n, hn, hp, hpr, he⟩ := exists_prime_and_absNorm_eq_pow q.asIdeal
  have : ratPrime q = p := by
    unfold ratPrime; rw [he]; exact hpr.pow_minFac hn.ne'
  rw [this]; exact ⟨n, hn, hp, hpr, he⟩

theorem ratPrime_prime (q : HeightOneSpectrum (𝓞 K)) : (ratPrime q).Prime :=
  (ratPrime_spec q).choose_spec.2.2.1

theorem ratPrime_le (q : HeightOneSpectrum (𝓞 K)) : ratPrime q ≤ absNorm q.asIdeal :=
  Nat.minFac_le (by have := two_le_absNorm_prime q; omega)

/-- At most `[K : ℚ]` prime ideals lie above a rational prime. -/
theorem card_le_finrank_of_ratPrime {p : ℕ} (hp : p.Prime)
    (P : Finset (HeightOneSpectrum (𝓞 K))) (hP : ∀ q ∈ P, ratPrime q = p) :
    P.card ≤ finrank ℚ K := by
  have hdvd : ∏ q ∈ P, q.asIdeal ∣ span {(p : 𝓞 K)} := by
    refine prod_dvd_of_coprime (fun a _ b _ hab => HeightOneSpectrum.isCoprime_of_ne a b hab)
      fun q hq => dvd_span_singleton.mpr ?_
    obtain ⟨_, _, h, _⟩ := ratPrime_spec q
    rwa [hP q hq] at h
  have h := map_dvd absNorm hdvd
  rw [absNorm_span_natCast, RingOfIntegers.rank, map_prod] at h
  have hle := Nat.le_of_dvd (pow_pos hp.pos _) h
  refine (Nat.pow_le_pow_iff_right hp.one_lt).mp (le_trans ?_ hle)
  rw [← prod_const]
  exact prod_le_prod fun q hq => hP q hq ▸ ratPrime_le q

/-- Sums over prime ideals are controlled by sums over the rational primes below them. -/
theorem sum_le_finrank_mul_sum (P : Finset (HeightOneSpectrum (𝓞 K)))
    (f : HeightOneSpectrum (𝓞 K) → ℝ) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p)
    (hf : ∀ q ∈ P, f q ≤ g (ratPrime q)) :
    ∑ q ∈ P, f q ≤ finrank ℚ K * ∑ p ∈ P.image ratPrime, g p := by
  refine (sum_le_sum hf).trans ?_
  rw [sum_comp g ratPrime, mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨q, _, rfl⟩ := mem_image.mp hp
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_finrank_of_ratPrime
    (ratPrime_prime q) _ fun r hr => (mem_filter.mp hr).2)) (hg _)

theorem sum_inv_sq_primes_le (P : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ q ∈ P, 1 / (absNorm q.asIdeal : ℝ) ^ 2 ≤ (finrank ℚ K : ℝ) := by
  refine (sum_le_finrank_mul_sum P _ (fun p => 1 / (p : ℝ) ^ 2) (fun _ => by positivity)
    fun q _ => ?_).trans ?_
  · have h0 : (0 : ℝ) < ratPrime q := by exact_mod_cast (ratPrime_prime q).pos
    have h1 : (ratPrime q : ℝ) ≤ absNorm q.asIdeal := by exact_mod_cast ratPrime_le q
    gcongr
  · refine mul_le_of_le_one_right (Nat.cast_nonneg _) (Ham.Sieve.sum_inv_sq_le _ fun p hp => ?_)
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact (ratPrime_prime q).two_le

/-- Mertens' second theorem for prime ideals on an interval. -/
theorem sum_inv_primes_le {y y' : ℝ} (hy : 2 ≤ y) (hyy : y ≤ y')
    (P : Finset (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ q ∈ P, y ≤ (absNorm q.asIdeal : ℝ) ∧ (absNorm q.asIdeal : ℝ) ≤ y') :
    ∑ q ∈ P, 1 / (absNorm q.asIdeal : ℝ) ≤
      finrank ℚ K * log (log y' / log y) + 42 * finrank ℚ K := by
  classical
  rw [← sum_filter_add_sum_filter_not P fun q => absNorm q.asIdeal = ratPrime q]
  set A := P.filter fun q => absNorm q.asIdeal = ratPrime q
  set B := P.filter fun q => ¬ absNorm q.asIdeal = ratPrime q
  have hA : ∑ q ∈ A, 1 / (absNorm q.asIdeal : ℝ) ≤
      finrank ℚ K * (log (log y' / log y) + 41) := by
    refine (sum_le_finrank_mul_sum A _ (fun p => 1 / (p : ℝ)) (fun _ => by positivity)
      fun q hq => by rw [(mem_filter.mp hq).2]).trans ?_
    refine mul_le_mul_of_nonneg_left (Ham.Sieve.sum_inv_primes_le hy hyy _ fun p hp => ?_)
      (Nat.cast_nonneg _)
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    exact ⟨ratPrime_prime q, he ▸ hP q hq⟩
  have hB : ∑ q ∈ B, 1 / (absNorm q.asIdeal : ℝ) ≤ (finrank ℚ K : ℝ) := by
    refine (sum_le_finrank_mul_sum B _ (fun p => 1 / (p : ℝ) ^ 2) (fun _ => by positivity)
      fun q hq => ?_).trans ?_
    · obtain ⟨n, hn, _, hp, he⟩ := ratPrime_spec q
      have hn2 : 2 ≤ n := by
        by_contra h
        obtain rfl : n = 1 := by omega
        exact (mem_filter.mp hq).2 (by rw [he, pow_one])
      have hle : ratPrime q ^ 2 ≤ absNorm q.asIdeal := he ▸ Nat.pow_le_pow_right hp.pos hn2
      have h0 : (0 : ℝ) < ratPrime q := by exact_mod_cast hp.pos
      have h1 : (ratPrime q : ℝ) ^ 2 ≤ absNorm q.asIdeal := by exact_mod_cast hle
      exact one_div_le_one_div_of_le (by positivity) h1
    · refine mul_le_of_le_one_right (Nat.cast_nonneg _) (Ham.Sieve.sum_inv_sq_le _ fun p hp => ?_)
      obtain ⟨q, _, rfl⟩ := mem_image.mp hp
      exact (ratPrime_prime q).two_le
  linarith

/-- The bound `Λ₀` on the mass of a block `[y, y²]`. -/
theorem sum_two_div_primes_le {y : ℝ} (hy : 2 ≤ y) (P : Finset (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ q ∈ P, y ≤ (absNorm q.asIdeal : ℝ) ∧ (absNorm q.asIdeal : ℝ) ≤ y ^ 2) :
    ∑ q ∈ P, 2 / (absNorm q.asIdeal : ℝ) ≤ 90 * (finrank ℚ K : ℝ) := by
  have h := sum_inv_primes_le hy (by nlinarith : y ≤ y ^ 2) P hP
  have hl := Ham.Sieve.log_pos_of_two_le hy
  rw [log_pow, mul_div_cancel_right₀ _ hl.ne'] at h
  push_cast at h
  have h2 : log 2 ≤ 2 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (finrank ℚ K) : (0 : ℝ) ≤ _)
  have : ∑ q ∈ P, 2 / (absNorm q.asIdeal : ℝ) = 2 * ∑ q ∈ P, 1 / (absNorm q.asIdeal : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]; linarith

theorem le_half_of_le_div {r : ℕ} (hr : r ≤ 2) {n g : ℝ} (hn : 5 ≤ n) (hg : g ≤ r / n) :
    g ≤ 1 / 2 := by
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  exact hg.trans (by rw [div_le_iff₀ (by linarith)]; linarith)

/-- Upper bound for `∏ (1 - g q)⁻¹` when `g q ≤ r / N(q)`. -/
theorem prod_inv_one_sub_le {y y' : ℝ} (hy : 5 ≤ y) (hyy : y ≤ y') (r : ℕ) (hr : r ≤ 2)
    (P : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → ℝ)
    (hP : ∀ q ∈ P, y ≤ (absNorm q.asIdeal : ℝ) ∧ (absNorm q.asIdeal : ℝ) ≤ y')
    (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q ≤ r / (absNorm q.asIdeal : ℝ)) :
    ∏ q ∈ P, (1 - g q)⁻¹ ≤ exp (100 * finrank ℚ K) * (log y' / log y) ^ (r * finrank ℚ K) := by
  have hy2 : 2 ≤ y := by linarith
  have hl := Ham.Sieve.log_pos_of_two_le hy2
  have hl' := Ham.Sieve.log_pos_of_two_le (hy2.trans hyy)
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hd0 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have hloc : ∀ q ∈ P, (1 - g q)⁻¹ ≤
      exp (r * (1 / (absNorm q.asIdeal : ℝ)) + 8 * (1 / (absNorm q.asIdeal : ℝ) ^ 2)) := by
    intro q hq
    obtain ⟨h0, h1⟩ := hg q hq
    have hq5 : (5 : ℝ) ≤ absNorm q.asIdeal := hy.trans (hP q hq).1
    have hq0 : (0 : ℝ) < absNorm q.asIdeal := by linarith
    refine (Ham.Sieve.inv_one_sub_le_exp h0 (le_half_of_le_div hr hq5 h1)).trans
      (exp_le_exp.mpr ?_)
    have hsq : g q ^ 2 ≤ (2 / (absNorm q.asIdeal : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h0 (h1.trans (div_le_div_of_nonneg_right hr2 hq0.le)) 2
    have e1 : (r : ℝ) * (1 / absNorm q.asIdeal) = r / absNorm q.asIdeal := by ring
    have e2 : 8 * (1 / (absNorm q.asIdeal : ℝ) ^ 2) =
        2 * (2 / (absNorm q.asIdeal : ℝ)) ^ 2 := by ring
    rw [e1, e2]; linarith
  have hnn : ∀ q ∈ P, 0 ≤ (1 - g q)⁻¹ := fun q hq => by
    have := le_half_of_le_div hr (hy.trans (hP q hq).1) (hg q hq).2
    exact inv_nonneg.mpr (by linarith)
  refine (prod_le_prod₀ hnn hloc).trans ?_
  rw [← exp_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := sum_inv_primes_le hy2 hyy P hP
  have h2 := sum_inv_sq_primes_le P
  have h3 := mul_le_mul_of_nonneg_left h1 hr0
  have h4 := mul_le_mul_of_nonneg_right hr2 hd0
  calc exp _ ≤ exp (100 * finrank ℚ K + (r * finrank ℚ K : ℕ) * log (log y' / log y)) :=
        exp_le_exp.mpr (by push_cast; linarith)
    _ = _ := by rw [exp_add, exp_nat_mul, exp_log (div_pos hl' hl)]

/-- Lower bound for `∏ (1 - g q)` when `g q ≤ r / N(q)` on `[y, y']`. -/
theorem le_prod_one_sub {y y' : ℝ} (hy : 5 ≤ y) (hyy : y ≤ y') (r : ℕ) (hr : r ≤ 2)
    (P : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → ℝ)
    (hP : ∀ q ∈ P, y ≤ (absNorm q.asIdeal : ℝ) ∧ (absNorm q.asIdeal : ℝ) ≤ y')
    (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q ≤ r / (absNorm q.asIdeal : ℝ)) :
    exp (-(100 * finrank ℚ K)) * (log y / log y') ^ (r * finrank ℚ K) ≤ ∏ q ∈ P, (1 - g q) := by
  have h := prod_inv_one_sub_le hy hyy r hr P g hP hg
  rw [prod_inv_distrib] at h
  have hpos : 0 < ∏ q ∈ P, (1 - g q) := prod_pos fun q hq => by
    have := le_half_of_le_div hr (hy.trans (hP q hq).1) (hg q hq).2
    linarith
  have : exp (-(100 * finrank ℚ K)) * (log y / log y') ^ (r * finrank ℚ K) =
      (exp (100 * finrank ℚ K) * (log y' / log y) ^ (r * finrank ℚ K))⁻¹ := by
    rw [mul_inv, ← exp_neg, ← inv_pow, inv_div]
  rw [this]
  exact inv_le_of_inv_le₀ hpos h

end QuaternionKernel.Boxes
