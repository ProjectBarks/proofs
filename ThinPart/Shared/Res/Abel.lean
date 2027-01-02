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

public import ThinPart.Shared.Res.Zeta

@[expose] public section

set_option linter.all false

/-!
# Dirichlet series of weights and partial summation
-/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace Shared.Res

open Finset Real Module NumberField Shared.Zf

/-- `∑_{1 ≤ n ≤ N} a n`. -/
def cum (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, a n

theorem cum_succ (a : ℕ → ℝ) (N : ℕ) : cum a (N + 1) = cum a N + a (N + 1) :=
  sum_Icc_succ_top (by omega) _

theorem cum_one (a : ℕ → ℝ) : cum a 1 = a 1 := by simp [cum]

/-- Partial summation against a majorant. -/
theorem cum_mul_le {a B t G : ℕ → ℝ} (hB : ∀ n, 1 ≤ n → cum a n ≤ B n)
    (ht : ∀ n, 1 ≤ n → 0 ≤ t n) (ht' : ∀ n, 1 ≤ n → t (n + 1) ≤ t n)
    (h1 : B 1 * t 1 ≤ G 1) (hG : ∀ n, 1 ≤ n → (B (n + 1) - B n) * t (n + 1) ≤ G (n + 1) - G n)
    {N : ℕ} (hN : 1 ≤ N) : cum (fun n => a n * t n) N ≤ G N := by
  suffices h : cum (fun n => a n * t n) N + (B N - cum a N) * t N ≤ G N by
    linarith [mul_nonneg (sub_nonneg.2 (hB N hN)) (ht N hN)]
  induction N, hN using Nat.le_induction with
  | base => rw [cum_one, cum_one]; linarith
  | succ n hn ih =>
    rw [cum_succ, cum_succ]
    have := mul_le_mul_of_nonneg_left (ht' n hn) (sub_nonneg.2 (hB n hn))
    linarith [hG n hn]

/-- A weight dominated by a multiple of `log n`. -/
def Wt (c : ℝ) (f : ℕ → ℝ) : Prop := ∀ n : ℕ, 0 ≤ f n ∧ f n ≤ c * log n

variable {c u : ℝ} {f g : ℕ → ℝ}

theorem summable_log_div (hu : 0 < u) : Summable fun n : ℕ => log n / (n : ℝ) ^ (1 + u) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (log_natCast_nonneg n) (by positivity))
    (fun n => ?_) ((Real.summable_nat_rpow.2 (show -(1 + u / 2) < -1 by linarith)).mul_left
      (2 / u))
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero, log_zero, zero_div]; positivity
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := log_natCast_le_rpow_div n (half_pos hu)
  calc log n / (n : ℝ) ^ (1 + u) ≤ (n : ℝ) ^ (u / 2) / (u / 2) / (n : ℝ) ^ (1 + u) := by gcongr
    _ = _ := by
      rw [show -(1 + u / 2) = u / 2 - (1 + u) by ring, rpow_sub hn0]; field_simp

theorem Wt.zero (h : Wt c f) : f 0 = 0 := le_antisymm (by simpa using (h 0).2) (h 0).1

theorem Wt.one (h : Wt c f) : f 1 = 0 := le_antisymm (by simpa using (h 1).2) (h 1).1

theorem Wt.summable (h : Wt c f) (hu : 0 < u) : Summable fun n : ℕ => f n / (n : ℝ) ^ (1 + u) :=
  Summable.of_nonneg_of_le (fun n => div_nonneg (h n).1 (by positivity))
    (fun n => by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (h n).2 (by positivity))
    ((summable_log_div hu).mul_left c)

theorem Wt.mono {c' : ℝ} (h : Wt c f) (hc : c ≤ c') : Wt c' f := fun n =>
  ⟨(h n).1, (h n).2.trans (mul_le_mul_of_nonneg_right hc (log_natCast_nonneg n))⟩

theorem Wt.add {c' : ℝ} (h : Wt c f) (h' : Wt c' g) : Wt (c + c') fun n => f n + g n := fun n =>
  ⟨add_nonneg (h n).1 (h' n).1, by linarith [(h n).2, (h' n).2]⟩

theorem Wt.mul {c' : ℝ} (h : Wt c f) (hc : 0 ≤ c') : Wt (c' * c) fun n => c' * f n := fun n =>
  ⟨mul_nonneg hc (h n).1, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h n).2 hc⟩

theorem Wt.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Wt c (f i)) :
    Wt (s.card * c) fun n => ∑ i ∈ s, f i n := fun n =>
  ⟨sum_nonneg fun i hi => (h i hi n).1, by
    simpa [mul_assoc] using sum_le_sum fun i hi => (h i hi n).2⟩

theorem dser_add {c' : ℝ} (h : Wt c f) (h' : Wt c' g) (hu : 0 < u) :
    dser (fun n => f n + g n) u = dser f u + dser g u := by
  simp only [dser, add_div]; exact (h.summable hu).tsum_add (h'.summable hu)

theorem dser_mul (c' : ℝ) (f : ℕ → ℝ) (u : ℝ) : dser (fun n => c' * f n) u = c' * dser f u := by
  simp only [dser, mul_div_assoc, tsum_mul_left]

theorem dser_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Wt c (f i))
    (hu : 0 < u) : dser (fun n => ∑ i ∈ s, f i n) u = ∑ i ∈ s, dser (f i) u := by
  simp only [dser, sum_div]; exact Summable.tsum_finsetSum fun i hi => (h i hi).summable hu

theorem dser_le {c' : ℝ} (h : Wt c f) (h' : Wt c' g) (hu : 0 < u) (hle : ∀ n, f n ≤ g n) :
    dser f u ≤ dser g u :=
  (h.summable hu).tsum_le_tsum (fun n => div_le_div_of_nonneg_right (hle n) (by positivity))
    (h'.summable hu)

theorem dser_nonneg (h : Wt c f) (u : ℝ) : 0 ≤ dser f u :=
  tsum_nonneg fun n => div_nonneg (h n).1 (by positivity)

theorem dser_le_of_cum (h : Wt c f) (hu : 0 < u) {M : ℝ}
    (hM : ∀ N, 1 ≤ N → cum (fun n => f n / (n : ℝ) ^ (1 + u)) N ≤ M) : dser f u ≤ M := by
  refine Real.tsum_le_of_sum_range_le (fun n => div_nonneg (h n).1 (by positivity)) fun N => ?_
  refine le_trans ?_ (hM (N + 1) (by omega))
  refine le_trans (le_of_eq (sum_filter_of_ne (p := (1 ≤ ·)) fun n _ hn => ?_).symm)
    (sum_le_sum_of_subset_of_nonneg (fun n hn => by
      simp only [mem_filter, mem_range, mem_Icc] at hn ⊢; omega)
      fun n _ _ => div_nonneg (h n).1 (by positivity))
  by_contra h0
  obtain rfl : n = 0 := by omega
  simp [h.zero] at hn

theorem div_rpow_eq (x : ℝ) {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    x / (n : ℝ) ^ (1 + u) = x / n * (n : ℝ) ^ (-u) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rpow_add this, rpow_one, rpow_neg this.le]; ring

/-- **From the Mertens mass to the Dirichlet series.** -/
theorem dser_le_of_mass (h : Wt c f) {l C : ℝ} (hl : 0 ≤ l) (hC : 0 ≤ C)
    (hM : ∀ N, 1 ≤ N → cum (fun n => f n / n) N ≤ l * log N + C) (hu : 0 < u) :
    dser f u ≤ l / u + C := by
  refine dser_le_of_cum h hu fun N hN => ?_
  have pos : ∀ n : ℕ, 1 ≤ n → (0 : ℝ) < n := fun n hn => by exact_mod_cast hn
  have := cum_mul_le (a := fun n => f n / n) (B := fun n => l * log n + C)
    (t := fun n => (n : ℝ) ^ (-u)) (G := fun n => C + l / u * (1 - (n : ℝ) ^ (-u))) hM
    (fun n _ => by positivity)
    (fun n hn => rpow_le_rpow_of_nonpos (pos n hn) (by simp) (by linarith))
    (by simp) (fun n hn => ?_) hN
  · rw [cum, sum_congr rfl fun n hn => div_rpow_eq (f n) (mem_Icc.1 hn).1 u]
    refine this.trans ?_
    have : 0 ≤ l / u * (N : ℝ) ^ (-u) := by positivity
    linarith
  · have h0 := pos n hn
    have h1 := pos (n + 1) (by omega)
    simp only [rpow_def_of_pos h0, rpow_def_of_pos h1]
    set y := log ((n + 1 : ℕ) : ℝ) - log n
    have e : exp (log n * -u) = exp (log ((n + 1 : ℕ) : ℝ) * -u) * exp (u * y) := by
      rw [← exp_add]; congr 1; simp only [y]; ring
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (u * y))
      (mul_nonneg (div_nonneg hl hu.le) (exp_pos (log ((n + 1 : ℕ) : ℝ) * -u)).le)
    have e2 : l / u * exp (log ((n + 1 : ℕ) : ℝ) * -u) * (u * y + 1) =
        l * y * exp (log ((n + 1 : ℕ) : ℝ) * -u) + l / u * exp (log ((n + 1 : ℕ) : ℝ) * -u) := by
      field_simp
    rw [e2] at h2
    rw [e]
    simp only [y] at h2
    linarith

/-- A bound on the mass at the support extends to all `N`. -/
theorem mass_le_all (h : Wt c f) {l C : ℝ} (hl : 0 ≤ l) (hC : 0 ≤ C)
    (hM : ∀ N, 0 < f N → cum (fun n => f n / n) N ≤ l * log N + C) (N : ℕ) :
    cum (fun n => f n / n) N ≤ l * log N + C := by
  induction N with
  | zero => simpa [cum] using hC
  | succ N ih =>
    rcases (h (N + 1)).1.eq_or_lt with h0 | h0
    · rw [cum_succ, ← h0, zero_div, add_zero]
      refine ih.trans ?_
      have : log N ≤ log ((N + 1 : ℕ) : ℝ) := by
        rcases N.eq_zero_or_pos with rfl | hN
        · simp
        · exact log_le_log (Nat.cast_pos.2 hN) (by simp)
      gcongr
    · exact hM _ h0

theorem dser_le_mass (h : Wt c f) {C : ℝ} (hM : ∀ N, cum (fun n => f n / n) N ≤ C)
    (hu : 0 < u) : dser f u ≤ C := by
  refine dser_le_of_cum h hu fun N hN => (sum_le_sum fun n hn => ?_).trans (hM N)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
  exact div_le_div_of_nonneg_left (h n).1 (by linarith)
    (by simpa using rpow_le_rpow_of_exponent_le h1 (show 1 ≤ 1 + u by linarith))

/-! ### Higher prime powers -/

/-- The von Mangoldt function on proper prime powers. -/
def ppow (n : ℕ) : ℝ := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem wt_ppow : Wt 1 ppow := fun n => by
  unfold ppow; split_ifs
  · simpa using log_natCast_nonneg n
  · exact ⟨ArithmeticFunction.vonMangoldt_nonneg, by
      simpa using ArithmeticFunction.vonMangoldt_le_log⟩

theorem exists_mass_ppow_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ N, cum (fun n => ppow n / n) N ≤ C := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC0 : 0 ≤ C := by simpa using hC 1
  refine ⟨2 * C, by positivity, fun N => ?_⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa [cum] using hC0
  have pos : ∀ n : ℕ, 1 ≤ n → (0 : ℝ) < n := fun n hn => by exact_mod_cast hn
  have := cum_mul_le (a := ppow) (B := fun n => C * √n) (t := fun n => 1 / n)
    (G := fun n => 2 * C - C / √n) (fun n _ => ?_) (fun n _ => by positivity)
    (fun n hn => one_div_le_one_div_of_le (pos n hn) (by simp)) (by simp; linarith)
    (fun n hn => ?_) hN
  · simp only [mul_one_div] at this
    have : 0 ≤ C / √N := by positivity
    linarith
  · refine le_trans (le_of_eq ?_) (hC n)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, cum, sum_filter]
    exact sum_congr rfl fun n _ => by simp [ppow]
  · have s0 : 0 < √(n : ℝ) := sqrt_pos.2 (pos n hn)
    have s1 : 0 < √((n + 1 : ℕ) : ℝ) := sqrt_pos.2 (pos _ (by omega))
    have q1 := sq_sqrt (pos (n + 1) (by omega)).le
    have sle : √(n : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := sqrt_le_sqrt (by simp)
    generalize √(n : ℝ) = a at *
    generalize √((n + 1 : ℕ) : ℝ) = b at *
    rw [← q1]
    have : (b - a) * (1 / b ^ 2) ≤ 1 / a - 1 / b := by
      rw [div_sub_div _ _ s0.ne' s1.ne', mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 sle) (mul_nonneg (sub_nonneg.2 sle) s1.le)]
    have := mul_le_mul_of_nonneg_left this hC0
    simp only [div_eq_mul_inv] at this ⊢
    linarith

variable (K : Type) [Field K] [NumberField K]

theorem wt_mangoldt : Wt (finrank ℚ K) (mangoldt K) := fun _ => ⟨mangoldt_nonneg, mangoldt_le⟩

/-- The contribution of the primes of degree one. -/
def lin (n : ℕ) : ℝ := if n.Prime then mangoldt K n else 0

/-- The contribution of the other terms. -/
def rest (n : ℕ) : ℝ := if n.Prime then 0 else mangoldt K n

variable {K}

theorem wt_lin : Wt (finrank ℚ K) (lin K) := fun n => by
  unfold lin; split_ifs
  · exact wt_mangoldt K n
  · exact ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg n)⟩

theorem wt_rest : Wt (finrank ℚ K) (rest K) := fun n => by
  unfold rest; split_ifs
  · exact ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg n)⟩
  · exact wt_mangoldt K n

theorem A_eq (hu : 0 < u) : A K u = dser (lin K) u + dser (rest K) u := by
  rw [← dser_add wt_lin wt_rest hu, A]
  congr 1; funext n; unfold lin rest; split_ifs <;> simp

theorem mangoldt_le_vonMangoldt (n : ℕ) :
    mangoldt K n ≤ finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  classical
  by_cases hn : IsPrimePow n
  swap
  · rw [mangoldt_eq_zero hn]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
  have inj : Set.InjOn Prod.fst (primePowers K (p ^ k) : Set (Ideal (𝓞 K) × ℕ)) :=
    fun x hx y hy eq => by
      rw [mem_coe, mem_primePowers] at hx hy
      exact Prod.ext eq (Nat.succ_injective (Nat.pow_right_injective
        (isPrimePow_absNorm hx.1).two_le (hx.2.trans (eq ▸ hy.2.symm))))
  have divides : ∏ P ∈ (primePowers K (p ^ k)).image Prod.fst, P ∣ Ideal.span {(p : 𝓞 K)} := by
    refine prod_primes_dvd _ (forall_mem_image.2 fun _ hx => (mem_primePowers.1 hx).1)
      (forall_mem_image.2 fun x hx => ?_)
    obtain ⟨hpr, he⟩ := mem_primePowers.1 hx
    rw [Ideal.dvd_span_singleton]
    refine (Ideal.isPrime_of_prime hpr).mem_of_pow_mem k ?_
    rw [← Nat.cast_pow, ← he, Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ x.1.absNorm_mem _ x.2.succ_pos
  have := map_dvd Ideal.absNorm divides
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, prod_image inj, map_prod] at this
  have norm_pos (x) (hx : x ∈ primePowers K (p ^ k)) : (0 : ℝ) < Ideal.absNorm x.1 :=
    Nat.cast_pos.2 (isPrimePow_absNorm (mem_primePowers.1 hx).1).pos
  rw [mangoldt, ← Real.log_prod fun x hx => (norm_pos x hx).ne', ← Real.log_pow]
  exact Real.log_le_log (prod_pos norm_pos) (mod_cast Nat.le_of_dvd (pow_pos hp.pos _) this)

theorem rest_le (n : ℕ) : rest K n ≤ finrank ℚ K * ppow n := by
  unfold rest ppow
  split_ifs
  · simp
  · exact mangoldt_le_vonMangoldt n

theorem exists_rest_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (u : ℝ),
    0 < u → dser (rest K) u ≤ C * finrank ℚ K := by
  obtain ⟨C, hC, h⟩ := exists_mass_ppow_le
  refine ⟨C, hC, fun K _ _ u hu => ?_⟩
  have := dser_le (wt_rest (K := K)) (wt_ppow.mul (Nat.cast_nonneg (finrank ℚ K))) hu rest_le
  rw [dser_mul] at this
  rw [mul_comm]
  exact this.trans (mul_le_mul_of_nonneg_left (dser_le_mass wt_ppow h hu) (Nat.cast_nonneg _))

end Shared.Res
end
