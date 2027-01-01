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

/-! Lower bound for the value at `1` of a polynomial `∑ b n x^n` whose logarithmic derivative
has coefficients `t j` with `|t j| ≤ min 1 (K r^j)`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

namespace ClassNumber

open Finset Real

/-- `t` is the sequence of coefficients of `x f'/f` for `f = ∑ b n x^n`. -/
def LogRec (b t : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ((n : ℝ) + 1) * b (n + 1) = ∑ i ∈ range (n + 1), t (n - i + 1) * b i

/-- Contribution of `b i` to the coefficient of `x^n` in `f σ`. -/
noncomputable def cv (b t : ℕ → ℝ) (N i n : ℕ) : ℝ :=
  if i ≤ n ∧ n < i + N then t (n - i + 1) * b i else 0

theorem sum_cv_shift (b t : ℕ → ℝ) {N d i : ℕ} (hi : i ≤ d) (x : ℝ) :
    ∑ n ∈ range (N + d), cv b t N i n * x ^ n =
      ∑ j ∈ range N, t (j + 1) * b i * x ^ (i + j) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show N + (i + e) = i + N + e by ring, sum_range_add, sum_range_add]
  have h1 : ∑ n ∈ range i, cv b t N i n * x ^ n = 0 :=
    sum_eq_zero fun n hn => by
      have : ¬ i ≤ n := by simp at hn; omega
      simp [cv, this]
  have h3 : ∑ n ∈ range e, cv b t N i (i + N + n) * x ^ (i + N + n) = 0 :=
    sum_eq_zero fun n _ => by simp [cv]
  rw [h1, h3, zero_add, add_zero]
  refine sum_congr rfl fun j hj => ?_
  have : i + j < i + N := by simp at hj; omega
  simp [cv, this]

theorem sum_cv_low {b t : ℕ → ℝ} {d N n : ℕ} (hd : ∀ n, d ≤ n → b n = 0) (hrec : LogRec b t)
    (hn : n < N) : ∑ i ∈ range d, cv b t N i n = ((n : ℝ) + 1) * b (n + 1) := by
  rw [hrec n]
  have h : ∀ i, cv b t N i n = if i ≤ n then t (n - i + 1) * b i else 0 := fun i => by
    simp [cv, show n < i + N by omega]
  simp_rw [h]
  rw [← sum_filter]
  rcases le_total d (n + 1) with h' | h'
  · rw [filter_true_of_mem fun i hi => by simp at hi; omega]
    refine sum_subset (range_subset_range.2 h') fun i _ hi => ?_
    simp [hd i (by simpa using hi)]
  · congr 1
    ext i; simp; omega

theorem abs_sum_cv_le {b t : ℕ → ℝ} (d N n : ℕ) (ht : ∀ j, |t (j + 1)| ≤ 1) :
    |∑ i ∈ range d, cv b t N i n| ≤ ∑ i ∈ range d, |b i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  unfold cv
  split_ifs
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (ht _)
  · simp

/-- If the partial sums of `|t j| / j` are at most `A`, then `f 1 ≥ exp (-A) / 2`. -/
theorem exp_le_sum_of_logRec {b t : ℕ → ℝ} {d : ℕ} (hb0 : b 0 = 1) (hd : ∀ n, d ≤ n → b n = 0)
    (hrec : LogRec b t) (ht : ∀ j, |t (j + 1)| ≤ 1) {A : ℝ}
    (hA : ∀ N, ∑ j ∈ range N, |t (j + 1)| / ((j : ℝ) + 1) ≤ A) :
    exp (-A) / 2 ≤ ∑ i ∈ range d, b i := by
  have hd0 : 0 < d := by
    by_contra h; have := hd 0 (by omega); linarith
  set B : ℝ := d * ∑ i ∈ range d, |b i| with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨N, hN, hNd⟩ := ((Filter.eventually_ge_atTop d).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * B * exp A))).exists.imp fun _ h => h.symm
  -- the functions
  let f : ℝ → ℝ := fun x => ∑ i ∈ range d, b i * x ^ i
  let fd : ℝ → ℝ := fun x => ∑ i ∈ range d, b i * (i * x ^ (i - 1))
  let σ : ℝ → ℝ := fun x => ∑ j ∈ range N, t (j + 1) * x ^ j
  let S : ℝ → ℝ := fun x => ∑ j ∈ range N, t (j + 1) / ((j : ℝ) + 1) * x ^ (j + 1)
  let g : ℝ → ℝ := fun x => f x * exp (-S x)
  let gd : ℝ → ℝ := fun x => (fd x - f x * σ x) * exp (-S x)
  have hf : ∀ x, HasDerivAt f (fd x) x := fun x =>
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i x).const_mul (b i)
  have hS : ∀ x, HasDerivAt S (σ x) x := fun x =>
    HasDerivAt.fun_sum fun j _ => by
      convert (hasDerivAt_pow (j + 1) x).const_mul (t (j + 1) / ((j : ℝ) + 1)) using 1
      push_cast
      field_simp
  have hg : ∀ x, HasDerivAt g (gd x) x := fun x => by
    convert (hf x).mul (hS x).neg.exp using 1
    simp only [gd, Pi.neg_apply]; ring
  -- remainder
  have hfd : ∀ x, fd x = ∑ n ∈ range N, (∑ i ∈ range d, cv b t N i n) * x ^ n := fun x => by
    have e1 : ∑ n ∈ range N, (∑ i ∈ range d, cv b t N i n) * x ^ n =
        ∑ n ∈ range (N + d), ((n : ℝ) + 1) * b (n + 1) * x ^ n := by
      rw [sum_range_add _ N d, sum_eq_zero (s := range d) fun m _ => by rw [hd (N + m + 1) (by omega)]; simp,
        add_zero]
      exact sum_congr rfl fun n hn => by rw [sum_cv_low hd hrec (mem_range.1 hn)]
    have e2 : ∑ n ∈ range (N + d), ((n : ℝ) + 1) * b (n + 1) * x ^ n =
        ∑ n ∈ range d, ((n : ℝ) + 1) * b (n + 1) * x ^ n := by
      rw [add_comm, sum_range_add _ d N, sum_eq_zero (s := range N) fun m _ => by
        rw [hd (d + m + 1) (by omega)]; simp, add_zero]
    rw [e1, e2]
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
    simp only [fd]
    rw [sum_range_succ', sum_range_succ (n := d'), hd (d' + 1) le_rfl]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_succ, Nat.add_sub_cancel]
    exact sum_congr rfl fun n _ => by ring
  have hfσ : ∀ x, f x * σ x = ∑ n ∈ range (N + d), (∑ i ∈ range d, cv b t N i n) * x ^ n :=
    fun x => by
    simp only [f, σ, sum_mul]
    rw [sum_comm (s := range (N + d))]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_cv_shift b t (mem_range.1 hi).le, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hrem : ∀ x ∈ Set.Icc (0 : ℝ) 1, |fd x - f x * σ x| ≤ B * x ^ N := fun x hx => by
    rw [hfd, hfσ, sum_range_add (n := N), sub_add_cancel_left, abs_neg, hB, mul_assoc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ m ∈ range d, (∑ i ∈ range d, |b i|) * x ^ N := sum_le_sum fun m _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
          exact mul_le_mul (abs_sum_cv_le d N _ ht)
            (pow_le_pow_of_le_one hx.1 hx.2 (Nat.le_add_right _ _)) (pow_nonneg hx.1 _)
            (by positivity)
      _ = _ := by simp [mul_assoc]
  have hSA : ∀ x ∈ Set.Icc (0 : ℝ) 1, -A ≤ S x := fun x hx => by
    refine (neg_le_neg (hA N)).trans ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    have h1 : 0 ≤ x ^ (j + 1) := pow_nonneg hx.1 _
    have h2 : x ^ (j + 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h3 : (0 : ℝ) < j + 1 := by positivity
    rw [← neg_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h3.le
    nlinarith [neg_abs_le (t (j + 1)), abs_nonneg (t (j + 1))]
  -- barrier
  set C : ℝ := B * exp A / ((N : ℝ) + 1) with hC
  have hC2 : C ≤ 1 / 2 := by
    rw [hC, div_le_iff₀ (by positivity)]; linarith
  have hbar : ∀ x, HasDerivAt (fun x => C * x ^ (N + 1)) (B * exp A * x ^ N) x := fun x => by
    convert (hasDerivAt_pow (N + 1) x).const_mul C using 1
    rw [hC]; push_cast; field_simp
  have hg0 : g 0 = 1 := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
    simp [g, f, S, sum_range_succ', hb0]
  have key := image_le_of_deriv_right_le_deriv_boundary (f := fun x => -g x)
    (f' := fun x => -gd x) (a := 0) (b := 1) (B := fun x => C * x ^ (N + 1) - 1)
    (B' := fun x => B * exp A * x ^ N)
    (fun x _ => (hg x).neg.continuousAt.continuousWithinAt)
    (fun x _ => (hg x).neg.hasDerivWithinAt) (by simp [hg0])
    (fun x _ => ((hbar x).sub_const 1).continuousAt.continuousWithinAt)
    (fun x _ => ((hbar x).sub_const 1).hasDerivWithinAt)
    (fun x hx => by
      have hx' := Set.Ico_subset_Icc_self hx
      have h1 := hrem x hx'
      have h2 : exp (-S x) ≤ exp A := exp_le_exp.2 (by linarith [hSA x hx'])
      have h3 : |gd x| ≤ B * x ^ N * exp A := by
        simp only [gd]
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul h1 h2 (exp_pos _).le ((abs_nonneg _).trans h1)
      linarith [neg_abs_le (gd x)])
    (Set.right_mem_Icc.2 zero_le_one)
  simp only [one_pow, mul_one] at key
  have hf1 : f 1 = ∑ i ∈ range d, b i := by simp [f]
  have hg1 : 1 / 2 ≤ f 1 * exp (-S 1) := by simp only [g] at key; linarith
  have hpos : 0 < f 1 := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (exp_pos (-S 1)).le
    linarith
  have h2 : exp (-S 1) ≤ exp A := exp_le_exp.2 (by linarith [hSA 1 ⟨zero_le_one, le_rfl⟩])
  have h4 : 1 / 2 ≤ f 1 * exp A := hg1.trans (mul_le_mul_of_nonneg_left h2 hpos.le)
  rw [← hf1, exp_neg, div_le_iff₀ two_pos, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

/-- Partial sums of `min 1 (K r^j) / j` are at most `log J + O(1)` once `K r^J ≤ 1`. -/
theorem sum_min_le {t : ℕ → ℝ} {K r : ℝ} (hK : 0 ≤ K) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ht : ∀ j, |t (j + 1)| ≤ 1) (htK : ∀ j, |t (j + 1)| ≤ K * r ^ (j + 1)) {J : ℕ}
    (hJ : K * r ^ J ≤ 1) (N : ℕ) :
    ∑ j ∈ range N, |t (j + 1)| / ((j : ℝ) + 1) ≤ 1 + log J + 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  calc ∑ j ∈ range N, |t (j + 1)| / ((j : ℝ) + 1)
      ≤ ∑ j ∈ range (J + N), |t (j + 1)| / ((j : ℝ) + 1) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_add_left _ _))
          fun _ _ _ => by positivity
    _ ≤ 1 + log J + 1 / (1 - r) := by
      rw [sum_range_add]
      gcongr
      · refine le_trans ?_ (harmonic_le_one_add_log J)
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
          Rat.cast_one]
        refine sum_le_sum fun j _ => ?_
        rw [← one_div]
        push_cast
        gcongr
        exact ht j
      · calc ∑ m ∈ range N, |t (J + m + 1)| / (((J + m : ℕ) : ℝ) + 1)
            ≤ ∑ m ∈ range N, r ^ m := sum_le_sum fun m _ => by
              refine (div_le_self (abs_nonneg _) (by simp; positivity)).trans ((htK _).trans ?_)
              calc K * r ^ (J + m + 1) = K * r ^ J * r * r ^ m := by ring
                _ ≤ 1 * 1 * r ^ m := by gcongr
                _ = r ^ m := by ring
          _ ≤ 1 / (1 - r) := by
            rw [le_div_iff₀ h1r, geom_sum_mul_neg]
            linarith [pow_nonneg hr0 N]

/-- Main analytic bound: `f 1 ≥ c / (1 + log K)` with `c` depending only on `r`. -/
theorem exists_le_sum_of_logRec {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b t : ℕ → ℝ) (d : ℕ) (K : ℝ), 1 ≤ K → b 0 = 1 →
      (∀ n, d ≤ n → b n = 0) → LogRec b t → (∀ j, |t (j + 1)| ≤ 1) →
      (∀ j, |t (j + 1)| ≤ K * r ^ (j + 1)) → c / (1 + log K) ≤ ∑ i ∈ range d, b i := by
  have hl : 0 < -log r := neg_pos.2 (log_neg hr0 hr1)
  set L : ℝ := 1 + 1 / -log r with hL
  have hL0 : 0 < L := by positivity
  refine ⟨exp (-(1 + 1 / (1 - r))) / 4 / L, by positivity, ?_⟩
  intro b t d K hK hb0 hd hrec ht htK
  have hK0 : 0 < K := by linarith
  have hlK : 0 ≤ log K := log_nonneg hK
  set J : ℕ := ⌈log K / -log r⌉₊ with hJdef
  have hJ1 : log K / -log r ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < log K / -log r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hJ : K * r ^ J ≤ 1 := by
    rw [← log_le_log_iff (by positivity) one_pos, log_mul hK0.ne' (by positivity), log_pow,
      log_one]
    rw [div_le_iff₀ hl] at hJ1
    linarith
  have main := exp_le_sum_of_logRec hb0 hd hrec ht (sum_min_le hK0.le hr0.le hr1 ht htK hJ)
  refine le_trans ?_ main
  have hJL : (J : ℝ) + 1 ≤ 2 * L * (1 + log K) := by
    have : log K / -log r = 1 / -log r * log K := by ring
    have h' : 0 ≤ 1 / -log r := by positivity
    rw [hL]; nlinarith
  have hlogJ : log J ≤ log (2 * L * (1 + log K)) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h, Nat.cast_zero, log_zero]
      exact log_nonneg (by rw [hL]; nlinarith [show 0 ≤ 1 / -log r by positivity])
    · exact log_le_log (by exact_mod_cast h) (by linarith)
  calc exp (-(1 + 1 / (1 - r))) / 4 / L / (1 + log K)
      = exp (-(1 + log (2 * L * (1 + log K)) + 1 / (1 - r))) / 2 := by
        rw [show -(1 + log (2 * L * (1 + log K)) + 1 / (1 - r)) =
          -(1 + 1 / (1 - r)) - log (2 * L * (1 + log K)) by ring, exp_sub,
          exp_log (by positivity)]
        field_simp
        ring
    _ ≤ _ := by gcongr

end ClassNumber
