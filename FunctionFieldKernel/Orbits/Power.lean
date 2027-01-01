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

public import FunctionFieldKernel.Defs.Two

/-!
# Odd powers of norm-one elements at ramified primes

If `F` is a uniformizer at `q` and `s = x + y√F` has norm one, then `x`, `y` are integral at `q`,
and raising `s` to the `p`-th power, `p` in `q`, raises the valuation of `y` by at least one.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OrbitCount

open KernelCore

open WithZero IsDedekindDomain 

section Pow

variable {R : Type} [CommRing R]

/-- Product in `R[√F]`, in coordinates. -/
def qmul (F : R) (s t : R × R) : R × R := (s.1 * t.1 + F * s.2 * t.2, s.1 * t.2 + s.2 * t.1)

/-- Power in `R[√F]`, in coordinates. -/
def qpow (F : R) (s : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => qmul F (qpow F s n) s

theorem qpow_one (F : R) (s : R × R) : qpow F s 1 = s := by simp [qpow, qmul]

theorem qpow_add (F : R) (s : R × R) (m n : ℕ) :
    qpow F s (m + n) = qmul F (qpow F s m) (qpow F s n) := by
  induction n with
  | zero => simp [qpow, qmul]
  | succ n ih => rw [← add_assoc, qpow, ih, qpow]; ext <;> simp only [qmul] <;> ring

theorem qpow_mul (F : R) (s : R × R) (m n : ℕ) : qpow F s (m * n) = qpow F (qpow F s m) n := by
  induction n with
  | zero => simp [qpow]
  | succ n ih => rw [Nat.mul_succ, qpow_add, ih, qpow]

theorem qpow_norm {F : R} {s : R × R} (h : s.1 ^ 2 - F * s.2 ^ 2 = 1) (n : ℕ) :
    (qpow F s n).1 ^ 2 - F * (qpow F s n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [qpow]
  | succ n ih =>
    simp only [qpow, qmul]
    linear_combination (s.1 ^ 2 - F * s.2 ^ 2) * ih + h

/-- Evaluating a power in any `R`-algebra containing a root of `F`. -/
theorem qpow_eval {A : Type} [Ring A] [Algebra R A] {F : R} {w : A} (hw : w * w = algebraMap R A F)
    (s : R × R) (n : ℕ) :
    (algebraMap R A s.1 + s.2 • w) ^ n = algebraMap R A (qpow F s n).1 + (qpow F s n).2 • w := by
  induction n with
  | zero => simp [qpow]
  | succ n ih =>
    rw [pow_succ, ih, qpow]
    set t := qpow F s n
    have e1 : algebraMap R A t.1 * (s.2 • w) = (t.1 * s.2) • w := by
      rw [mul_smul, _root_.Algebra.smul_def t.1]
    have e2 : (t.2 • w) * algebraMap R A s.1 = (t.2 * s.1) • w := by
      rw [smul_mul_assoc, ← _root_.Algebra.commutes, ← _root_.Algebra.smul_def, mul_smul]
    have e3 : (t.2 • w) * (s.2 • w) = algebraMap R A (F * t.2 * s.2) := by
      rw [smul_mul_smul_comm, hw, _root_.Algebra.smul_def, ← map_mul]; congr 1; ring
    rw [add_mul, mul_add, mul_add, e1, e2, e3, ← map_mul]
    simp only [qmul, map_add, add_smul]
    abel

end Pow

section Val

variable {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)

theorem natCast_le_one' (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih (by simp)

/-- At a prime where `F` is a uniformizer, both coordinates of a norm-one element are integral. -/
theorem integral_of_norm_one {F x y : K} (hF : v F = exp (-1)) (h : x ^ 2 - F * y ^ 2 = 1) :
    v x ≤ 1 ∧ v y ≤ 1 := by
  have hne : y ≠ 0 → v (x ^ 2) ≠ v (F * y ^ 2) := by
    intro hy he
    have hy' : v y ≠ 0 := by simpa using hy
    rw [map_pow, map_mul, map_pow, hF] at he
    by_cases hx : v x = 0
    · rw [hx] at he; simp at he; exact hy he
    · rw [← exp_log hx, ← exp_log hy', ← exp_nsmul, ← exp_nsmul, ← exp_add, exp_inj] at he
      simp at he; omega
  have key : v (x ^ 2) ≤ 1 ∧ v (F * y ^ 2) ≤ 1 := by
    by_cases hy : y = 0
    · subst hy; simp at h ⊢
      rcases h with rfl | rfl <;> simp
    have h1 : v (x ^ 2 - F * y ^ 2) = 1 := by rw [h, map_one]
    rcases lt_or_gt_of_ne (hne hy) with hlt | hlt
    · rw [v.map_sub_eq_of_lt_right hlt] at h1; exact ⟨(hlt.trans_eq h1).le, h1.le⟩
    · rw [v.map_sub_eq_of_lt_left hlt] at h1; exact ⟨h1.le, (hlt.trans_eq h1).le⟩
  obtain ⟨k1, k2⟩ := key
  constructor
  · rw [map_pow] at k1
    by_contra hc
    exact absurd k1 (not_le.2 (one_lt_pow₀ (not_le.1 hc) two_ne_zero))
  · by_contra hc
    have hy' : v y ≠ 0 := fun h0 => hc (by simp [h0])
    rw [← exp_log hy'] at hc
    rw [map_mul, map_pow, hF, ← exp_log hy', ← exp_nsmul, ← exp_add, exp_le_one_iff] at k2
    rw [exp_le_one_iff] at hc
    simp at k2; omega

theorem le_exp_neg_one {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1) := by
  by_cases h0 : a = 0
  · simp [h0]
  rw [← exp_log h0] at h ⊢
  rw [exp_lt_one_iff] at h; rw [exp_le_exp]; omega

variable {v} {F : K}

theorem qpow_le (hF : v F ≤ 1) {s : K × K} (hx : v s.1 ≤ 1) (hy : v s.2 ≤ 1) (n : ℕ) :
    v (qpow F s n).1 ≤ 1 ∧ v (qpow F s n).2 ≤ v s.2 := by
  induction n with
  | zero => simp [qpow]
  | succ n ih =>
    simp only [qpow, qmul]
    constructor
    · refine v.map_add_le ?_ ?_
      · rw [map_mul]; exact mul_le_one' ih.1 hx
      · rw [map_mul, map_mul]; exact mul_le_one' (mul_le_one' hF (ih.2.trans hy)) hy
    · refine v.map_add_le ?_ ?_
      · rw [map_mul]; exact mul_le_of_le_one_left' ih.1
      · rw [map_mul]; exact (mul_le_of_le_one_right' hx).trans ih.2

/-- First-order expansion of powers. -/
theorem qpow_expand (hF : v F ≤ 1) {s : K × K} (hx : v s.1 ≤ 1) (hy : v s.2 ≤ 1) (n : ℕ) :
    v ((qpow F s (n + 1)).1 - s.1 ^ (n + 1)) ≤ v F * v s.2 ∧
    v ((qpow F s (n + 1)).2 - (n + 1) * s.1 ^ n * s.2) ≤ v F * v s.2 := by
  induction n with
  | zero => simp [qpow_one]
  | succ n ih =>
    have hpow : ∀ k : ℕ, v (s.1 ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' hx k
    have hY := (qpow_le hF hx hy (n + 1)).2
    rw [show qpow F s (n + 1 + 1) = qmul F (qpow F s (n + 1)) s from rfl]
    set X := (qpow F s (n + 1)).1
    set Y := (qpow F s (n + 1)).2
    simp only [qmul]
    constructor
    · rw [show X * s.1 + F * Y * s.2 - s.1 ^ (n + 1 + 1) =
        (X - s.1 ^ (n + 1)) * s.1 + F * Y * s.2 by ring]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]; exact (mul_le_of_le_one_right' hx).trans ih.1
      · rw [map_mul, map_mul]; exact (mul_le_of_le_one_right' hy).trans (mul_le_mul_right hY _)
    · rw [show X * s.2 + Y * s.1 - ((n + 1 : ℕ) + 1) * s.1 ^ (n + 1) * s.2 =
        (X - s.1 ^ (n + 1)) * s.2 + (Y - (n + 1) * s.1 ^ n * s.2) * s.1 by push_cast; ring]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]; exact (mul_le_of_le_one_right' hy).trans ih.1
      · rw [map_mul]; exact (mul_le_of_le_one_right' hx).trans ih.2

/-- One `p`-th power lowers `v y` by a factor `v F`. -/
theorem qpow_step (hF : v F = exp (-1)) {p : ℕ} (hp : v (p : K) < 1) {s : K × K}
    (hx : v s.1 ≤ 1) (hy : v s.2 ≤ 1) : v (qpow F s p).2 ≤ v F * v s.2 := by
  have hF1 : v F ≤ 1 := by rw [hF]; simp
  obtain _ | n := p
  · simp [qpow]
  have h := (qpow_expand hF1 hx hy n).2
  have h2 : v (((n : K) + 1) * s.1 ^ n * s.2) ≤ v F * v s.2 := by
    rw [map_mul, map_mul]
    refine mul_le_mul_left ((mul_le_of_le_one_right' ?_).trans ?_) _
    · rw [map_pow]; exact pow_le_one' hx n
    · rw [hF]; exact le_exp_neg_one (by exact_mod_cast hp)
  simpa using v.map_add_le h h2

/-- The `(p^k)`-th power, and any multiple of it. -/
theorem qpow_deep (hF : v F = exp (-1)) {p : ℕ} (hp : v (p : K) < 1) {s : K × K}
    (hs : s.1 ^ 2 - F * s.2 ^ 2 = 1) (k : ℕ) {e : ℕ} (he : p ^ k ∣ e) :
    v (qpow F s e).2 ≤ v F ^ k := by
  have hF1 : v F ≤ 1 := by rw [hF]; simp
  have hint := fun n => integral_of_norm_one v hF (qpow_norm hs n)
  obtain ⟨c, rfl⟩ := he
  have hk : v (qpow F s (p ^ k)).2 ≤ v F ^ k := by
    induction k with
    | zero => rw [pow_zero (v F)]; exact (hint _).2
    | succ k ih =>
      rw [pow_succ, qpow_mul, pow_succ']
      exact (qpow_step hF hp (hint _).1 (hint _).2).trans (mul_le_mul_right ih _)
  rw [qpow_mul]
  exact (qpow_le hF1 (hint _).1 (hint _).2 c).2.trans hk

end Val

section Global

variable {K : Type} [Field K] [FFld K]

/-- For an odd `m ≠ 0` there is an odd exponent `e` such that, whenever `F` is a uniformizer at
every prime dividing `m`, the `e`-th power of every norm-one `x + y√F` has its `√F` coefficient
divisible by `m` at those primes. -/
theorem exists_odd_exponent {m : OInt K} (hm : m ≠ 0) (hodd : IsCoprime m 2) :
    ∃ e : ℕ, Odd e ∧ ∀ F : OInt K,
      (∀ q : HeightOneSpectrum (OInt K), m ∈ q.asIdeal → q.intValuation F = exp (-1)) →
      ∀ s : K × K, s.1 ^ 2 - F * s.2 ^ 2 = 1 →
      ∀ q : HeightOneSpectrum (OInt K), m ∈ q.asIdeal →
        q.valuation K (qpow (F : K) s e).2 ≤ q.intValuation m := by
  set N := Ideal.absNorm (Ideal.span {m})
  have hN : N ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  have hNm : m ∣ (N : OInt K) := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)
  -- remove the factor 2
  obtain ⟨j, N', hN', hNj⟩ := Nat.exists_eq_two_pow_mul_odd hN
  have hcop : IsCoprime m ((2 : OInt K) ^ j) := hodd.pow_right
  have hN'm : m ∣ (N' : OInt K) := by
    rw [hNj] at hNm; push_cast at hNm; exact hcop.dvd_of_dvd_mul_left hNm
  refine ⟨N' ^ N, hN'.pow, fun F hF s hs q hq => ?_⟩
  have hFq : q.valuation K (F : K) = exp (-1) := by
    rw [show (F : K) = algebraMap (OInt K) K F from rfl, q.valuation_of_algebraMap, hF q hq]
  have hp : q.valuation K (N' : K) < 1 := by
    have : (N' : OInt K) ∈ q.asIdeal := Ideal.mem_of_dvd _ hN'm hq
    simpa using (q.valuation_lt_one_iff_mem (K := K) _).2 this
  refine (qpow_deep hFq hp hs N dvd_rfl).trans ?_
  rw [hFq, ← exp_nsmul]
  -- `ord_q m ≤ N`
  by_contra hc
  rw [not_le] at hc
  have hle : q.intValuation m ≤ exp (-((N + 1 : ℕ) : ℤ)) := by
    have h0 := q.intValuation_ne_zero m hm
    rw [← exp_log h0] at hc ⊢
    rw [exp_lt_exp] at hc; rw [exp_le_exp]; simp at hc ⊢; omega
  rw [q.intValuation_le_pow_iff_dvd] at hle
  have hdvd : Ideal.absNorm q.asIdeal ^ (N + 1) ∣ N := by
    rw [← map_pow]; exact map_dvd _ hle
  have h2 : 2 ≤ Ideal.absNorm q.asIdeal := by
    have h0 : Ideal.absNorm q.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact q.ne_bot
    have h1 : Ideal.absNorm q.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact q.isPrime.ne_top
    omega
  have := (Nat.pow_le_pow_left h2 _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd)
  have := Nat.lt_two_pow_self (n := N + 1)
  omega

end Global

end OrbitCount
