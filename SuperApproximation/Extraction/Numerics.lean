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

public import SuperApproximation.Bounded.FillReduction

/-!
# Numerical estimates for the extraction
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset
open Real (exp log)
open Expansion (exd exd_pos exd_self exd_sdiff_mul pf_exd fact_exd exactDvd_exd)

noncomputable section

/-- `∑ e p log p` over `J`. -/
def wsum (J : Finset ℕ) (e : ℕ → ℕ) : ℝ := ∑ p ∈ J, (e p : ℝ) * log p

variable {J I : Finset ℕ} {e f : ℕ → ℕ}

theorem wsum_nonneg (J : Finset ℕ) (e : ℕ → ℕ) : 0 ≤ wsum J e :=
  sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

theorem wsum_mono (h : ∀ p ∈ J, e p ≤ f p) : wsum J e ≤ wsum J f :=
  sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h p hp)) (Real.log_natCast_nonneg p)

theorem wsum_le_mul {c : ℕ} (h : ∀ p ∈ J, e p ≤ c * f p) : wsum J e ≤ c * wsum J f := by
  rw [wsum, wsum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h p hp) (Real.log_natCast_nonneg p)

theorem wsum_sub (h : I ⊆ J) : wsum I e ≤ wsum J e :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

theorem wsum_sdiff (h : I ⊆ J) : wsum (J \ I) e + wsum I e = wsum J e := sum_sdiff h

theorem log_wprod (hJ : ∀ p ∈ J, p.Prime) (e : ℕ → ℕ) :
    log (∏ p ∈ J, p ^ e p : ℕ) = wsum J e := by
  rw [Nat.cast_prod, Real.log_prod fun p hp =>
    Nat.cast_ne_zero.2 (pow_pos (hJ p hp).pos _).ne']
  exact sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]

theorem wprod_pos (hJ : ∀ p ∈ J, p.Prime) (e : ℕ → ℕ) : 0 < ∏ p ∈ J, p ^ e p :=
  prod_pos fun p hp => pow_pos (hJ p hp).pos _

theorem wprod_eq (hJ : ∀ p ∈ J, p.Prime) (e : ℕ → ℕ) :
    ((∏ p ∈ J, p ^ e p : ℕ) : ℝ) = exp (wsum J e) := by
  rw [← log_wprod hJ, Real.exp_log (Nat.cast_pos.2 (wprod_pos hJ e))]

theorem log_eq_wsum (q : ℕ) : log q = wsum q.primeFactors q.factorization := log_eq_sum q

theorem prime_of_sub {q : ℕ} (h : J ⊆ q.primeFactors) : ∀ p ∈ J, p.Prime :=
  fun _ hp => Nat.prime_of_mem_primeFactors (h hp)

theorem log_exd {q : ℕ} (h : J ⊆ q.primeFactors) : log (exd q J) = wsum J q.factorization :=
  log_wprod (prime_of_sub h) _

theorem ExactDvd.sq {r q : ℕ} (hq : 0 < q) (h : ExactDvd r q) : ExactDvd (r * r) (q * q) := by
  obtain ⟨⟨s, rfl⟩, hc⟩ := h
  have hr : 0 < r := Nat.pos_of_mul_pos_right hq
  rw [Nat.mul_div_cancel_left _ hr] at hc
  refine ⟨⟨s * s, by ring⟩, ?_⟩
  rw [show r * s * (r * s) = r * r * (s * s) by ring, Nat.mul_div_cancel_left _ (by positivity)]
  exact (hc.mul_right hc).mul_left (hc.mul_right hc)

theorem fact_sq {q : ℕ} (hq : 0 < q) (p : ℕ) :
    (q * q).factorization p = 2 * q.factorization p := by
  rw [Nat.factorization_mul hq.ne' hq.ne', Finsupp.add_apply, two_mul]

theorem ExactDvd.fact {r q p : ℕ} (hq : 0 < q) (h : ExactDvd r q) (hp : p ∈ r.primeFactors) :
    r.factorization p = q.factorization p := by
  obtain ⟨⟨s, rfl⟩, hc⟩ := h
  have hr : 0 < r := Nat.pos_of_mul_pos_right hq
  have hs : 0 < s := Nat.pos_of_mul_pos_left hq
  rw [Nat.mul_div_cancel_left _ hr] at hc
  have : s.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
    (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_of_mem_primeFactors hp) hd)
  rw [Nat.factorization_mul hr.ne' hs.ne', Finsupp.add_apply, this, add_zero]

/-- The loss of an exact cover in logarithmic form. -/
theorem loss_log {q l l' e : ℕ} (hq : 0 < q) (hl : 0 < l) (hl' : l' ∣ l) (he : e ∣ l') {t : ℝ}
    (h : (e : ℝ) * l ≤ (q : ℝ) ^ t * l') : log e + log l - log l' ≤ t * log q := by
  have h1 : (0 : ℝ) < l' := Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos hl' hl)
  have h2 : (0 : ℝ) < e := Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos he (Nat.pos_of_dvd_of_pos hl' hl))
  have h3 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  rw [rpow_exp hq] at h
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul h2.ne' h3.ne', Real.log_mul (Real.exp_pos _).ne' h1.ne', Real.log_exp] at this
  linarith

theorem log_loss {q l l' e : ℕ} (hq : 0 < q) (hl : 0 < l) (hl' : 0 < l') (he : 0 < e) {t : ℝ}
    (h : log e + log l - log l' ≤ t * log q) : (e : ℝ) * l ≤ (q : ℝ) ^ t * l' := by
  rw [rpow_exp hq, ← Real.exp_log (Nat.cast_pos.2 hl : (0 : ℝ) < l),
    ← Real.exp_log (Nat.cast_pos.2 hl' : (0 : ℝ) < l'),
    ← Real.exp_log (Nat.cast_pos.2 he : (0 : ℝ) < e), ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- A set of larger mass than the bad set contains a good element. -/
theorem exists_good_of_walk {Γ : Type} [Group Γ] {Ω : Finset Γ} (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω)
    {A : Finset Γ} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (K : Subgroup Γ) [K.FiniteIndex] {n : ℕ}
    {x y z : ℝ} (hm : exp x ≤ walk Ω n (· ∈ A)) (hK : (K.index : ℝ) ≤ exp y)
    (hz : y + z < x + x) {P : Γ → Prop} (hP : walk Ω (n + n) P ≤ exp z) :
    ∃ g ∈ sqIn A K, ¬ P g := by
  by_contra hno
  push Not at hno
  have h1 := sq_walk_le (K := K) hs hA n
  have h2 : exp (x + x) ≤ walk Ω n (· ∈ A) ^ 2 := by
    rw [Real.exp_add, sq]; exact mul_self_le_mul_self (Real.exp_pos _).le hm
  have h3 : walk Ω (n + n) (· ∈ sqIn A K) ≤ exp z := (walk_mono hno).trans hP
  have h4 := h2.trans (h1.trans (mul_le_mul hK h3 (walk_nonneg _ _ _) (Real.exp_pos _).le))
  rw [← Real.exp_add, Real.exp_le_exp] at h4
  linarith

theorem Heavy.sq {Γ : Type} [Group Γ] {Ω : Finset Γ} {q C : ℕ} {ε : ℝ} {A : Finset Γ}
    (hq : 0 < q) (h : Heavy Ω q ε (2 * C) A) : Heavy Ω (q * q) (ε / 2) C A := by
  obtain ⟨hs, n, hn, hm⟩ := h
  have hl : log (q * q : ℕ) = 2 * log q := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]; ring
  refine ⟨hs, n, ?_, ?_⟩
  · rw [hl]; push_cast at hn; linarith
  · rw [rpow_exp hq] at hm
    rw [rpow_exp (Nat.mul_pos hq hq), hl]
    convert hm using 2; ring


/-- The primes kept from an exact cover over `l * l`. -/
theorem kept_primes {q l l' e : ℕ} (hq : 0 < q) (hl : l ∣ q) (hl' : ExactDvd l' (l * l))
    (he : e ∣ l') {t : ℝ} (h : (e : ℝ) * (l * l : ℕ) ≤ ((q * q : ℕ) : ℝ) ^ t * l')
    (s : ℕ → ℕ) {W : ℕ} (hW : ∀ p ∈ l.primeFactors, l.factorization p ≤ W * s p) :
    ∃ J ⊆ l.primeFactors, (∀ p ∈ J, 4 * e.factorization p ≤ s p ∧
        p ^ (2 * l.factorization p) ∣ l' ∧ e.factorization p ≤ 2 * l.factorization p) ∧
      (∏ p ∈ J, p ^ e.factorization p) ∣ e ∧
      wsum (l.primeFactors \ J) l.factorization ≤ (8 * W + 2) * (t * log q) := by
  have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hl hq
  have hll : 0 < l * l := Nat.mul_pos hl0 hl0
  have hl'0 : 0 < l' := Nat.pos_of_dvd_of_pos hl'.1 hll
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he hl'0
  have hloss := loss_log (Nat.mul_pos hq hq) hll hl'.1 he h
  have hsub : l'.primeFactors ⊆ l.primeFactors := by
    have := Nat.primeFactors_mono hl'.1 hll.ne'
    rwa [Nat.primeFactors_mul hl0.ne' hl0.ne', union_self] at this
  have hlog2 : ∀ r : ℕ, 0 < r → log (r * r : ℕ) = 2 * log r := fun r hr => by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]; ring
  rw [hlog2 l hl0, hlog2 q hq] at hloss
  have hlog' : log l' = 2 * wsum l'.primeFactors l.factorization := by
    rw [log_eq_wsum, wsum, wsum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [hl'.fact hll hp, fact_sq hl0]; push_cast; ring
  have hes : l'.primeFactors ⊇ e.primeFactors := Nat.primeFactors_mono he hl'0.ne'
  have hloge : log e = wsum l'.primeFactors e.factorization := by
    rw [log_eq_wsum]
    refine sum_subset hes fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])]; simp
  refine ⟨l'.primeFactors.filter fun p => 4 * e.factorization p ≤ s p,
    (filter_subset _ _).trans hsub, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨hp, h4⟩ := mem_filter.1 hp
    have hf : l'.factorization p = 2 * l.factorization p := by rw [hl'.fact hll hp, fact_sq hl0]
    refine ⟨h4, hf ▸ Nat.ordProj_dvd l' p, ?_⟩
    exact hf ▸ (Nat.factorization_le_iff_dvd he0.ne' hl'0.ne').2 he p
  · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self he0.ne']
    rw [← prod_filter_of_ne (p := fun p => p ∈ e.primeFactors)]
    · exact prod_dvd_prod_of_subset _ _ _ fun p hp => (mem_filter.1 hp).2
    · intro p _ hp
      by_contra hn
      rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])] at hp
      simp at hp
  · set J := l'.primeFactors.filter fun p => 4 * e.factorization p ≤ s p
    have hJ : J ⊆ l'.primeFactors := filter_subset _ _
    have a1 := wsum_sdiff (e := l.factorization) hsub
    have a2 := wsum_sdiff (e := l.factorization) hJ
    have a3 := wsum_sdiff (e := l.factorization) (hJ.trans hsub)
    rw [← log_eq_wsum] at a1 a3
    have a4 : wsum (l'.primeFactors \ J) l.factorization ≤
        (4 * W : ℕ) * wsum (l'.primeFactors \ J) e.factorization :=
      wsum_le_mul fun p hp => by
        obtain ⟨hp, hn⟩ := mem_sdiff.1 hp
        have : s p ≤ 4 * e.factorization p := by
          by_contra hc; exact hn (mem_filter.2 ⟨hp, by omega⟩)
        calc _ ≤ W * s p := hW p (hsub hp)
          _ ≤ W * (4 * e.factorization p) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
    have a5 := wsum_sub (e := e.factorization) (sdiff_subset (s := l'.primeFactors) (t := J))
    have a6 := wsum_nonneg (l.primeFactors \ l'.primeFactors) l.factorization
    have a7 := wsum_nonneg l'.primeFactors e.factorization
    push_cast at a4
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    have b1 : wsum (l.primeFactors \ l'.primeFactors) l.factorization ≤ t * log q := by linarith
    have b2 : wsum (l'.primeFactors \ J) e.factorization ≤ 2 * (t * log q) := by linarith
    have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ 4 * W)
    nlinarith

end

end Shared
