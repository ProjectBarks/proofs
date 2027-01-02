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

public import SuperApproximation.Escape.NonConcentration

/-!
# Selection over a set of primes

`selection`: selection over a set of primes, proved with an exponential moment.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open SuperApproximation Finset Module Matrix
open Shared (act DvdS Primitive formAt)
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### The exponential moment -/

section Moment
variable {Γ ι : Type*} [Group Γ] {Ω : Finset Γ} {n : ℕ}

theorem prod_bit (J : Finset ι) (P : ι → Prop) : ∏ i ∈ J, bit (P i) = bit (∀ i ∈ J, P i) := by
  by_cases h : ∀ i ∈ J, P i
  · rw [bit_pos h]; exact prod_eq_one fun i hi => bit_pos (h i hi)
  · rw [bit_neg h]
    push Not at h
    obtain ⟨i, hi, h⟩ := h
    exact prod_eq_zero hi (bit_neg h)

/-- A tail bound from bounds on joint probabilities. -/
theorem pr_sum_gt_le (I : Finset ι) (w : ι → ℝ) (P : ι → Γ → Prop) (hw : ∀ i ∈ I, 0 ≤ w i)
    {s C : ℝ} (hs : 0 < s) (T : ℝ)
    (hJ : ∀ J ⊆ I, pr Ω n (fun g => ∀ i ∈ J, P i g) ≤ C * exp (-(2 * s) * ∑ i ∈ J, w i)) :
    pr Ω n (fun g => T < ∑ i ∈ I, w i * bit (P i g)) ≤
      C * exp (-s * T + ∑ i ∈ I, exp (-s * w i)) := by
  classical
  have h1 : ∀ g, bit (T < ∑ i ∈ I, w i * bit (P i g)) ≤
      exp (-s * T) * ∑ J ∈ I.powerset, exp (s * ∑ i ∈ J, w i) * bit (∀ i ∈ J, P i g) := by
    intro g
    have e : ∑ J ∈ I.powerset, exp (s * ∑ i ∈ J, w i) * bit (∀ i ∈ J, P i g) =
        ∏ i ∈ I, (1 + exp (s * w i) * bit (P i g)) := by
      rw [prod_one_add]
      exact sum_congr rfl fun J _ => by rw [prod_mul_distrib, prod_bit, mul_sum, Real.exp_sum]
    rw [e]
    by_cases hg : T < ∑ i ∈ I, w i * bit (P i g)
    · rw [bit_pos hg]
      have h2 : exp (s * ∑ i ∈ I, w i * bit (P i g)) ≤
          ∏ i ∈ I, (1 + exp (s * w i) * bit (P i g)) := by
        rw [mul_sum, Real.exp_sum]
        refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
        by_cases h : P i g
        · rw [bit_pos h]; simp
        · rw [bit_neg h]; simp
      calc (1 : ℝ) = exp 0 := Real.exp_zero.symm
        _ ≤ exp (-s * T + s * ∑ i ∈ I, w i * bit (P i g)) := Real.exp_le_exp.2 (by nlinarith)
        _ ≤ _ := by rw [Real.exp_add]; gcongr
    · rw [bit_neg hg]
      exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => by
        have := bit_nonneg (P i g); positivity)
  refine (wex_mono fun g _ => h1 g).trans ?_
  rw [wex_mul_left, wex_sum]
  have h3 : ∑ J ∈ I.powerset, wex Ω n (fun g => exp (s * ∑ i ∈ J, w i) * bit (∀ i ∈ J, P i g)) ≤
      ∑ J ∈ I.powerset, C * ∏ i ∈ J, exp (-s * w i) := by
    refine sum_le_sum fun J hJ' => ?_
    rw [wex_mul_left, ← Real.exp_sum, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hJ J (mem_powerset.1 hJ')) (Real.exp_pos _).le).trans
      (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [← mul_sum, ← prod_one_add] at h3
  have hC : 0 ≤ C := by
    have := (pr_nonneg _).trans (hJ ∅ (empty_subset _))
    simpa using this
  have h4 : ∏ i ∈ I, (1 + exp (-s * w i)) ≤ exp (∑ i ∈ I, exp (-s * w i)) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
      linarith [Real.add_one_le_exp (exp (-s * w i))]
  rw [Real.exp_add, mul_left_comm C]
  gcongr
  exact h3.trans (mul_le_mul_of_nonneg_left h4 hC)

end Moment

/-- `∑ exp (-s w_p)` over distinct primes `p ≤ exp w_p` is `o(∑ w_p)`. -/
theorem sum_exp_neg_le {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (I : Finset ℕ) (w : ℕ → ℝ), (∀ p ∈ I, (p : ℝ) ≤ exp (w p)) →
      (∀ p ∈ I, 0 ≤ w p) → ∑ p ∈ I, exp (-s * w p) ≤ K + ε * ∑ p ∈ I, w p := by
  set T := 1 / ε with hT
  have hT0 : 0 < T := by positivity
  set N := ⌈exp T⌉₊ + 1
  refine ⟨N, Nat.cast_nonneg _, fun I w hp hw => ?_⟩
  have h1 : ∀ p ∈ I, exp (-s * w p) ≤ (if p < N then 1 else 0) + ε * w p := fun p hpI => by
    have := mul_nonneg hε.le (hw p hpI)
    have hle : exp (-s * w p) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hw p hpI])
    split_ifs with h
    · linarith
    · have h2 : exp T ≤ exp (w p) := by
        refine le_trans (Nat.le_ceil _) (le_trans ?_ (hp p hpI))
        exact_mod_cast (show ⌈exp T⌉₊ ≤ p by omega)
      have h3 : 1 ≤ ε * w p := by
        have := Real.exp_le_exp.1 h2
        rw [hT, div_le_iff₀' hε] at this; exact this
      linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_boole]
  gcongr
  exact_mod_cast (card_le_card (t := range N) fun p hp => mem_range.2 (mem_filter.1 hp).2).trans
    (card_range N).le

/-! ### Combining forms by the Chinese remainder theorem -/

section CRT
variable {q₀ r : ℕ}

theorem exists_crt (J : Finset ℕ) (m : ℕ → ℕ) (a : ℕ → ℤ) (hm : ∀ p ∈ J, m p ≠ 0)
    (hco : (J : Set ℕ).Pairwise fun p p' => (m p).Coprime (m p')) :
    ∃ z : ℤ, ∀ p ∈ J, (m p : ℤ) ∣ z - a p := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun p => (a p % m p).toNat) m J hm hco
  refine ⟨k, fun p hp => ?_⟩
  have h0 : (0 : ℤ) < m p := by exact_mod_cast Nat.pos_of_ne_zero (hm p hp)
  have h1 : (k : ℤ) ≡ ((a p % m p).toNat : ℤ) [ZMOD m p] := Int.natCast_modEq_iff.2 (hk p hp)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')] at h1
  exact (h1.trans (Int.mod_modEq _ _)).symm.dvd

theorem dvdS_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {x : ℚ}
    (h1 : DvdS q₀ a x) (h2 : DvdS q₀ b x) : DvdS q₀ (a * b) x := by
  obtain ⟨y, hy, rfl⟩ := h1
  obtain ⟨z, hz, e⟩ := h2
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hab
  have huv' : (u : ℚ) * a + v * b = 1 := by exact_mod_cast huv
  refine ⟨u * z + v * y, (sint q₀).add_mem ((sint q₀).mul_mem (intCast_mem _ u) hz)
    ((sint q₀).mul_mem (intCast_mem _ v) hy), ?_⟩
  push_cast
  linear_combination (-(a * y) : ℚ) * huv' + (u * a : ℚ) * e

theorem dvdS_prod (J : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ p ∈ J, 0 < m p)
    (hco : (J : Set ℕ).Pairwise fun p p' => (m p).Coprime (m p')) {x : ℚ} (hx : InSInt q₀ x)
    (h : ∀ p ∈ J, DvdS q₀ (m p) x) : DvdS q₀ (∏ p ∈ J, m p) x := by
  induction J using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp⟩
  | insert p J hp ih =>
    rw [coe_insert, Set.pairwise_insert] at hco
    rw [prod_insert hp]
    have hJ : ∀ p' ∈ J, 0 < m p' := fun p' h' => hm p' (mem_insert_of_mem h')
    exact dvdS_mul (hm p (mem_insert_self _ _)) (prod_pos hJ)
      (Nat.Coprime.prod_right fun p' h' => (hco.2 p' h' (fun e => hp (e ▸ h'))).1)
      (h p (mem_insert_self _ _)) (ih hJ hco.1 fun p' h' => h p' (mem_insert_of_mem h'))

theorem inSInt_dot {x : Fin r → ℚ} (hx : ∀ i, InSInt q₀ (x i)) (l : Fin r → ℤ) :
    InSInt q₀ ((fun i => (l i : ℚ)) ⬝ᵥ x) :=
  (sint q₀).sum_mem fun i _ => (sint q₀).mul_mem (intCast_mem _ (l i)) (hx i)

theorem dvdS_congr {m : ℕ} {x : Fin r → ℚ} (hx : ∀ i, InSInt q₀ (x i)) {l l' : Fin r → ℤ}
    (hl : ∀ i, (m : ℤ) ∣ l' i - l i) (h : DvdS q₀ m ((fun i => (l i : ℚ)) ⬝ᵥ x)) :
    DvdS q₀ m ((fun i => (l' i : ℚ)) ⬝ᵥ x) := by
  choose k hk using hl
  obtain ⟨y, hy, e⟩ := h
  refine ⟨y + (fun i => (k i : ℚ)) ⬝ᵥ x, (sint q₀).add_mem hy (inSInt_dot hx k), ?_⟩
  rw [mul_add, ← e, dotProduct, dotProduct, dotProduct, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have : (l' i : ℚ) = l i + m * k i := by exact_mod_cast (show l' i = l i + m * k i by
    linarith [hk i])
  simp only [this]; ring

end CRT

/-- Selection over a set of primes. -/
theorem selection (H : Shared.NonConcC) : Shared.SelectionC := by
  intro q₀ d r Ω ρ v hO ϑ hϑ
  obtain ⟨C, c, hC, hc, hnc⟩ := H q₀ d r Ω ρ v hO
  obtain ⟨-, -, hρ, hv, -⟩ := hO
  set s := c / 2 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨K, hK, hsum⟩ := sum_exp_neg_le hs0 (show 0 < s * ϑ / 4 by positivity)
  set c' := s * ϑ / 2 with hc'
  have hc'0 : 0 < c' := by positivity
  set L₀ := max 1 ((log C + K) / (s * ϑ / 4)) with hL₀
  have hL1 : 1 ≤ L₀ := le_max_left _ _
  have hL2 : log C + K ≤ s * ϑ / 4 * L₀ := by
    rw [← div_le_iff₀' (by positivity)]; exact le_max_right _ _
  refine ⟨c', hc'0, ⌈2 * C⌉₊, ⌈exp L₀⌉₊, fun q hq hqN I e l hI hprod n hn => ?_⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq.1
  set ℓ := log q with hℓ
  have hℓL : L₀ ≤ ℓ := (Real.le_log_iff_exp_le hq0).2 ((Nat.le_ceil _).trans
    (Nat.cast_le.2 hqN))
  have hℓ0 : 0 ≤ ℓ := by linarith
  let m : ℕ → ℕ := fun p => p ^ e p
  let w : ℕ → ℝ := fun p => e p * log p
  have hm0 : ∀ p ∈ I, 0 < m p := fun p hp => pow_pos (hI p hp).1.pos _
  have hw : ∀ p ∈ I, w p = log (m p) := fun p _ => by simp [w, m, Real.log_pow]
  have hw0 : ∀ p ∈ I, 0 ≤ w p := fun p hp => by rw [hw p hp]; exact Real.log_natCast_nonneg _
  have hprod0 : ∀ J ⊆ I, 0 < ∏ p ∈ J, m p := fun J hJ => prod_pos fun p hp => hm0 p (hJ hp)
  have hlogJ : ∀ J ⊆ I, log (∏ p ∈ J, m p : ℕ) = ∑ p ∈ J, w p := fun J hJ => by
    rw [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.2 (hm0 p (hJ hp)).ne']
    exact sum_congr rfl fun p hp => (hw p (hJ hp)).symm
  have hJle : ∀ J ⊆ I, ∑ p ∈ J, w p ≤ ℓ := fun J hJ => by
    rw [← hlogJ J hJ]
    exact Real.log_le_log (Nat.cast_pos.2 (hprod0 J hJ)) (Nat.cast_le.2
      ((Nat.le_of_dvd (hprod0 I subset_rfl) (prod_dvd_prod_of_subset _ _ _ hJ)).trans hprod))
  let I' := {p ∈ I | e p ≠ 0}
  have hI' : I' ⊆ I := filter_subset _ _
  have hco : (I' : Set ℕ).Pairwise fun p p' => (m p).Coprime (m p') := fun p hp p' hp' hne =>
    Nat.coprime_pow_primes _ _ (hI p (hI' hp)).1 (hI p' (hI' hp')).1 hne
  have hx : ∀ g i, InSInt q₀ (act (ρ g) v i) := fun g i =>
    sorb_coe ρ hρ hv g i ▸ (sorb ρ hρ hv g i).2
  let P : ℕ → gen Ω → Prop := fun p g => DvdS q₀ (m p) (formAt ρ v (l p) g)
  have hjoint : ∀ J ⊆ I', pr (Shared.gens Ω) n (fun g => ∀ p ∈ J, P p g) ≤
      C * exp (-(2 * s) * ∑ p ∈ J, w p) := by
    intro J hJ
    have hJI := hJ.trans hI'
    have hcoJ := hco.mono (coe_subset.2 hJ)
    choose z hz using fun i => exists_crt J m (fun p => l p i) (fun p hp => (hm0 p (hJI hp)).ne')
      hcoJ
    have hmod : (∏ p ∈ J, m p) ∈ Shared.moduli q₀ :=
      ⟨hprod0 J hJI, Nat.Coprime.prod_left fun p hp => (hI p (hJI hp)).2.1.pow_left _⟩
    have hprim : Primitive (∏ p ∈ J, m p) z := by
      intro t ht htd
      obtain ⟨p, hp, htp⟩ := (Nat.prime_iff.1 ht).exists_mem_finset_dvd htd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq ht (hI p (hJI hp)).1).1 (ht.dvd_of_dvd_pow htp)
      obtain ⟨i, hi⟩ := (hI t (hJI hp)).2.2 t ht dvd_rfl
      refine ⟨i, fun h => hi ?_⟩
      have h1 : (t : ℤ) ∣ m t := Int.natCast_dvd_natCast.2 (dvd_pow_self t (mem_filter.1 (hJ hp)).2)
      simpa using dvd_sub h (h1.trans (hz i t hp))
    have hn' : C * log (2 * (∏ p ∈ J, m p : ℕ)) ≤ n := by
      rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 hmod.1.ne'), hlogJ J hJI]
      have h1 : log 2 ≤ ℓ := (Real.log_two_lt_d9.le.trans (by norm_num)).trans (hL1.trans hℓL)
      have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 (hJle J hJI)) (show 0 ≤ C by linarith)
      have h3 := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * C)) hℓ0
      linarith
    have := hnc _ hmod z hprim n hn'
    rw [walk_eq_pr, rpow_eq_exp hmod.1, hlogJ J hJI] at this
    rw [show -(2 * s) = -c by rw [hs]; ring]
    refine (pr_mono fun g _ hg => ?_).trans this
    exact dvdS_prod J m (fun p hp => hm0 p (hJI hp)) hcoJ (inSInt_dot (hx g) z) fun p hp =>
      dvdS_congr (hx g) (fun i => hz i p hp) (hg p hp)
  have hmain := pr_sum_gt_le I' w P (fun p hp => hw0 p (hI' hp)) hs0 (ϑ * ℓ) hjoint
  rw [walk_eq_pr, rpow_eq_exp hq.1, ← hℓ]
  refine le_trans (pr_mono fun g _ hg => ?_) (hmain.trans ?_)
  · refine hg.trans_le (le_of_eq ?_)
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases he : e p = 0
    · simp [he]
    by_cases h : P p g
    · rw [ite_eq_left (show DvdS q₀ (p ^ e p) (formAt ρ v (l p) g) from h), ite_eq_left he,
        bit_pos h, mul_one]
    · rw [ite_eq_right (show ¬ DvdS q₀ (p ^ e p) (formAt ρ v (l p) g) from h), ite_eq_left he,
        bit_neg h, mul_zero]
  · have h1 := hsum I' w (fun p hp => by
      rw [hw p (hI' hp), Real.exp_log (Nat.cast_pos.2 (hm0 p (hI' hp)))]
      exact Nat.cast_le.2 (Nat.le_self_pow (mem_filter.1 hp).2 p)) fun p hp => hw0 p (hI' hp)
    have h2 := mul_le_mul_of_nonneg_left (hJle I' hI') (show 0 ≤ s * ϑ / 4 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hℓL (show 0 ≤ s * ϑ / 4 by positivity)
    rw [← Real.exp_log (show 0 < C by linarith), ← Real.exp_add, Real.exp_le_exp, hc']
    linarith

end

end Expansion
