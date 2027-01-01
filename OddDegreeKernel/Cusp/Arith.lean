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

public import OddDegreeKernel.Prelude

/-! Subpolynomial bounds for sums of multiplicative weights and for the number of divisors. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset

noncomputable section

/-- Local factor of the weight `wt`. -/
def wloc (p : ℕ) : ℝ := if p = 2 then 1 else 2 / p

/-- The weight `∏ 2/p` over the odd primes dividing `d`. -/
def wt (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, wloc p

lemma wloc_nonneg (p : ℕ) : 0 ≤ wloc p := by unfold wloc; split_ifs <;> positivity

lemma wt_nonneg (d : ℕ) : 0 ≤ wt d := prod_nonneg fun p _ => wloc_nonneg p

lemma wloc_le {p : ℕ} (hp : p.Prime) : wloc p ≤ 2 / p := by
  unfold wloc; split_ifs with h
  · subst h; norm_num
  · exact le_rfl

/-- A finite Euler product bound. -/
lemma euler_le (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (H : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (hf1 : f 1 ≤ 1)
    (hg : ∀ p k, 0 ≤ g p k)
    (hmul : ∀ p k d, p.Prime → d ≠ 0 → ¬ p ∣ d → f (p ^ (k + 1) * d) ≤ g p k * f d)
    (hH : ∀ p K, p.Prime → ∑ k ∈ range K, g p k ≤ H p) (P : Finset ℕ) :
    ∀ S : Finset ℕ, (∀ d ∈ S, d ≠ 0 ∧ ∀ q, q.Prime → q ∣ d → q ∈ P) →
      ∑ d ∈ S, f d ≤ ∏ p ∈ P, (1 + max (H p) 0) := by
  induction P using Finset.induction_on with
  | empty =>
    intro S hS
    have : S ⊆ {1} := fun d hd => by
      obtain ⟨h0, h⟩ := hS d hd
      rw [mem_singleton]
      by_contra h1
      exact notMem_empty _ (h _ (Nat.minFac_prime h1) (Nat.minFac_dvd d))
    calc ∑ d ∈ S, f d ≤ ∑ d ∈ ({1} : Finset ℕ), f d :=
          sum_le_sum_of_subset_of_nonneg this fun _ _ _ => hf _
      _ ≤ _ := by simpa using hf1
  | insert p P hp ih =>
    intro S hS
    rw [prod_insert hp]
    by_cases hpp : p.Prime
    swap
    · refine (ih S fun d hd => ⟨(hS d hd).1, fun q hq hqd => ?_⟩).trans ?_
      · exact (mem_insert.1 ((hS d hd).2 q hq hqd)).resolve_left fun h => hpp (h ▸ hq)
      · exact le_mul_of_one_le_left (prod_nonneg fun _ _ => by positivity) (by simp)
    set B := ∏ p ∈ P, (1 + max (H p) 0)
    have hB : 0 ≤ B := prod_nonneg fun _ _ => by positivity
    let kk : ℕ → ℕ := fun d => d.factorization p
    let ee : ℕ → ℕ := fun d => d / p ^ kk d
    have hdec : ∀ d, p ^ kk d * ee d = d := fun d => Nat.ordProj_mul_ordCompl_eq_self d p
    have hee : ∀ d ∈ S, ee d ≠ 0 ∧ ∀ q, q.Prime → q ∣ ee d → q ∈ P := by
      intro d hd
      obtain ⟨h0, h⟩ := hS d hd
      refine ⟨(Nat.ordCompl_pos p h0).ne', fun q hq hqe => ?_⟩
      have hqd : q ∣ d := hqe.trans (Nat.ordCompl_dvd d p)
      refine (mem_insert.1 (h q hq hqd)).resolve_left ?_
      rintro rfl
      exact Nat.not_dvd_ordCompl hq h0 hqe
    let K := S.sup kk
    let G : ℕ → ℝ := fun k => if k = 0 then 1 else g p (k - 1)
    have hG : ∀ k, 0 ≤ G k := fun k => by simp only [G]; split_ifs; exacts [zero_le_one, hg _ _]
    have hfib : ∀ k ∈ range (K + 1), ∑ d ∈ S with kk d = k, f d ≤ G k * B := by
      intro k _
      have hinj : Set.InjOn ee (S.filter fun d => kk d = k) := by
        intro a ha b hb hab
        rw [← hdec a, ← hdec b, hab, (mem_filter.1 ha).2, (mem_filter.1 hb).2]
      calc ∑ d ∈ S with kk d = k, f d ≤ ∑ d ∈ S with kk d = k, G k * f (ee d) := by
            refine sum_le_sum fun d hd => ?_
            obtain ⟨hdS, rfl⟩ := mem_filter.1 hd
            obtain ⟨h0, h⟩ := hee d hdS
            conv_lhs => rw [← hdec d]
            rcases hk : kk d with _ | k
            · simp [G]
            · simp only [G, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
              exact hmul p k _ hpp h0 (Nat.not_dvd_ordCompl hpp (hS d hdS).1)
        _ = G k * ∑ e ∈ (S.filter fun d => kk d = k).image ee, f e := by
            rw [sum_image hinj, mul_sum]
        _ ≤ G k * B := mul_le_mul_of_nonneg_left (ih _ fun e he => by
            obtain ⟨d, hd, rfl⟩ := mem_image.1 he
            exact hee d (mem_filter.1 hd).1) (hG k)
    calc ∑ d ∈ S, f d = ∑ k ∈ range (K + 1), ∑ d ∈ S with kk d = k, f d :=
          (sum_fiberwise_of_maps_to (fun d hd => mem_range.2 (Nat.lt_succ_of_le (le_sup hd))) _).symm
      _ ≤ ∑ k ∈ range (K + 1), G k * B := sum_le_sum hfib
      _ = (1 + ∑ k ∈ range K, g p k) * B := by
          rw [← sum_mul, sum_range_succ']; simp [G, add_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (by linarith [hH p K hpp, le_max_left (H p) 0]) hB

lemma geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (K : ℕ) : ∑ k ∈ range K, r ^ k ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 K]

/-- Sums of `d^(-1-η)` over finite sets are bounded. -/
lemma sum_rpow_le {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ S : Finset ℕ, ∑ d ∈ S, (d : ℝ) ^ (-1 - η) ≤ C := by
  have hs : Summable fun d : ℕ => (d : ℝ) ^ (-1 - η) := Real.summable_nat_rpow.2 (by linarith)
  exact ⟨_, tsum_nonneg fun _ => by positivity,
    fun S => hs.sum_le_tsum S fun _ _ => by positivity⟩

/-- A multiplicative function with local factors at most `2/p` has subpolynomial partial sums. -/
lemma sum_mult_le (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (hf1 : f 1 ≤ 1)
    (hmul : ∀ p k d, p.Prime → d ≠ 0 → ¬ p ∣ d → f (p ^ (k + 1) * d) ≤ 2 / p * f d)
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ S : Finset ℕ,
      (∀ d ∈ S, d ≠ 0 ∧ (d : ℝ) ≤ Y) → ∑ d ∈ S, f d ≤ C * Y ^ η := by
  obtain ⟨C, hC, hsum⟩ := sum_rpow_le hη
  set ρ : ℝ := (2 : ℝ) ^ (-η)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hρ : 0 < 1 - ρ := by linarith
  refine ⟨Real.exp (2 / (1 - ρ) * C), (Real.exp_pos _).le, fun Y hY S hS => ?_⟩
  let F : ℕ → ℝ := fun d => f d * (d : ℝ) ^ (-η)
  let g : ℕ → ℕ → ℝ := fun p k => 2 * (p : ℝ) ^ (-1 - η) * ρ ^ k
  let H : ℕ → ℝ := fun p => 2 / (1 - ρ) * (p : ℝ) ^ (-1 - η)
  have hH0 : ∀ p, 0 ≤ H p := fun p => by positivity
  have key := euler_le F g H (fun d => mul_nonneg (hf d) (by positivity)) (by simpa [F] using hf1)
    (fun p k => by positivity) ?_ ?_ (S.biUnion Nat.primeFactors) S
    (fun d hd => ⟨(hS d hd).1, fun q hq hqd =>
      mem_biUnion.2 ⟨d, hd, Nat.mem_primeFactors.2 ⟨hq, hqd, (hS d hd).1⟩⟩⟩)
  · have h1 : ∑ d ∈ S, F d ≤ Real.exp (2 / (1 - ρ) * C) := by
      refine key.trans ((Real.prod_one_add_le_exp_sum _ fun _ => le_max_right _ _).trans ?_)
      refine Real.exp_le_exp.2 ?_
      simp only [max_eq_left (hH0 _), H, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum _) (by positivity)
    calc ∑ d ∈ S, f d ≤ ∑ d ∈ S, F d * Y ^ η := sum_le_sum fun d hd => by
          have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (hS d hd).1
          have : (1 : ℝ) ≤ (d : ℝ) ^ (-η) * Y ^ η := by
            rw [Real.rpow_neg hd0.le, ← div_eq_inv_mul, one_le_div (by positivity)]
            exact Real.rpow_le_rpow hd0.le (hS d hd).2 hη.le
          rw [mul_assoc]
          exact le_mul_of_one_le_right (hf d) this
      _ = (∑ d ∈ S, F d) * Y ^ η := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  · intro p k d hp hd hpd
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hr : (p : ℝ) ^ (-η) ≤ ρ := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have e1 : ((p ^ (k + 1) * d : ℕ) : ℝ) ^ (-η) =
        (p : ℝ) ^ (-η) * ((p : ℝ) ^ (-η)) ^ k * (d : ℝ) ^ (-η) := by
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hp0.le,
        mul_comm _ (-η), Real.rpow_mul_natCast hp0.le, pow_succ']
    have e2 : g p k = 2 / p * ((p : ℝ) ^ (-η) * ρ ^ k) := by
      simp only [g]
      rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_neg_one]; ring
    simp only [F]
    rw [e1, e2]
    have := hf d
    calc f (p ^ (k + 1) * d) * ((p : ℝ) ^ (-η) * ((p : ℝ) ^ (-η)) ^ k * (d : ℝ) ^ (-η))
        ≤ 2 / p * f d * ((p : ℝ) ^ (-η) * ρ ^ k * (d : ℝ) ^ (-η)) := by
          gcongr
          exact hmul p k d hp hd hpd
      _ = _ := by ring
  · intro p K _
    simp only [g, H]
    rw [← mul_sum]
    calc 2 * (p : ℝ) ^ (-1 - η) * ∑ k ∈ range K, ρ ^ k
        ≤ 2 * (p : ℝ) ^ (-1 - η) * (1 / (1 - ρ)) := by gcongr; exact geom_le hρ0 hρ1 K
      _ = _ := by ring

lemma sum_wt_le {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ S : Finset ℕ,
    (∀ d ∈ S, d ≠ 0 ∧ (d : ℝ) ≤ Y) → ∑ d ∈ S, wt d ≤ C * Y ^ η := by
  refine sum_mult_le wt wt_nonneg (by simp [wt]) (fun p k d hp hd hpd => ?_) hη
  unfold wt
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hd, Nat.primeFactors_prime_pow (by omega) hp,
    singleton_union, prod_insert fun h => hpd (Nat.dvd_of_mem_primeFactors h)]
  exact mul_le_mul_of_nonneg_right (wloc_le hp) (wt_nonneg d)

lemma sum_inv_le {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ S : Finset ℕ,
    (∀ d ∈ S, d ≠ 0 ∧ (d : ℝ) ≤ Y) → ∑ d ∈ S, (1 : ℝ) / d ≤ C * Y ^ η := by
  refine sum_mult_le (fun d => 1 / d) (fun _ => by positivity) (by simp)
    (fun p k d hp hd hpd => ?_) hη
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  push_cast
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (p : ℝ) ≤ p ^ (k + 1) := le_self_pow₀ hp1 (by omega)
  have : (p : ℝ) * d ≤ p ^ (k + 1) * d := by gcongr
  have : (0 : ℝ) ≤ p ^ (k + 1) * d := by positivity
  linarith

/-- The divisor bound. -/
lemma card_divisors_le {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)))
  set b : ℝ := (2 : ℝ) ^ η
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hη
  set A : ℝ := 1 + 1 / (b - 1)
  have hb1 : 0 < b - 1 := by linarith
  have hA : 1 ≤ A := by simp only [A]; linarith [show 0 < 1 / (b - 1) by positivity]
  refine ⟨A ^ P, by positivity, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.divisors_zero, card_empty, Nat.cast_zero]; positivity
  let a : ℕ → ℝ := fun p => if p < P then A else 1
  have ha : ∏ p ∈ n.primeFactors, a p ≤ A ^ P := by
    simp only [a]
    rw [← prod_filter, prod_const]
    refine pow_le_pow_right₀ hA ((card_le_card fun p hp => ?_).trans (card_range P).le)
    exact mem_range.2 (mem_filter.1 hp).2
  have hprod : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ η) ^ n.factorization p = (n : ℝ) ^ η := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm η,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    norm_cast
    rw [← Nat.prod_primeFactors_pow_factorization hn]
  have hloc : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      a p * ((p : ℝ) ^ η) ^ n.factorization p := by
    intro p hp
    set k := n.factorization p
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    simp only [a]
    split_ifs with h
    · have h1 := one_add_mul_le_pow (a := b - 1) (by linarith) k
      rw [add_sub_cancel] at h1
      have h2 : b ^ k ≤ ((p : ℝ) ^ η) ^ k := by
        gcongr; exact Real.rpow_le_rpow (by norm_num) hp2 hη.le
      have h3 : (k : ℝ) + 1 ≤ A * b ^ k := by
        have : (k : ℝ) ≤ 1 / (b - 1) * b ^ k := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hb1]; linarith
        have : (1 : ℝ) ≤ b ^ k := one_le_pow₀ hb.le
        simp only [A]; linarith
      exact h3.trans (by gcongr)
    · rw [one_mul]
      have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact (by exact_mod_cast h1 : (k : ℝ) + 1 ≤ 2 ^ k).trans
        (pow_le_pow_left₀ (by norm_num) (hP p (by omega)) _)
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
        rw [Nat.card_divisors hn]; push_cast; rfl
    _ ≤ ∏ p ∈ n.primeFactors, a p * ((p : ℝ) ^ η) ^ n.factorization p :=
        prod_le_prod₀ (fun _ _ => by positivity) hloc
    _ ≤ _ := by rw [prod_mul_distrib, hprod]; gcongr

end
end CountPart.Cusp
