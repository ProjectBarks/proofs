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

public import SuperApproximation.Shared.Lift
public import SuperApproximation.Multiscale.Coset
public import SuperApproximation.Affine.Algebra

/-!
# Reductions for exact filling

`boundedGrowth_of_core`: to prove `BoundedGrowth` it suffices to treat moduli all of whose
prime factors are large, with the loss and the mass measured against the radical of the
modulus itself.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Sets of primes -/

/-- The logarithm of the product of the elements of `J`. -/
def lsum (J : Finset ℕ) : ℝ := ∑ p ∈ J, log p

theorem lsum_nonneg (J : Finset ℕ) : 0 ≤ lsum J := sum_nonneg fun _ _ => Real.log_natCast_nonneg _

theorem lsum_mono {I J : Finset ℕ} (h : I ⊆ J) : lsum I ≤ lsum J :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Real.log_natCast_nonneg _

theorem lsum_sdiff_add {I J : Finset ℕ} (h : I ⊆ J) : lsum (J \ I) + lsum I = lsum J :=
  sum_sdiff h

theorem lsum_union_le (I J : Finset ℕ) : lsum (I ∪ J) ≤ lsum I + lsum J := by
  have := sum_union_inter (s₁ := I) (s₂ := J) (f := fun p : ℕ => log p)
  have := lsum_nonneg (I ∩ J)
  unfold lsum at *; linarith

theorem log_prod_primes {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime) :
    log (∏ p ∈ J, p : ℕ) = lsum J := by
  rw [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.2 (hJ p hp).ne_zero]; rfl

theorem lsum_le_log {s : ℕ} {J : Finset ℕ} (hJ : J ⊆ s.primeFactors) : lsum J ≤ log s := by
  rw [log_eq_sum]
  exact (lsum_mono hJ).trans (sum_le_sum fun p hp => log_le_weight hp)

theorem log_le_lsum {s L : ℕ} (hL : ∀ p ∈ s.primeFactors, s.factorization p ≤ L) :
    log s ≤ L * lsum s.primeFactors := by
  rw [log_eq_sum, lsum, mul_sum]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hL p hp))
    (Real.log_natCast_nonneg _)

/-- The exact divisor of `s` supported on `J`. -/
def exd (s : ℕ) (J : Finset ℕ) : ℕ := ∏ p ∈ J, p ^ s.factorization p

variable {s : ℕ} {I J : Finset ℕ}

theorem exd_pos (hJ : J ⊆ s.primeFactors) : 0 < exd s J :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hJ hp)).pos _

theorem exd_self (hs : s ≠ 0) : exd s s.primeFactors = s := ppow_id hs

theorem exd_empty (s : ℕ) : exd s ∅ = 1 := rfl

theorem exd_dvd (hs : s ≠ 0) (hJ : J ⊆ s.primeFactors) : exd s J ∣ s := by
  conv_rhs => rw [← exd_self hs]
  exact prod_dvd_prod_of_subset _ _ _ hJ

theorem exd_sdiff_mul (h : I ⊆ J) : exd s (J \ I) * exd s I = exd s J := prod_sdiff h

theorem pf_exd (hJ : J ⊆ s.primeFactors) : (exd s J).primeFactors = J := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, -⟩
    obtain ⟨r, hr, hdr⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
    rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hJ hr))).1
      (hp.dvd_of_dvd_pow hdr)]
  · intro hp
    exact ⟨Nat.prime_of_mem_primeFactors (hJ hp),
      (dvd_pow_self p (fact_pos (hJ hp)).ne').trans (dvd_prod_of_mem _ hp), (exd_pos hJ).ne'⟩

theorem fact_exd (hs : s ≠ 0) (hJ : J ⊆ s.primeFactors) {p : ℕ} (hp : p ∈ J) :
    (exd s J).factorization p = s.factorization p := by
  have hpr := Nat.prime_of_mem_primeFactors (hJ hp)
  refine le_antisymm ((Nat.factorization_le_iff_dvd (exd_pos hJ).ne' hs).2 (exd_dvd hs hJ) p) ?_
  exact (hpr.pow_dvd_iff_le_factorization (exd_pos hJ).ne').1
    (dvd_prod_of_mem (fun p => p ^ s.factorization p) hp)

theorem exd_exd (hs : s ≠ 0) (hJ : J ⊆ s.primeFactors) (hI : I ⊆ J) : exd (exd s J) I = exd s I :=
  prod_congr rfl fun _ hp => by rw [fact_exd hs hJ (hI hp)]

theorem coprime_exd (hI : I ⊆ s.primeFactors) (hJ : J ⊆ s.primeFactors) (h : Disjoint I J) :
    (exd s I).Coprime (exd s J) :=
  Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun r hr => Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hI hp))
      (Nat.prime_of_mem_primeFactors (hJ hr))).2 fun e => disjoint_left.1 h hp (e ▸ hr))

theorem exactDvd_exd (hs : s ≠ 0) (hJ : J ⊆ s.primeFactors) : ExactDvd (exd s J) s := by
  refine ⟨exd_dvd hs hJ, ?_⟩
  have : s / exd s J = exd s (s.primeFactors \ J) :=
    Nat.div_eq_of_eq_mul_left (exd_pos hJ) ((exd_sdiff_mul hJ).trans (exd_self hs)).symm
  rw [this]
  exact coprime_exd hJ sdiff_subset disjoint_sdiff

theorem log_exd_le {L : ℕ} (hJ : J ⊆ s.primeFactors)
    (hL : ∀ p ∈ s.primeFactors, s.factorization p ≤ L) : log (exd s J) ≤ L * lsum J := by
  rw [exd, Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.2
    (pow_pos (Nat.prime_of_mem_primeFactors (hJ hp)).pos _).ne', lsum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hL p (hJ hp))) (Real.log_natCast_nonneg _)

theorem exd_eq_prod (hJ : J ⊆ s.primeFactors) (h1 : ∀ p ∈ s.primeFactors, s.factorization p ≤ 1) :
    exd s J = ∏ p ∈ J, p :=
  prod_congr rfl fun p hp => by
    rw [show s.factorization p = 1 from le_antisymm (h1 p (hJ hp)) (fact_pos (hJ hp)), pow_one]

theorem squarefree_prod_primes (hJ : ∀ p ∈ J, p.Prime) : Squarefree (∏ p ∈ J, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp r hr hne =>
    Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hJ p hp) (hJ r hr)).2 hne))
    fun p hp => (hJ p hp).squarefree

/-! ### Walks on quotients -/

section Walk
variable {Γ G : Type*} [Group Γ] [Group G] [Fintype G] [DecidableEq G]

theorem mass_cpow_push (Ω : Finset Γ) (φ : Γ →* G) (n : ℕ) (P : G → Prop) :
    mass (cpow (push Ω φ) n) P = pr Ω n fun g => P (φ g) := by
  unfold mass pr wex
  simp only [cpow_push, div_mul_eq_mul_div, ← sum_div]
  congr 1
  rw [← sum_fiberwise univ (fun v : Fin n → Ω => φ (wprod v))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul]

theorem sum_cpow_push_eq (Ω : Finset Γ) (φ : Γ →* G) (n : ℕ) (B : Finset G) :
    ∑ x ∈ B, cpow (push Ω φ) n x = pr Ω n fun g => φ g ∈ B := by
  rw [← mass_cpow_push Ω φ n (· ∈ B), mass]
  simp [bit]

theorem nonempty_of_pr_pos {Ω : Finset Γ} {n : ℕ} (hn : 1 ≤ n) {P : Γ → Prop}
    (h : 0 < pr Ω n P) : Ω.Nonempty := by
  rcases Ω.eq_empty_or_nonempty with rfl | h'
  · rw [pr, wex_empty hn] at h; exact absurd h (lt_irrefl _)
  · exact h'

end Walk

/-! ### The reduction -/

section Core
variable {Γ : Type} [Group Γ]

/-- Exact filling for moduli with large prime factors, measured against the radical. -/
def CoreFill (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) (L p₁ : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧ ∃ C : ℕ, ∃ ℓ₀ : ℝ, ∀ s ∈ F,
    (∀ p ∈ s.primeFactors, p₁ < p ∧ s.factorization p ≤ L) → ℓ₀ ≤ lsum s.primeFactors →
    ∀ (A : Finset Γ) (n : ℕ), (∀ a ∈ A, a⁻¹ ∈ A) → C * lsum s.primeFactors ≤ n →
      exp (-β * lsum s.primeFactors) ≤ pr Ω n (· ∈ A) →
      ∃ I ⊆ s.primeFactors, lsum (s.primeFactors \ I) ≤ η * lsum s.primeFactors ∧
        KCovers (K (exd s I)) (ball (A : Set Γ) C)

theorem kcovers_mono {K : Subgroup Γ} {A B : Set Γ} (h : KCovers K A) (hAB : A ⊆ B) :
    KCovers K B := fun g => let ⟨a, ha, hg⟩ := h g; ⟨a, hAB ha, hg⟩

theorem kcovers_one {F : Set ℕ} {K : ℕ → Subgroup Γ} {M : ℕ} (hF : KFam F K M) (h1 : 1 ∈ F)
    (A : Set Γ) (C : ℕ) : KCovers (K 1) (ball A C) := fun g =>
  ⟨1, one_mem_ball, hF.mem_of_ppow h1 (by simp)⟩

/-- Reduction of `BoundedGrowth` to moduli with large prime factors. -/
theorem boundedGrowth_of_core {Ω : Finset Γ} {F : Set ℕ} {K : ℕ → Subgroup Γ} {M L p₁ : ℕ}
    (hF : KFam F K M) (hcore : CoreFill Ω F K L p₁) : BoundedGrowth Ω F K L := by
  intro p₀ η hη
  set L' : ℝ := L + 1 with hL'
  have hL'0 : 0 < L' := by positivity
  have hLL : (L : ℝ) ≤ L' := by rw [hL']; linarith
  set η' := η / (3 * L') with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'e : L' * η' = η / 3 := by rw [hη']; field_simp
  obtain ⟨β, hβ, C, ℓ₀, H⟩ := hcore η' hη'0
  set P := max p₀ p₁
  obtain ⟨N, hN⟩ := exists_le_mul_log (max (lsum (range (P + 1))) (max ℓ₀ 1)) hη'0
  refine ⟨β * η', by positivity, max C 1, N, fun q hq hqN s hs hsL A ⟨hAs, n, hn, hmass⟩ => ?_⟩
  have hq0 := hF.pos q hq
  have hsm := hF.mem_of_dvd hq hs.1
  have hs0 := (hF.pos s hsm).ne'
  have hN' := hN q hqN
  have hℓq : 0 ≤ log q := Real.log_natCast_nonneg _
  have hsq : log s ≤ log q := Real.log_le_log (Nat.cast_pos.2 (hF.pos s hsm))
    (Nat.cast_le.2 (Nat.le_of_dvd hq0 hs.1))
  have h1 : 1 ∈ F := hF.mem_of_dvd hq (one_dvd q)
  -- conclusion from a bound on the discarded primes
  have concl : ∀ I ⊆ s.primeFactors, (∀ p ∈ I, P < p) →
      lsum (s.primeFactors \ I) ≤ 3 * (η' * log q) →
      KCovers (K (exd s I)) (ball (A : Set Γ) (max C 1)) →
      ∃ s' : ℕ, ExactDvd s' s ∧ (∀ p ∈ s'.primeFactors, p₀ < p) ∧
        (s : ℝ) ≤ (q : ℝ) ^ η * s' ∧ KCovers (K s') (ball (A : Set Γ) (max C 1)) := by
    intro I hI hIP hloss hcov
    refine ⟨exd s I, exactDvd_exd hs0 hI, fun p hp => ?_, ?_, hcov⟩
    · rw [pf_exd hI] at hp; exact (le_max_left _ _).trans_lt (hIP p hp)
    · rw [rpow_exp hq0]
      conv_lhs => rw [← exd_self hs0, ← exd_sdiff_mul hI]
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hd : s.primeFactors \ I ⊆ s.primeFactors := sdiff_subset
      rw [← Real.log_le_iff_le_exp (Nat.cast_pos.2 (exd_pos hd))]
      calc _ ≤ L * lsum (s.primeFactors \ I) := log_exd_le hd hsL
        _ ≤ L' * (3 * (η' * log q)) := mul_le_mul hLL hloss (lsum_nonneg _) hL'0.le
        _ = η * log q := by rw [mul_left_comm, ← mul_assoc L', hη'e]; ring
  set J := {p ∈ s.primeFactors | P < p} with hJdef
  have hJ : J ⊆ s.primeFactors := filter_subset _ _
  have hJP : ∀ p ∈ J, P < p := fun p hp => (mem_filter.1 hp).2
  have hsmall : lsum (s.primeFactors \ J) ≤ η' * log q := by
    refine (lsum_mono fun p hp => ?_).trans ((le_max_left _ _).trans hN')
    obtain ⟨a, b⟩ := mem_sdiff.1 hp
    exact mem_range.2 (Nat.lt_succ_of_le (not_lt.1 fun h => b (mem_filter.2 ⟨a, h⟩)))
  have hsplit := lsum_sdiff_add hJ
  have hηq : 0 ≤ η' * log q := by positivity
  by_cases hbig : η' * log q ≤ lsum J
  swap
  · refine concl ∅ (empty_subset _) (by simp) ?_ (kcovers_one hF h1 _ _)
    rw [sdiff_empty]; linarith
  have hJq : lsum J ≤ log q := (lsum_le_log hJ).trans hsq
  have hn' : C * lsum J ≤ n := le_trans (mul_le_mul (Nat.cast_le.2 (le_max_left _ _)) hJq
    (lsum_nonneg _) (Nat.cast_nonneg _)) hn
  rw [walk_eq_pr, rpow_exp hq0] at hmass
  obtain ⟨I, hI, hloss, hcov⟩ := H (exd s J) (hF.mem_of_dvd hsm (exd_dvd hs0 hJ))
    (by
      rw [pf_exd hJ]
      exact fun p hp => ⟨(le_max_right _ _).trans_lt (hJP p hp),
        (fact_exd hs0 hJ hp).le.trans (hsL p (hJ hp))⟩)
    (by rw [pf_exd hJ]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hN'.trans hbig))
    A n hAs (by rwa [pf_exd hJ]) (by
      rw [pf_exd hJ]
      refine le_trans (Real.exp_le_exp.2 ?_) hmass
      have := mul_le_mul_of_nonneg_left hbig hβ.le
      linarith)
  rw [pf_exd hJ] at hI hloss
  rw [exd_exd hs0 hJ hI] at hcov
  refine concl I (hI.trans hJ) (fun p hp => hJP p (hI hp)) ?_
    (kcovers_mono hcov (ball_le (le_max_left _ _)))
  have := lsum_sdiff_add (hI.trans hJ)
  have := lsum_sdiff_add hI
  have := mul_le_mul_of_nonneg_left hJq hη'0.le
  linarith

end Core

end

end Expansion
