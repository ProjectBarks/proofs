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

public import OddDegreeKernel.Zeta.Minor
public import OddDegreeKernel.Zeta.Closure
import all OddDegreeKernel.Zeta.Minor

/-! # Frobenius elements of a Galois number field -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Zeta

open NumberField Module Finset Ideal Real Polynomial
open scoped Pointwise

noncomputable section

section Gen

variable {L : Type*} [Field L] [NumberField L]

theorem rp_mem {q : Ideal (𝓞 L)} (hq : Prime q) : (rp q : 𝓞 L) ∈ q :=
  (rp_spec hq).choose_spec.2.2.1

/-- A prime modulo which every element satisfies `y ^ p = y` has degree one. -/
theorem absNorm_eq_of_pow {q : Ideal (𝓞 L)} (hq : Prime q) (h : ∀ y : 𝓞 L, y ^ rp q - y ∈ q) :
    absNorm q = rp q := by
  classical
  have hp := rp_prime hq
  have := isMaximal_of_prime hq
  let _ : Field (𝓞 L ⧸ q) := Ideal.Quotient.field q
  have : Finite (𝓞 L ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq.ne_zero
  let _ := Fintype.ofFinite (𝓞 L ⧸ q)
  have hle : Fintype.card (𝓞 L ⧸ q) ≤ rp q := by
    have := Det.card_mul_le_natDegree_of_iterate_derivative
      (FiniteField.X_pow_card_sub_X_ne_zero (R := 𝓞 L ⧸ q) hp.one_lt) univ (J := 1)
      (fun m hm hm0 => by omega) fun z _ k hk => by
        obtain rfl : k = 0 := by omega
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        have := Ideal.Quotient.eq.2 (h y)
        rw [map_pow] at this
        simp [this]
    rwa [mul_one, FiniteField.X_pow_card_sub_X_natDegree_eq hp.one_lt] at this
  rw [← Nat.card_eq_fintype_card, ← absNorm_eq_natCard] at hle
  have := rp_le hq
  rw [N] at this
  exact le_antisymm hle (by exact_mod_cast this)

end Gen

variable {K : Type} [Field K] [NumberField K]

/-- `σ` is a Frobenius element at `Q`. -/
def Frob (Q : Ideal (𝓞 K)) (σ : K ≃ₐ[ℚ] K) : Prop := ∀ x : 𝓞 K, x ^ rp Q - σ • x ∈ Q

theorem liesOver_rp {Q : Ideal (𝓞 K)} (hQ : Prime Q) : Q.LiesOver (span {(rp Q : ℤ)}) :=
  (Ideal.liesOver_span_iff (isPrime_of_prime hQ).ne_top
    (Nat.prime_iff_prime_int.1 (rp_prime hQ))).2 (by simpa using rp_mem hQ)

theorem exists_frob [IsGalois ℚ K] {Q : Ideal (𝓞 K)} (hQ : Prime Q) :
    ∃ σ : K ≃ₐ[ℚ] K, Frob Q σ := by
  have := isPrime_of_prime hQ
  have := liesOver_rp hQ
  have : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ.ne_zero
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) Q
  refine ⟨σ, fun x => ?_⟩
  have h : σ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := hσ x
  rw [← over_def Q (span {(rp Q : ℤ)}), Int.card_ideal_quot] at h
  rw [← neg_sub]; exact neg_mem h

theorem mem_smul_natCast {Q : Ideal (𝓞 K)} (τ : K ≃ₐ[ℚ] K) {p : ℕ} (h : (p : 𝓞 K) ∈ Q) :
    (p : 𝓞 K) ∈ τ • Q := by
  rw [mem_pointwise_smul_iff_inv_smul_mem]
  rwa [show τ⁻¹ • (p : 𝓞 K) = p from map_natCast (MulSemiringAction.toRingHom _ _ τ⁻¹) p]

theorem prime_smul {Q : Ideal (𝓞 K)} (hQ : Prime Q) (τ : K ≃ₐ[ℚ] K) : Prime (τ • Q) := by
  have := isPrime_of_prime hQ
  exact prime_of_isPrime (fun h => Nat.cast_ne_zero.2 (rp_prime hQ).ne_zero
    (show (rp Q : 𝓞 K) = 0 by simpa [h] using mem_smul_natCast τ (rp_mem hQ))) inferInstance

theorem rp_smul {Q : Ideal (𝓞 K)} (hQ : Prime Q) (τ : K ≃ₐ[ℚ] K) : rp (τ • Q) = rp Q :=
  rp_eq (prime_smul hQ τ) (rp_prime hQ) (mem_smul_natCast τ (rp_mem hQ))

theorem Frob.conj {Q : Ideal (𝓞 K)} (hQ : Prime Q) {σ : K ≃ₐ[ℚ] K} (h : Frob Q σ)
    (τ : K ≃ₐ[ℚ] K) : Frob (τ • Q) (τ * σ * τ⁻¹) := fun x => by
  rw [rp_smul hQ, mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', mul_smul, mul_smul,
    inv_smul_smul]
  exact h _

/-- With trivial inertia, `p ^ #Stab ≤ N Q`. -/
theorem pow_card_stab_le [IsGalois ℚ K] {Q : Ideal (𝓞 K)} (hQ : Prime Q)
    (hin : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : 𝓞 K, σ • x - x ∈ Q) → σ = 1) :
    rp Q ^ Nat.card (MulAction.stabilizer (K ≃ₐ[ℚ] K) Q) ≤ absNorm Q := by
  have := isPrime_of_prime hQ
  have := liesOver_rp hQ
  have := Fact.mk (rp_prime hQ)
  have hbot : Q.inertia (K ≃ₐ[ℚ] K) = ⊥ :=
    eq_bot_iff.2 fun σ hσ => Subgroup.mem_bot.2 (hin σ (Ideal.mem_inertia.1 hσ))
  rw [card_stabilizer_eq_card_inertia_mul_finrank (span {(rp Q : ℤ)}) Q, hbot,
    Subgroup.card_bot, one_mul, pow_inertiaDeg]

theorem absNorm_smul (Q : Ideal (𝓞 K)) (τ : K ≃ₐ[ℚ] K) : absNorm (τ • Q) = absNorm Q := by
  rw [absNorm_eq_natCard, absNorm_eq_natCard]
  exact (Nat.card_congr (Ideal.quotientEquiv Q (τ • Q)
    (MulSemiringAction.toRingEquiv _ _ τ) rfl).toEquiv).symm

open Classical in
theorem card_fiber_smul_le (Q Q' : Ideal (𝓞 K)) :
    (univ.filter fun τ : K ≃ₐ[ℚ] K => τ • Q = Q').card ≤
      Nat.card (MulAction.stabilizer (K ≃ₐ[ℚ] K) Q) := by
  rcases (univ.filter fun τ : K ≃ₐ[ℚ] K => τ • Q = Q').eq_empty_or_nonempty with h | ⟨τ₀, h₀⟩
  · rw [h]; simp
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun τ => ⟨τ₀⁻¹ * τ.1, ?_⟩) fun a b h =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  rw [MulAction.mem_stabilizer_iff, mul_smul, (mem_filter.1 τ.2).2, ← (mem_filter.1 h₀).2,
    inv_smul_smul]

/-- A chosen prime above `p`. -/
def above (K : Type) [Field K] [NumberField K] (p : ℕ) : Ideal (𝓞 K) :=
  open Classical in if h : p.Prime then (exists_prime_above (L := K) h).choose else ⊥

theorem above_spec {p : ℕ} (hp : p.Prime) : Prime (above K p) ∧ rp (above K p) = p := by
  rw [above, dif_pos hp]
  obtain ⟨h1, h2⟩ := (exists_prime_above (L := K) hp).choose_spec
  exact ⟨h1, rp_eq h1 hp h2⟩

/-- A chosen Frobenius element. -/
def frobOf (Q : Ideal (𝓞 K)) : K ≃ₐ[ℚ] K :=
  open Classical in if h : ∃ σ, Frob Q σ then h.choose else 1

theorem frobOf_spec [IsGalois ℚ K] {Q : Ideal (𝓞 K)} (hQ : Prime Q) : Frob Q (frobOf Q) := by
  rw [frobOf, dif_pos (exists_frob hQ)]; exact (exists_frob hQ).choose_spec

/-- `∑ log p / p`. -/
def rmass (P : Finset ℕ) : ℝ := ∑ p ∈ P, log p / p

theorem rmass_nonneg (P : Finset ℕ) : 0 ≤ rmass P :=
  sum_nonneg fun p _ => div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

open Classical in
/-- The conjugators carrying the chosen Frobenius above `p` to `σ`. -/
def cj (σ : K ≃ₐ[ℚ] K) (p : ℕ) : Finset (K ≃ₐ[ℚ] K) :=
  univ.filter fun τ : K ≃ₐ[ℚ] K => τ * frobOf (above K p) * τ⁻¹ = σ

/-- The weight charged to `σ` by the prime `p`. -/
def wt (σ : K ≃ₐ[ℚ] K) (p : ℕ) : ℝ := (cj σ p).card * (log p / p)

open Classical in
theorem sum_wt (p : ℕ) : ∑ σ : K ≃ₐ[ℚ] K, wt σ p = Fintype.card (K ≃ₐ[ℚ] K) * (log p / p) := by
  simp only [wt, cj]
  rw [← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise
    (f := fun τ : K ≃ₐ[ℚ] K => τ * frobOf (above K p) * τ⁻¹) fun _ _ => mem_univ _, card_univ]

open Classical in
/-- The primes at which `σ` is the chosen Frobenius above some `p ∈ P`. -/
def frobSet (σ : K ≃ₐ[ℚ] K) (P : Finset ℕ) : Finset (Ideal (𝓞 K)) :=
  P.biUnion fun p => (cj σ p).image fun τ => τ • above K p

theorem mem_frobSet [IsGalois ℚ K] {σ : K ≃ₐ[ℚ] K} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {Q : Ideal (𝓞 K)} (h : Q ∈ frobSet σ P) : Prime Q ∧ rp Q ∈ P ∧ Frob Q σ := by
  classical
  obtain ⟨p, hp, h⟩ := mem_biUnion.1 h
  obtain ⟨τ, hτ, rfl⟩ := mem_image.1 h
  obtain ⟨h1, h2⟩ := above_spec (K := K) (hP p hp)
  obtain rfl := (mem_filter.1 hτ).2
  exact ⟨prime_smul h1 τ, by rwa [rp_smul h1, h2], (frobOf_spec h1).conj h1 τ⟩

/-- The weight charged to `σ` is covered by the norms of its primes. -/
theorem sum_wt_le [IsGalois ℚ K] (σ : K ≃ₐ[ℚ] K) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧
      rp (above K p) ^ Nat.card (MulAction.stabilizer (K ≃ₐ[ℚ] K) (above K p)) ≤
        absNorm (above K p)) :
    ∑ p ∈ P, wt σ p ≤ qmass (frobSet σ P) := by
  classical
  have hrp : ∀ p ∈ P, ∀ τ : K ≃ₐ[ℚ] K, rp (τ • above K p) = p := fun p hp τ => by
    obtain ⟨h1, h2⟩ := above_spec (K := K) (hP p hp).1
    rw [rp_smul h1, h2]
  rw [qmass, frobSet, sum_biUnion]
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨h1, h2⟩ := above_spec (K := K) (hP p hp).1
    have hpr := (hP p hp).1
    have hst := (hP p hp).2
    rw [h2] at hst
    set A := cj σ p
    have hw0 : 0 ≤ log p / p := div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
    rw [show wt σ p = ∑ _τ ∈ A, log p / p by rw [sum_const, nsmul_eq_mul]; rfl,
      ← sum_fiberwise_of_maps_to
      (g := fun τ => τ • above K p) (t := A.image fun τ => τ • above K p)
      fun τ hτ => mem_image_of_mem _ hτ]
    refine sum_le_sum fun Q hQ => ?_
    obtain ⟨τ, -, rfl⟩ := mem_image.1 hQ
    rw [sum_const, nsmul_eq_mul, hrp p hp, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← log_pow]
    refine log_le_log (pow_pos (Nat.cast_pos.2 hpr.pos) _) ?_
    rw [N, absNorm_smul]
    exact_mod_cast (Nat.pow_le_pow_right hpr.pos ((card_le_card
      (filter_subset_filter _ (subset_univ A))).trans (card_fiber_smul_le _ _))).trans hst
  · intro p hp p' hp' hne
    refine disjoint_left.2 fun Q hQ hQ' => hne ?_
    obtain ⟨τ, -, rfl⟩ := mem_image.1 hQ
    obtain ⟨τ', -, e⟩ := mem_image.1 hQ'
    rw [← hrp p hp τ, ← e, hrp p' hp']

end

end CountPart.Zeta
