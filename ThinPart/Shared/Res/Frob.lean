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

public import ThinPart.Shared.Res.Abel
public import ThinPart.Shared.Res.DtNum

@[expose] public section

set_option linter.all false

/-!
# Frobenius weights

For an automorphism `g` of `L` and a rational prime `p`, `fw g p` is the sum of `log N(Q)` over
the primes `Q` of `L` above `p` at which `g` acts as the `p`-th power map.
-/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace Shared.Res

open Finset Real Module NumberField Shared.Zf UniqueFactorizationMonoid Dt
open Ideal (absNorm span)
open scoped Classical

variable {L : Type} [Field L] [NumberField L] {p : ℕ} {Q : Ideal (𝓞 L)}

variable (L) in
/-- The primes of `L` containing `p`. -/
def above (p : ℕ) : Finset (Ideal (𝓞 L)) := (normalizedFactors (span {(p : 𝓞 L)})).toFinset

theorem span_ne_bot (hp : p ≠ 0) : span {(p : 𝓞 L)} ≠ ⊥ := by simpa using hp

theorem mem_above (hp : p ≠ 0) : Q ∈ above L p ↔ Prime Q ∧ (p : 𝓞 L) ∈ Q := by
  rw [above, Multiset.mem_toFinset, mem_normalizedFactors_iff (span_ne_bot hp),
    Ideal.dvd_span_singleton]

theorem prime_of_mem_above (h : Q ∈ above L p) : Prime Q :=
  prime_of_normalized_factor _ (Multiset.mem_toFinset.1 h)

theorem sum_log_above_le (hp : p ≠ 0) {S : Finset (Ideal (𝓞 L))} (hS : S ⊆ above L p) :
    ∑ Q ∈ S, log (absNorm Q) ≤ finrank ℚ L * log p := by
  have := sum_log_le_of_pow_dvd S id (fun _ => 1) (span_ne_bot (L := L) hp) (Set.injOn_id _)
    fun Q hQ => ⟨((mem_above hp).1 (hS hQ)).1, by
      rw [pow_one]; exact Ideal.dvd_span_singleton.2 ((mem_above hp).1 (hS hQ)).2⟩
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
  simpa using this

theorem exists_absNorm_eq (hp : p.Prime) (h : Q ∈ above L p) :
    ∃ f, 0 < f ∧ absNorm Q = p ^ f := by
  obtain ⟨hQ, hm⟩ := (mem_above hp.ne_zero).1 h
  have := isMaximal_of_prime hQ
  obtain ⟨l, f, hf, hl, hl', e⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
  obtain rfl : l = p := by
    have := charP_quot hl' hl
    exact CharP.eq (𝓞 L ⧸ Q) this (charP_quot hp hm)
  exact ⟨f, hf, e⟩

/-- Fermat in a quotient of prime cardinality. -/
theorem pow_sub_self_mem (hQ : Prime Q) (hp : p.Prime) (e : absNorm Q = p) (y : 𝓞 L) :
    y ^ p - y ∈ Q := by
  have := isMaximal_of_prime hQ
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ.ne_zero
  let _ : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have hc : Fintype.card (𝓞 L ⧸ Q) = p := by
    rw [← e, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq, map_pow, ← hc, FiniteField.pow_card]

theorem absNorm_eq_of_pow (hp : p.Prime) (h : Q ∈ above L p) (H : ∀ y : 𝓞 L, y ^ p - y ∈ Q) :
    absNorm Q = p := by
  obtain ⟨f, hf, e⟩ := exists_absNorm_eq hp h
  have hQ := prime_of_mem_above h
  have := isMaximal_of_prime hQ
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ.ne_zero
  let _ : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have hle : absNorm Q ≤ p := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, ← card_univ,
      ← Polynomial.natDegree_X_pow_sub_X (R := 𝓞 L ⧸ Q) hp.one_lt]
    refine Polynomial.card_le_degree_of_subset_roots fun z _ => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hp.one_lt)]
    simpa [sub_eq_zero] using Ideal.Quotient.eq.2 (H y)
  rw [e] at hle ⊢
  exact le_antisymm hle (Nat.le_self_pow hf.ne' _)

variable (L) in
/-- The ideals of norm `p`. -/
def deg1 (p : ℕ) : Finset (Ideal (𝓞 L)) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) p).toFinset

theorem mem_deg1 : Q ∈ deg1 L p ↔ absNorm Q = p := Set.Finite.mem_toFinset _

theorem prime_of_absNorm (hp : p.Prime) (e : absNorm Q = p) : Prime Q :=
  (Ideal.irreducible_of_irreducible_absNorm (e.symm ▸ hp)).prime

theorem deg1_subset (hp : p.Prime) : deg1 L p ⊆ above L p := fun Q hQ => by
  have e := mem_deg1.1 hQ
  exact (mem_above hp.ne_zero).2 ⟨prime_of_absNorm hp e, e ▸ Q.absNorm_mem⟩

theorem lin_eq (hp : p.Prime) : lin L p = ∑ Q ∈ deg1 L p, log (absNorm Q) := by
  have hc : idealCount L p = (deg1 L p).card :=
    Nat.card_eq_card_finite_toFinset (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) p)
  rw [lin, if_pos hp, mangoldt_prime hp, hc, ← nsmul_eq_mul]
  exact (sum_eq_card_nsmul fun Q hQ => by rw [mem_deg1.1 hQ]).symm

variable {F : Type} [Field F] [Algebra F L]

/-- `g` is a Frobenius element at `Q`. -/
def Frob (g : L ≃ₐ[F] L) (p : ℕ) (Q : Ideal (𝓞 L)) : Prop := ∀ x : 𝓞 L, x ^ p - g • x ∈ Q

/-- The primes above `p` with Frobenius `g`. -/
def fset (g : L ≃ₐ[F] L) (p : ℕ) : Finset (Ideal (𝓞 L)) :=
  if p.Prime then (above L p).filter (Frob g p) else ∅

theorem mem_fset {g : L ≃ₐ[F] L} : Q ∈ fset g p ↔ p.Prime ∧ Q ∈ above L p ∧ Frob g p Q := by
  unfold fset; split_ifs with h <;> simp [h]

/-- The Frobenius weight of `g`. -/
def fw (g : L ≃ₐ[F] L) (p : ℕ) : ℝ := ∑ Q ∈ fset g p, log (absNorm Q)

theorem wt_fw (g : L ≃ₐ[F] L) : Wt (finrank ℚ L) (fw g) := fun p => by
  refine ⟨sum_nonneg fun _ _ => log_natCast_nonneg _, ?_⟩
  unfold fw fset
  split_ifs with hp
  · exact sum_log_above_le hp.ne_zero (filter_subset _ _)
  · simpa using mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p)

theorem fw_one (p : ℕ) : fw (1 : L ≃ₐ[F] L) p = lin L p := by
  by_cases hp : p.Prime
  · rw [fw, lin_eq hp]
    congr 1
    ext Q
    rw [mem_fset, mem_deg1]
    constructor
    · rintro ⟨-, h, H⟩
      exact absNorm_eq_of_pow hp h fun y => by simpa using H y
    · intro e
      exact ⟨hp, deg1_subset hp (mem_deg1.2 e), fun x => by
        simpa using pow_sub_self_mem (prime_of_absNorm hp e) hp e x⟩
  · simp [fw, fset, lin, hp]

/-! ### Comparison in a Galois extension -/

variable [NumberField F] {q : Ideal (𝓞 F)}

variable (L) in
/-- The primes of `L` above `q`. -/
def ovr (q : Ideal (𝓞 F)) : Finset (Ideal (𝓞 L)) :=
  (normalizedFactors (q.map (algebraMap (𝓞 F) (𝓞 L)))).toFinset

theorem absNorm_map (q : Ideal (𝓞 F)) :
    absNorm (q.map (algebraMap (𝓞 F) (𝓞 L))) = absNorm q ^ finrank F L := by
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

theorem map_ne_bot (hq : Prime q) : q.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ := fun h => by
  have := absNorm_map (L := L) q
  rw [h, Ideal.absNorm_bot] at this
  exact pow_ne_zero _ (isPrimePow_absNorm hq).ne_zero this.symm

theorem mem_ovr (hq : Prime q) : Q ∈ ovr L q ↔ Prime Q ∧ Q.under (𝓞 F) = q := by
  have := isMaximal_of_prime hq
  rw [ovr, Multiset.mem_toFinset, ← Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 L) hq.ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hq.ne_zero Q) h1,
      (Ideal.over_def Q q).symm⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨Ideal.isPrime_of_prime h1, inferInstance⟩

theorem over_subset (hp : p.Prime) (e : absNorm q = p) : ovr L q ⊆ above L p := fun Q hQ => by
  obtain ⟨h1, h2⟩ := (mem_ovr (prime_of_absNorm hp e)).1 hQ
  refine (mem_above hp.ne_zero).2 ⟨h1, ?_⟩
  have : (p : 𝓞 F) ∈ Q.under (𝓞 F) := h2 ▸ e ▸ q.absNorm_mem
  simpa [Ideal.under] using this

theorem sum_over_le (g : Ideal (𝓞 L) → ℝ) (hg : ∀ Q, 0 ≤ g Q) (hp : p.Prime) :
    ∑ q ∈ deg1 F p, ∑ Q ∈ ovr L q, g Q ≤ ∑ Q ∈ above L p, g Q := by
  rw [← sum_biUnion]
  · exact sum_le_sum_of_subset_of_nonneg
      (biUnion_subset.2 fun q hq => over_subset hp (mem_deg1.1 hq)) fun Q _ _ => hg Q
  · intro a ha b hb hab
    refine disjoint_left.2 fun Q h1 h2 => hab ?_
    rw [← ((mem_ovr (prime_of_absNorm hp (mem_deg1.1 ha))).1 h1).2,
      ((mem_ovr (prime_of_absNorm hp (mem_deg1.1 hb))).1 h2).2]

theorem under_mem_deg1 (hp : p.Prime) (e : absNorm Q = p) :
    Q.under (𝓞 F) ∈ deg1 F p ∧ Q ∈ ovr L (Q.under (𝓞 F)) := by
  have hQ := prime_of_absNorm hp e
  have := Ideal.isPrime_of_prime hQ
  have hN := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 F)) Q
  rw [e] at hN
  have h1 := ((Nat.Prime.pow_eq_iff hp).1 hN).1
  exact ⟨mem_deg1.2 h1, (mem_ovr (prime_of_absNorm hp h1)).2 ⟨hQ, rfl⟩⟩

theorem lin_le (p : ℕ) : lin L p ≤ finrank F L * lin F p := by
  by_cases hp : p.Prime
  swap
  · simp [lin, hp]
  rw [lin_eq hp, lin_eq hp, mul_sum]
  calc ∑ Q ∈ deg1 L p, log (absNorm Q)
      ≤ ∑ q ∈ deg1 F p, ∑ Q ∈ (ovr L q).filter (· ∈ deg1 L p), log (absNorm Q) := by
        rw [← sum_biUnion]
        · refine sum_le_sum_of_subset_of_nonneg (fun Q hQ => ?_) fun _ _ _ =>
            log_natCast_nonneg _
          obtain ⟨h1, h2⟩ := under_mem_deg1 (F := F) hp (mem_deg1.1 hQ)
          exact mem_biUnion.2 ⟨_, h1, mem_filter.2 ⟨h2, hQ⟩⟩
        · intro a ha b hb hab
          refine disjoint_left.2 fun Q h1 h2 => hab ?_
          rw [← ((mem_ovr (prime_of_absNorm hp (mem_deg1.1 ha))).1 (mem_filter.1 h1).1).2,
            ((mem_ovr (prime_of_absNorm hp (mem_deg1.1 hb))).1 (mem_filter.1 h2).1).2]
    _ ≤ _ := sum_le_sum fun q hq => by
        have hq' := prime_of_absNorm hp (mem_deg1.1 hq)
        have := sum_log_le_of_pow_dvd ((ovr L q).filter (· ∈ deg1 L p)) id (fun _ => 1)
          (map_ne_bot (L := L) hq') (Set.injOn_id _) fun Q hQ => by
            have hm := Multiset.mem_toFinset.1 (mem_filter.1 hQ).1
            exact ⟨prime_of_normalized_factor _ hm, by
              rw [pow_one]; exact dvd_of_mem_normalizedFactors hm⟩
        simpa [absNorm_map] using this

variable [IsGalois F L]

theorem exists_frob (hp : p.Prime) (e : absNorm q = p) (h : Q ∈ ovr L q) :
    ∃ g : L ≃ₐ[F] L, Frob g p Q := by
  obtain ⟨hQ, rfl⟩ := (mem_ovr (prime_of_absNorm hp e)).1 h
  have := Ideal.isPrime_of_prime hQ
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ.ne_zero
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) (L ≃ₐ[F] L) Q
  refine ⟨g, fun x => ?_⟩
  have := hg x
  rw [← Ideal.absNorm_eq_natCard, e] at this
  exact (Q.neg_mem_iff).1 (by rw [neg_sub]; exact this)

theorem card_inertia_le {g : L ≃ₐ[F] L} (hg : Frob g p Q) :
    Nat.card (Q.inertia (L ≃ₐ[F] L)) ≤ (univ.filter fun g : L ≃ₐ[F] L => Frob g p Q).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun τ => ⟨τ.1 * g, mem_filter.2 ⟨mem_univ _, fun x => ?_⟩⟩)
    fun a b h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
  rw [mul_smul]
  convert Q.sub_mem (hg x) (τ.2 (g • x)) using 1
  ring

theorem le_sum_over (hp : p.Prime) (e : absNorm q = p) :
    (finrank F L : ℝ) * log p ≤ ∑ Q ∈ ovr L q,
      ((univ.filter fun g : L ≃ₐ[F] L => Frob g p Q).card : ℝ) * log (absNorm Q) := by
  have hq := prime_of_absNorm hp e
  have := isMaximal_of_prime hq
  obtain ⟨Q₀, hQ₀, hO⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q
  have : Finite (𝓞 F ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq.ne_zero
  have : Finite q.ResidueField := Finite.of_surjective _ q.bijective_algebraMap_quotient_residueField.2
  have hcard : (ovr L q).card = (q.primesOver (𝓞 L)).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext Q
    rw [mem_coe, mem_ovr hq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Ideal.isPrime_of_prime h1, ⟨h2.symm⟩⟩, fun ⟨h1, h2⟩ =>
      ⟨Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hq.ne_zero Q) h1,
        (Ideal.over_def Q q).symm⟩⟩
  have h1 := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := L ≃ₐ[F] L) q Q₀
  rw [IsGalois.card_aut_eq_finrank, ← hcard] at h1
  rw [← h1]
  refine le_trans (le_of_eq ?_) (sum_le_sum (f := fun _ =>
    (Nat.card (Q₀.inertia (L ≃ₐ[F] L)) : ℝ) * Q₀.inertiaDeg (𝓞 F) * log p) fun Q hQ => ?_)
  · rw [sum_const, nsmul_eq_mul]; push_cast; ring
  obtain ⟨g, hg⟩ := exists_frob hp e hQ
  obtain ⟨hQp, hu⟩ := (mem_ovr hq).1 hQ
  have := Ideal.isPrime_of_prime hQp
  have : Q.LiesOver q := ⟨hu.symm⟩
  have h2 := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := L ≃ₐ[F] L) q Q
  rw [IsGalois.card_aut_eq_finrank, ← hcard, ← h1, mul_assoc, mul_assoc] at h2
  have h3 : 0 < (ovr L q).card := card_pos.2 ⟨Q, hQ⟩
  have h4 : (Nat.card (Q₀.inertia (L ≃ₐ[F] L)) : ℝ) * Q₀.inertiaDeg (𝓞 F) =
      Nat.card (Q.inertia (L ≃ₐ[F] L)) * Q.inertiaDeg (𝓞 F) := by
    exact_mod_cast (Nat.eq_of_mul_eq_mul_left h3 h2).symm
  rw [h4, ← Ideal.absNorm_pow_inertiaDeg q Q, e, Nat.cast_pow, log_pow, mul_assoc]
  gcongr
  exact card_inertia_le hg

theorem mul_lin_le (p : ℕ) : (finrank F L : ℝ) * lin F p ≤ ∑ g : L ≃ₐ[F] L, fw g p := by
  by_cases hp : p.Prime
  swap
  · simp [lin, fw, fset, hp]
  rw [lin_eq hp, mul_sum]
  calc _ ≤ ∑ q ∈ deg1 F p, ∑ Q ∈ ovr L q,
        ((univ.filter fun g : L ≃ₐ[F] L => Frob g p Q).card : ℝ) * log (absNorm Q) :=
        sum_le_sum fun q hq => by rw [mem_deg1.1 hq]; exact le_sum_over hp (mem_deg1.1 hq)
    _ ≤ _ := sum_over_le _ (fun _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) hp
    _ = _ := by
        simp only [fw, fset, if_pos hp, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun Q _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]

end Shared.Res
end
