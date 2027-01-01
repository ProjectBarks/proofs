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

public import QuaternionKernel.Zeta.Mertens

/-!
# A small generator `√F` of a quadratic extension and the splitting of primes
-/

@[expose] public section

set_option autoImplicit false
set_option linter.all false

namespace QuaternionKernel.Zeta

open NumberField Module Finset Ideal Real

variable {k L : Type*} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

/-- The inclusion `𝓞 k → 𝓞 L`. -/
noncomputable abbrev up (a : 𝓞 k) : 𝓞 L := algebraMap (𝓞 k) (𝓞 L) a

/-- The extension of an ideal of `k` to `L`. -/
noncomputable abbrev ext' (q : Ideal (𝓞 k)) : Ideal (𝓞 L) := q.map (algebraMap (𝓞 k) (𝓞 L))

/-- A generator `ω = √F` of `L / k` with the nontrivial automorphism. -/
structure Gen (k L : Type*) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] where
  deg : finrank k L = 2
  σ : 𝓞 L →+* 𝓞 L
  σ_up : ∀ a : 𝓞 k, σ (up a) = up a
  ω : 𝓞 L
  F : 𝓞 k
  mul_self : ω * ω = up F
  σ_ω : σ ω = -ω
  ne : ω ≠ 0

theorem exists_gen' (h : finrank k L = 2) :
    ∃ g : Gen k L, ∀ w, ab w g.ω ≤ 2 * primB (finrank ℚ L) (dsc L) := by
  have : _root_.Algebra.IsQuadraticExtension k L := ⟨h⟩
  have hc : Nat.card (L ≃ₐ[k] L) = 2 := (IsGalois.card_aut_eq_finrank k L).trans h
  obtain ⟨σ, hσ, hu⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[k] L)).1 hc
  have hfix : ∀ y : L, σ y = y → ∃ a : k, algebraMap k L a = y := fun y hy =>
    (IsGalois.mem_range_algebraMap_iff_fixed y).2 fun τ => by
      by_cases hτ : τ = 1
      · rw [hτ]; rfl
      · rw [hu τ hτ]; exact hy
  have hσσ : ∀ y, σ (σ y) = y := fun y => by
    have : σ * σ = 1 := by
      by_contra h1
      exact hσ (mul_eq_right.1 (hu _ h1))
    rw [← AlgEquiv.mul_apply, this]; rfl
  obtain ⟨θ, hθ, hb⟩ := exists_prim (L := L)
  let τ : 𝓞 L →+* 𝓞 L := RingOfIntegers.mapRingHom (σ : L →+* L)
  have hτ : ∀ y : 𝓞 L, algebraMap (𝓞 L) L (τ y) = σ (algebraMap (𝓞 L) L y) := fun _ => rfl
  have hup : ∀ a : 𝓞 k, algebraMap (𝓞 L) L (up a) = algebraMap k L (algebraMap (𝓞 k) k a) :=
    fun _ => rfl
  let ω : 𝓞 L := θ - τ θ
  have hσω : τ ω = -ω := RingOfIntegers.ext (by
    change algebraMap (𝓞 L) L (τ ω) = algebraMap (𝓞 L) L (-ω)
    simp only [ω, hτ, map_sub, map_neg, hσσ]; ring)
  obtain ⟨a, ha⟩ := hfix (algebraMap (𝓞 L) L (ω * ω)) (by rw [← hτ, map_mul, hσω]; simp)
  have hai : IsIntegral ℤ a := (isIntegral_algebraMap_iff (B := L)).1 (ha ▸ (ω * ω).2)
  let F : 𝓞 k := ⟨a, hai⟩
  refine ⟨⟨h, τ, fun a => RingOfIntegers.ext (σ.commutes _), ω, F,
    RingOfIntegers.ext ha.symm, hσω, fun h0 => ?_⟩, fun w => ?_⟩
  · have h1 : σ (θ : L) = θ := by
      have := congrArg (algebraMap (𝓞 L) L) h0
      simp only [ω, map_sub, hτ, map_zero, sub_eq_zero] at this
      exact this.symm
    obtain ⟨c, hc⟩ := hfix _ h1
    have hle : IntermediateField.adjoin ℚ {(θ : L)} ≤ (IsScalarTower.toAlgHom ℚ k L).fieldRange :=
      IntermediateField.adjoin_simple_le_iff.2 ⟨c, hc⟩
    rw [hθ, top_le_iff] at hle
    have hsurj : Function.Surjective (_root_.Algebra.linearMap k L) := fun y =>
      (hle ▸ IntermediateField.mem_top : y ∈ (IsScalarTower.toAlgHom ℚ k L).fieldRange)
    have := (LinearEquiv.ofBijective _ ⟨(algebraMap k L).injective, hsurj⟩).finrank_eq
    rw [finrank_self, h] at this; omega
  · refine (ab_sub_le w _ _).trans ?_
    have h2 : ab w (τ θ) ≤ primB (finrank ℚ L) (dsc L) := hb (w.comap (σ : L →+* L))
    have h3 : ab w θ ≤ primB (finrank ℚ L) (dsc L) := hb w
    change ab w θ + ab w (τ θ) ≤ _
    linarith

namespace Gen

variable (g : Gen k L)

/-- `a + b ω`. -/
noncomputable def elt (a b : 𝓞 k) : 𝓞 L := up a + up b * g.ω

theorem σ_elt (a b : 𝓞 k) : g.σ (g.elt a b) = up a - up b * g.ω := by
  rw [elt, map_add, map_mul, g.σ_up, g.σ_up, g.σ_ω]; ring

include g in
theorem absNorm_ext (q : Ideal (𝓞 k)) : absNorm (ext' (L := L) q) = absNorm q ^ 2 := by
  rw [ext', absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 k) k (𝓞 L) L, g.deg]

theorem σ_mem {q : Ideal (𝓞 k)} {y : 𝓞 L} (h : y ∈ ext' q) : g.σ y ∈ ext' q := by
  have : ext' (L := L) q ≤ (ext' q).comap g.σ := map_le_iff_le_comap.2 fun a ha => by
    rw [mem_comap, mem_comap, show g.σ (algebraMap (𝓞 k) (𝓞 L) a) = up a from g.σ_up a]
    exact mem_map_of_mem _ ha
  exact this h

theorem two_mul_ne : 2 * g.ω ≠ 0 := mul_ne_zero two_ne_zero g.ne

end Gen

theorem isMaximal_of_prime {q : Ideal (𝓞 L)} (hq : Prime q) : q.IsMaximal :=
  (isPrime_of_prime hq).isMaximal hq.ne_zero

/-- Fermat in a quotient of prime cardinality. -/
theorem pow_sub_self_mem {q : Ideal (𝓞 L)} (hq : Prime q) (hp : (absNorm q).Prime)
    (y : 𝓞 L) : y ^ absNorm q - y ∈ q := by
  have := isMaximal_of_prime hq
  let _ : Field (𝓞 L ⧸ q) := Ideal.Quotient.field q
  have : Finite (𝓞 L ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq.ne_zero
  let _ : Fintype (𝓞 L ⧸ q) := Fintype.ofFinite _
  have hc : Fintype.card (𝓞 L ⧸ q) = absNorm q := by
    rw [absNorm_eq_natCard, Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq, map_pow, ← hc, FiniteField.pow_card]

theorem charP_quot {Q : Ideal (𝓞 L)} [Q.IsMaximal] {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 L) ∈ Q) :
    CharP (𝓞 L ⧸ Q) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact h)

namespace Gen

variable (g : Gen k L)

/-- The dichotomy for a prime `q` of prime norm. -/
theorem split_or_inert {q : Ideal (𝓞 k)} (hq : Prime q) (hp : (absNorm q).Prime) :
    ∃ Q : Ideal (𝓞 L), Prime Q ∧ Q ∣ ext' q ∧
      (2 * g.ω ∈ Q ∨ absNorm Q = absNorm q ∨ (Q = ext' q ∧ (absNorm q : 𝓞 L) ∈ Q ∧
        ∀ a b : 𝓞 k, g.elt a b ^ absNorm q - g.σ (g.elt a b) ∈ Q)) := by
  have := isMaximal_of_prime hq
  obtain ⟨Q, hQ, hQo⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q
  have hQ0 : Q ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot hq.ne_zero Q
  have hQp : Prime Q := prime_of_isPrime hQ0 hQ.isPrime
  have hd : Q ∣ ext' q := (liesOver_iff_dvd_map hQ.ne_top).1 hQo
  refine ⟨Q, hQp, hd, ?_⟩
  by_cases h2 : 2 * g.ω ∈ Q
  · exact Or.inl h2
  right
  have hN := g.absNorm_ext q
  have hdN : absNorm Q ∣ absNorm q ^ 2 := hN ▸ map_dvd absNorm hd
  obtain ⟨f, hf, hfe⟩ := (Nat.dvd_prime_pow hp).1 hdN
  have hQ2 : 2 ≤ absNorm Q := by have := two_le_N hQp; rw [N] at this; exact_mod_cast this
  interval_cases f
  · rw [hfe] at hQ2; simp at hQ2
  · exact Or.inl (by rw [hfe, pow_one])
  right
  have hext0 : ext' (L := L) q ≠ ⊥ := fun h => by
    rw [h, absNorm_bot] at hN; exact (pow_pos hp.pos 2).ne hN
  have hQe : Q = ext' q := by
    obtain ⟨J, hJ⟩ := hd
    rw [hJ, map_mul, hfe] at hN
    have : absNorm J = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hN, mul_one])
    rw [hJ, absNorm_eq_one_iff.1 this, mul_top]
  have hpQ : (absNorm q : 𝓞 L) ∈ Q := by
    simpa using (mem_of_liesOver Q q _).1 (absNorm_mem q)
  refine ⟨hQe, hpQ, fun a b => ?_⟩
  set p := absNorm q
  have := Fact.mk hp
  have := charP_quot hp hpQ
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let φ := Ideal.Quotient.mk Q
  have hfix : ∀ c : 𝓞 k, φ (up c) ^ p = φ (up c) := fun c => by
    have := (mem_of_liesOver Q q _).1 (pow_sub_self_mem hq hp c)
    rw [map_sub, map_pow, ← Ideal.Quotient.eq, map_pow] at this; exact this
  have hω : φ g.ω ^ p = -φ g.ω := by
    have hsq : (φ g.ω ^ p) ^ 2 = φ g.ω ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, _root_.sq, ← map_mul, g.mul_self, hfix]
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_left fun he => h2 ?_
    obtain ⟨j, hj⟩ := (mem_bot_iff_intCast p (𝓞 L ⧸ Q)).1
      ((Subfield.mem_bot_iff_pow_eq_self _ p).2 he)
    have hm : g.ω - j ∈ Q := by rw [← Ideal.Quotient.eq, map_intCast]; exact hj.symm
    have hm' := g.σ_mem (hQe ▸ hm)
    rw [← hQe, map_sub, g.σ_ω, map_intCast] at hm'
    convert Q.sub_mem hm hm' using 1; ring
  rw [← Ideal.Quotient.eq]
  change φ _ = φ _
  rw [g.σ_elt, elt]
  simp only [map_pow, map_add, map_mul, map_sub, add_pow_char, mul_pow, hfix, hω]
  ring

end Gen

end QuaternionKernel.Zeta
