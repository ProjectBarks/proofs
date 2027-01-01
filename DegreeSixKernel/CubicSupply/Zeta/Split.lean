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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CubicSupply.Zeta.Closure
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Splitting of rational primes in a cubic field -/

set_option linter.all false

namespace CubicSupply.Zeta

open NumberField Module Finset Ideal Real

noncomputable section
section Gen

variable {L : Type*} [Field L] [NumberField L]

theorem isMaximal_of_prime {q : Ideal (𝓞 L)} (hq : Prime q) : q.IsMaximal :=
  (isPrime_of_prime hq).isMaximal hq.ne_zero

theorem charP_quot {Q : Ideal (𝓞 L)} [Q.IsMaximal] {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 L) ∈ Q) :
    CharP (𝓞 L ⧸ Q) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact h)

theorem absNorm_span_p (p : ℕ) : absNorm (span {(p : 𝓞 L)}) = p ^ finrank ℚ L := by
  rw [absNorm_span_natCast, RingOfIntegers.rank]

theorem rp_eq {q : Ideal (𝓞 L)} (hq : Prime q) {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 L) ∈ q) :
    rp q = p := by
  obtain ⟨f, hf, -, -, hr, he⟩ := rp_spec hq
  have hd := map_dvd absNorm (dvd_span_singleton.2 h)
  rw [absNorm_span_p, he] at hd
  exact (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow ((dvd_pow_self _ hf.ne').trans hd))

theorem prime_of_max {q : Ideal (𝓞 L)} (hq : q.IsMaximal) {y : 𝓞 L} (hy : y ≠ 0) (hm : y ∈ q) :
    Prime q := prime_of_isPrime (fun h => hy (by simpa [h] using hm)) hq.isPrime

theorem exists_prime_above {p : ℕ} (hp : p.Prime) : ∃ q : Ideal (𝓞 L), Prime q ∧ (p : 𝓞 L) ∈ q := by
  have hne : span {(p : 𝓞 L)} ≠ ⊤ := fun e => by
    have := absNorm_span_p (L := L) p
    rw [e, absNorm_top] at this
    exact (Nat.one_lt_pow finrank_pos.ne' hp.one_lt).ne this
  obtain ⟨q, hq, hle⟩ := exists_le_maximal _ hne
  have hm : (p : 𝓞 L) ∈ q := hle (mem_span_singleton_self _)
  exact ⟨q, prime_of_max hq (Nat.cast_ne_zero.2 hp.ne_zero) hm, hm⟩

theorem prime_of_absNorm {q : Ideal (𝓞 L)} (h : (absNorm q).Prime) : Prime q :=
  prime_of_isPrime (fun e => h.ne_zero (by rw [e, absNorm_bot]))
    (isPrime_of_irreducible_absNorm h)

end Gen

theorem dvd_of_el_eq_zero {R E : Type*} [CommRing R] [Field E] {p : ℕ} [Fact p.Prime] [CharP E p]
    {b c i j k : ℤ} {t : R} (hno : ∀ x : ZMod p, cub (b : ZMod p) c x ≠ 0) (φ : R →+* E)
    (ht : cub (b : E) c (φ t) = 0) (h : φ (el t i j k) = 0) :
    (p : ℤ) ∣ i ∧ (p : ℤ) ∣ j ∧ (p : ℤ) ∣ k := by
  simp only [map_el, map_intCast] at h
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact el_eq_zero (ZMod.castHom (dvd_refl p) E) hno (by simpa using ht) (by simpa using h)

/-- Nodes `i + j x + k x²` with coordinates below `T`. -/
abbrev Nd (T : ℕ) := Fin T × Fin T × Fin T

def nd {R : Type*} [CommRing R] {T : ℕ} (x : R) (a : Nd T) : R :=
  el x (a.1 : ℕ) (a.2.1 : ℕ) (a.2.2 : ℕ)

theorem nd_sub {R : Type*} [CommRing R] {T : ℕ} (x : R) (a a' : Nd T) :
    nd x a - nd x a' = el x (((a.1 : ℕ) : ℤ) - (a'.1 : ℕ) : ℤ)
      ((((a.2.1 : ℕ) : ℤ) - (a'.2.1 : ℕ) : ℤ)) ((((a.2.2 : ℕ) : ℤ) - (a'.2.2 : ℕ) : ℤ)) := by
  simp only [nd, el]; push_cast; ring

theorem fin_eq_of_dvd {T p : ℕ} (hT : T ≤ p) {i j : Fin T}
    (h : (p : ℤ) ∣ ((i : ℕ) : ℤ) - (j : ℕ)) : i = j := by
  have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]

namespace Clo

variable (g : Clo L K)

/-- The cubic has no root modulo `p`. -/
def Inert (p : ℕ) : Prop := p.Prime ∧ ∀ x : ZMod p, cub (g.b : ZMod p) g.c x ≠ 0

theorem dsc_ne : dsc3 g.b g.c ≠ 0 := fun h => dsc3_ne_zero g.noroot (by
  have := congrArg (Int.castRingHom ℚ) h
  rwa [map_dsc3, map_zero] at this)

/-- A prime at which the cubic has a root lies below a prime of degree one. -/
theorem exists_split {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ dsc3 g.b g.c) (hi : ¬ g.Inert p) :
    ∃ q : Ideal (𝓞 L), Prime q ∧ absNorm q = p := by
  simp only [Inert, hp, true_and, not_forall, not_not] at hi
  obtain ⟨x, hx⟩ := hi
  have := Fact.mk hp
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective x
  have hr : (p : ℤ) ∣ cub g.b g.c r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [cub] using hx
  obtain ⟨m, hm⟩ := hr
  let I : Ideal (𝓞 L) := span {(p : 𝓞 L), g.θ - r}
  have hI : I ≠ ⊤ := fun e => by
    obtain ⟨u, v, huv⟩ := mem_span_pair.1 ((eq_top_iff_one I).1 e)
    apply hd (g.bad p true (r ^ 2 + g.b) r 1 rfl ?_)
    have h0 := g.root
    have hm' : cub (g.b : 𝓞 L) g.c r = p * m := by
      simpa [cub] using congrArg (Int.castRingHom (𝓞 L)) hm
    refine ⟨u * (g.θ ^ 2 + g.θ * r + r ^ 2 + g.b) - v * m, ?_⟩
    unfold cub at h0 hm'
    unfold el; push_cast
    linear_combination (-(g.θ ^ 2 + g.θ * r + r ^ 2 + g.b)) * huv + v * h0 - v * hm'
  obtain ⟨q, hq, hle⟩ := exists_le_maximal _ hI
  have hpq : (p : 𝓞 L) ∈ q := hle (subset_span (by simp))
  have hθq : g.θ - r ∈ q := hle (subset_span (by simp))
  have hqp := prime_of_max hq (Nat.cast_ne_zero.2 hp.ne_zero) hpq
  obtain ⟨f, hf, hf3, -, -, he⟩ := rp_spec hqp
  rw [rp_eq hqp hp hpq] at he
  rw [g.degL] at hf3
  obtain ⟨J, hJ⟩ := dvd_span_singleton.2 hpq
  have hN := absNorm_span_p (L := L) p
  rw [hJ, map_mul, he, g.degL] at hN
  interval_cases f
  · exact ⟨q, hqp, by rw [he, pow_one]⟩
  · have : absNorm J = p := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hN]; ring)
    exact ⟨J, prime_of_absNorm (this ▸ hp), this⟩
  · have : absNorm J = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) (by rw [hN, mul_one])
    rw [absNorm_eq_one_iff.1 this, mul_top] at hJ
    rw [← hJ] at hθq
    refine absurd (g.bad p false (-r) 1 0 rfl ?_) hd
    convert mem_span_singleton.1 hθq using 1
    unfold el; push_cast; ring

/-- Nodes are distinct modulo a prime above an inert prime. -/
theorem nd_inj {p T : ℕ} (hi : g.Inert p) (hT : T ≤ p) {Q : Ideal (𝓞 K)} (hQ : Prime Q)
    (hpQ : (p : 𝓞 K) ∈ Q) {a a' : Nd T} (h : nd g.t a - nd g.t a' ∈ Q) : a = a' := by
  have := isMaximal_of_prime hQ
  have := charP_quot hi.1 hpQ
  have := Fact.mk hi.1
  let _ : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  let φ := Ideal.Quotient.mk Q
  have ht : cub (g.b : 𝓞 K ⧸ Q) g.c (φ g.t) = 0 := by
    simpa [map_cub] using congrArg φ g.root_t
  rw [nd_sub, ← Ideal.Quotient.eq_zero_iff_mem] at h
  obtain ⟨h1, h2, h3⟩ := dvd_of_el_eq_zero hi.2 φ ht h
  exact Prod.ext (fin_eq_of_dvd hT h1) (Prod.ext (fin_eq_of_dvd hT h2) (fin_eq_of_dvd hT h3))

theorem le_absNorm {p : ℕ} (hi : g.Inert p) {Q : Ideal (𝓞 K)} (hQ : Prime Q)
    (hpQ : (p : 𝓞 K) ∈ Q) : p ^ 3 ≤ absNorm Q := by
  have : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ.ne_zero
  have := Nat.card_le_card_of_injective (fun a : Nd p => Ideal.Quotient.mk Q (nd g.t a))
    fun a a' h => g.nd_inj hi le_rfl hQ hpQ (Ideal.Quotient.eq.1 h)
  rw [absNorm_eq_natCard]
  simpa [pow_succ, mul_assoc] using this

theorem frob_nd {p T : ℕ} (hp : p.Prime) {Q : Ideal (𝓞 K)} (hQ : Prime Q)
    (hpQ : (p : 𝓞 K) ∈ Q) (h : g.t ^ p - g.s ∈ Q) (a : Nd T) :
    nd g.t a ^ p - nd g.s a ∈ Q := by
  have := isMaximal_of_prime hQ
  have := charP_quot hp hpQ
  have := Fact.mk hp
  let _ : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  rw [← Ideal.Quotient.eq, map_pow] at h ⊢
  have hn : ∀ n : ℕ, (n : 𝓞 K ⧸ Q) ^ p = n := fun n => by
    rw [← frobenius_def, map_natCast]
  simp only [nd, el, map_add, map_mul, map_pow, map_natCast, add_pow_char, mul_pow, hn, h]
  rw [pow_right_comm, h]

/-- Above an inert prime there is a prime of `K` modulo which `t ^ p = s`. -/
theorem exists_frob {p : ℕ} (hi : g.Inert p) :
    ∃ Q : Ideal (𝓞 K), Prime Q ∧ (p : 𝓞 K) ∈ Q ∧ g.t ^ p - g.s ∈ Q := by
  obtain ⟨Q, hQ, hpQ⟩ := exists_prime_above (L := K) hi.1
  have := isMaximal_of_prime hQ
  have := charP_quot hi.1 hpQ
  have := Fact.mk hi.1
  let _ : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  let φ := Ideal.Quotient.mk Q
  have ht : cub (g.b : 𝓞 K ⧸ Q) g.c (φ g.t) = 0 := by
    simpa [map_cub] using congrArg φ g.root_t
  have hs : φ g.s ^ 2 + φ g.t * φ g.s + φ g.t ^ 2 + g.b = 0 := by
    simpa using congrArg φ g.cof
  have hz : cub (g.b : 𝓞 K ⧸ Q) g.c (φ g.t ^ p) = 0 := by
    have := congrArg (frobenius (𝓞 K ⧸ Q) p) ht
    rwa [map_cub, map_intCast, map_intCast, map_zero] at this
  rcases cub_cases ht hs hz with e | e | e
  · exfalso
    obtain ⟨j, hj⟩ := (mem_bot_iff_intCast p (𝓞 K ⧸ Q)).1
      ((Subfield.mem_bot_iff_pow_eq_self _ p).2 e)
    rw [← hj] at ht
    have : ((cub g.b g.c j : ℤ) : 𝓞 K ⧸ Q) = 0 := by simpa [cub] using ht
    rw [CharP.intCast_eq_zero_iff _ p, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact hi.2 j (by simpa [cub] using this)
  · exact ⟨Q, hQ, hpQ, by rw [← Ideal.Quotient.eq, map_pow]; exact e⟩
  · have h1 : (p : 𝓞 K) ∈ Q.comap g.τ := by rwa [mem_comap, map_natCast]
    have h0 : Q.comap g.τ ≠ ⊥ := fun e => Nat.cast_ne_zero.2 hi.1.ne_zero
      (show (p : 𝓞 K) = 0 by simpa [e] using h1)
    refine ⟨Q.comap g.τ, prime_of_isPrime h0 inferInstance, h1, ?_⟩
    rw [mem_comap, map_sub, map_pow, g.τ_t, g.τ_s, ← Ideal.Quotient.eq, map_pow, map_sub, map_neg]
    exact e

end Clo

end

end CubicSupply.Zeta
end
