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

/-!
# The exponent in Lemma 4

Let `v` be an odd prime and `M ≥ 1` an integer prime to `v` none of whose prime factors is
`±1` modulo `v ^ j`. We produce `N ≥ 1`, not divisible by `v ^ j`, such that every element `x`
of norm one in a quadratic order unramified at the primes of `M` satisfies `x ^ N ≡ 1` mod `M`.
The statement is made in an arbitrary commutative ring.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace OrbitLib

open Finset

/-- `q` is `±1` modulo `v ^ j`. -/
def IsBadPrime (v j q : ℕ) : Prop :=
  ((v ^ j : ℕ) : ℤ) ∣ (q : ℤ) - 1 ∨ ((v ^ j : ℕ) : ℤ) ∣ (q : ℤ) + 1

/-- An exponent killing the units of a quadratic order modulo the `q`-part of `M`. -/
def localExpo (M q : ℕ) : ℕ := (q ^ 2 - 1) * q ^ (M.factorization q - 1)

/-- The exponent `N'` of Lemma 4. -/
def expo (M : ℕ) : ℕ := M.primeFactors.lcm (localExpo M)

theorem sq_sub_one_eq {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q - 1) * (q + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.sub_eq_of_eq_add]; simp; ring

theorem localExpo_pos {M q : ℕ} (hq : q.Prime) : 0 < localExpo M q := by
  have h2 := hq.two_le
  unfold localExpo
  rw [sq_sub_one_eq hq.one_lt.le]
  have : 0 < q - 1 := by omega
  have : 0 < q := hq.pos
  positivity

theorem expo_pos (M : ℕ) : 0 < expo M := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨q, hq, h0⟩ := Finset.lcm_eq_zero_iff.1 h
  exact (localExpo_pos (Nat.prime_of_mem_primeFactors hq)).ne' h0

theorem localExpo_dvd_expo {M q : ℕ} (hq : q ∈ M.primeFactors) : localExpo M q ∣ expo M :=
  Finset.dvd_lcm hq

/-- For odd `v`, a power of `v` dividing `q ^ 2 - 1` divides `q - 1` or `q + 1`. -/
theorem badPrime_of_dvd {v j q : ℕ} (hv : v.Prime) (hv2 : v ≠ 2) (hq : 1 ≤ q)
    (h : v ^ j ∣ q ^ 2 - 1) : IsBadPrime v j q := by
  rw [sq_sub_one_eq hq] at h
  have hnot : ¬ (v ∣ q - 1 ∧ v ∣ q + 1) := by
    rintro ⟨h1, h2⟩
    have h3 : v ∣ 2 := by
      have := Nat.dvd_sub h2 h1
      rwa [show q + 1 - (q - 1) = 2 by omega] at this
    exact hv2 ((Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).1 h3)
  by_cases h1 : v ∣ q - 1
  · have hc : (v ^ j).Coprime (q + 1) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hv).2 fun h2 => hnot ⟨h1, h2⟩)
    left
    have := Int.natCast_dvd_natCast.2 (hc.dvd_of_dvd_mul_right h)
    rwa [Nat.cast_sub hq, Nat.cast_one] at this
  · have hc : (v ^ j).Coprime (q - 1) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hv).2 h1)
    right
    exact_mod_cast Int.natCast_dvd_natCast.2 (hc.dvd_of_dvd_mul_left h)

/-- If `v ^ j` divides an lcm, it divides one of the terms. -/
theorem pow_dvd_of_dvd_lcm {α : Type*} {v j : ℕ} (hv : v.Prime) (hj : 1 ≤ j) (s : Finset α)
    (f : α → ℕ) (h : v ^ j ∣ s.lcm f) : ∃ a ∈ s, v ^ j ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [lcm_empty, Nat.dvd_one] at h
    have := Nat.one_lt_pow (by omega : j ≠ 0) hv.one_lt
    omega
  | insert a s _ ih =>
    rw [lcm_insert] at h
    have key : ∀ m n : ℕ, v ^ j ∣ Nat.lcm m n → v ^ j ∣ m ∨ v ^ j ∣ n := by
      intro m n hmn
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      rw [hv.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hm hn),
        Nat.factorization_lcm hm hn] at hmn
      rw [hv.pow_dvd_iff_le_factorization hm, hv.pow_dvd_iff_le_factorization hn]
      simpa using hmn
    rcases key _ _ h with h | h
    · exact ⟨a, mem_insert_self _ _, h⟩
    · obtain ⟨b, hb, h⟩ := ih h
      exact ⟨b, mem_insert_of_mem hb, h⟩

/-- `ord_v N' < j`. -/
theorem not_dvd_expo {v j M : ℕ} (hv : v.Prime) (hv2 : v ≠ 2) (hj : 1 ≤ j) (hM : ¬ v ∣ M)
    (hbad : ∀ q ∈ M.primeFactors, ¬ IsBadPrime v j q) : ¬ v ^ j ∣ expo M := by
  intro h
  obtain ⟨q, hq, hd⟩ := pow_dvd_of_dvd_lcm hv hj _ _ h
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hne : v ≠ q := fun e => hM (e ▸ Nat.dvd_of_mem_primeFactors hq)
  have hc : (v ^ j).Coprime (q ^ (M.factorization q - 1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hv hqp).2 hne)
  exact hbad q hq (badPrime_of_dvd hv hv2 hqp.one_lt.le (hc.dvd_of_dvd_mul_right hd))

section Ring

variable {R : Type*} [CommRing R]

/-- Coprime natural divisors multiply. -/
theorem natCast_mul_dvd {a b : ℕ} (h : a.Coprime b) {y : R} (ha : (a : R) ∣ y)
    (hb : (b : R) ∣ y) : ((a * b : ℕ) : R) ∣ y := by
  rw [Nat.cast_mul]
  exact (Nat.Coprime.cast h : IsCoprime (a : R) b).mul_dvd ha hb

/-- Divisibility by `M` follows from divisibility by its prime power parts. -/
theorem natCast_dvd_of_prime_pow {M : ℕ} (hM : M ≠ 0) {y : R}
    (h : ∀ q ∈ M.primeFactors, (q : R) ^ M.factorization q ∣ y) : (M : R) ∣ y := by
  have key : ∀ s ⊆ M.primeFactors, ((∏ q ∈ s, q ^ M.factorization q : ℕ) : R) ∣ y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hs
      rw [prod_insert ha]
      have has := hs (mem_insert_self a s)
      refine natCast_mul_dvd ?_ (by exact_mod_cast h a has) (ih ((subset_insert a s).trans hs))
      refine Nat.Coprime.prod_right fun b hb => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors has)
        (Nat.prime_of_mem_primeFactors (hs (mem_insert_of_mem hb)))).2 fun e => ha (e ▸ hb)
  have := key _ subset_rfl
  rwa [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hM]
    at this

theorem dvd_pow_sub_one_of_dvd {d x : R} {m n : ℕ} (h : d ∣ x ^ m - 1) (hmn : m ∣ n) :
    d ∣ x ^ n - 1 := by
  obtain ⟨k, rfl⟩ := hmn
  rw [pow_mul]
  exact h.trans (by simpa using sub_dvd_pow_sub_pow (x ^ m) 1 k)

/-- If `x ^ (q ^ 2 - 1) ≡ 1` modulo every prime `q ∣ M`, then `x ^ expo M ≡ 1` modulo `M`. -/
theorem dvd_pow_expo_sub_one {M : ℕ} (hM : M ≠ 0) {x : R}
    (h : ∀ q ∈ M.primeFactors, (q : R) ∣ x ^ (q ^ 2 - 1) - 1) : (M : R) ∣ x ^ expo M - 1 := by
  refine natCast_dvd_of_prime_pow hM fun q hq => ?_
  refine dvd_pow_sub_one_of_dvd ?_ (localExpo_dvd_expo hq)
  have hpos : 1 ≤ M.factorization q :=
    (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hM
      (Nat.dvd_of_mem_primeFactors hq)
  have := dvd_sub_pow_of_dvd_sub (h q hq) (M.factorization q - 1)
  rw [Nat.sub_add_cancel hpos, one_pow, ← pow_mul] at this
  exact this

/-! ### The congruence modulo a single prime -/

theorem int_dvd_pow_sub_self {q : ℕ} (hq : q.Prime) (t : ℤ) : (q : ℤ) ∣ t ^ q - t := by
  have := Fact.mk hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

/-- Euler's criterion in weak form: `D ^ (q / 2) ≡ ±1` mod `q`. -/
theorem int_dvd_pow_half {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {D : ℤ} (hD : ¬ (q : ℤ) ∣ D) :
    (q : ℤ) ∣ D ^ (q / 2) - 1 ∨ (q : ℤ) ∣ D ^ (q / 2) + 1 := by
  have := Fact.mk hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hD ⊢
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hodd : q - 1 = q / 2 * 2 := by
    have := Nat.odd_iff.1 (hq.odd_of_ne_two hq2); omega
  have h1 := ZMod.pow_card_sub_one_eq_one hD
  rw [hodd, pow_mul, sq, mul_self_eq_one_iff] at h1
  rcases h1 with h1 | h1
  · left; rw [h1, sub_self]
  · right; rw [h1, neg_add_cancel]

/-- In a ring where `q` vanishes, a norm-one element `x` with `2x = t + b ω`, `ω ^ 2 = D`
and `q ∤ D` satisfies `x ^ (q ^ 2 - 1) = 1`. -/
theorem pow_sq_sub_one_eq_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h0 : (q : R) = 0)
    {x ω : R} {t b D : ℤ} (hD : ¬ (q : ℤ) ∣ D) (hω : ω ^ 2 = D) (hx : 2 * x = t + b * ω)
    (hn : x * (t - x) = 1) : x ^ (q ^ 2 - 1) = 1 := by
  have cast0 : ∀ z : ℤ, (q : ℤ) ∣ z → (z : R) = 0 := fun z ⟨w, hw⟩ => by
    rw [hw]; push_cast; rw [h0, zero_mul]
  have frob : ∀ z : ℤ, (z : R) ^ q = z := fun z => by
    have := cast0 _ (int_dvd_pow_sub_self hq z)
    push_cast at this; exact sub_eq_zero.1 this
  have add : ∀ u w : R, (u + w) ^ q = u ^ q + w ^ q := fun u w => by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hq u w
    rw [hr, h0]; ring
  have hodd : q = 2 * (q / 2) + 1 := by
    have := Nat.odd_iff.1 (hq.odd_of_ne_two hq2); omega
  have hωq : ω ^ q = (D : R) ^ (q / 2) * ω := by
    conv_lhs => rw [hodd]
    rw [pow_succ, pow_mul, hω]
  have h2 : (2 : R) ^ q = 2 := by exact_mod_cast frob 2
  -- `2` is invertible
  have hinv : ∀ u w : R, 2 * u = 2 * w → u = w := fun u w e => by
    have : (q : R) = 2 * ((q / 2 : ℕ) : R) + 1 := by
      conv_lhs => rw [hodd]
      push_cast; ring
    linear_combination (-((q / 2 : ℕ) : R)) * e + (u - w) * (this.symm.trans h0)
  have key : 2 * x ^ q = t + b * ((D : R) ^ (q / 2) * ω) := by
    rw [← h2, ← mul_pow, hx, add, mul_pow, frob, frob, hωq]
  rw [sq_sub_one_eq hq.one_lt.le]
  rcases int_dvd_pow_half hq hq2 hD with h | h
  · have h' := cast0 _ h
    push_cast at h'
    rw [sub_eq_zero.1 h', one_mul, ← hx] at key
    have e := hinv _ _ key
    have hu : IsUnit x := IsUnit.of_mul_eq_one _ hn
    have : x ^ (q - 1) = 1 := by
      apply hu.mul_left_cancel
      rw [← pow_succ', Nat.sub_add_cancel hq.one_lt.le, e, mul_one]
    rw [pow_mul, this, one_pow]
  · have h' := cast0 _ h
    push_cast at h'
    rw [eq_neg_of_add_eq_zero_left h'] at key
    have e : x ^ q = t - x := hinv _ _ (by linear_combination key + hx)
    rw [mul_comm, pow_mul, pow_succ', e, hn, one_pow]

/-- The same congruence modulo `q` in any commutative ring. The hypotheses are needed only
modulo `q`, so that `x` may have denominators prime to `q`. -/
theorem dvd_pow_sq_sub_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {x ω : R} {t b D : ℤ} (hD : ¬ (q : ℤ) ∣ D) (hω : (q : R) ∣ ω ^ 2 - D)
    (hx : (q : R) ∣ 2 * x - (t + b * ω)) (hn : (q : R) ∣ x * (t - x) - 1) :
    (q : R) ∣ x ^ (q ^ 2 - 1) - 1 := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
    map_pow, map_add, map_intCast, map_one, map_ofNat, sub_eq_zero] at hω hx hn ⊢
  refine pow_sq_sub_one_eq_one hq hq2 ?_ hD hω hx hn
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- **Lemma 4, arithmetic part.** -/
theorem exists_expo {v j M : ℕ} (hv : v.Prime) (hv2 : v ≠ 2) (hj : 1 ≤ j) (hM0 : M ≠ 0)
    (hM : ¬ v ∣ M) (hbad : ∀ q ∈ M.primeFactors, ¬ IsBadPrime v j q) {x : R}
    (h : ∀ q ∈ M.primeFactors, (q : R) ∣ x ^ (q ^ 2 - 1) - 1) :
    ∃ N, 0 < N ∧ ¬ v ^ j ∣ N ∧ (M : R) ∣ x ^ N - 1 :=
  ⟨expo M, expo_pos M, not_dvd_expo hv hv2 hj hM hbad, dvd_pow_expo_sub_one hM0 h⟩

end Ring

/-- Lifting the exponent: if `ord_v (a - 1) = i ≥ 1` and `v ^ j ∤ N`, then
`1 ≤ ord_v (a ^ N - 1) < i + j`. -/
theorem depth_pow_sub_one {R : Type*} [CommRing R] [IsDomain R] {v i j N : ℕ} (hv : v.Prime)
    (hv2 : v ≠ 2) (hp : Prime (v : R)) (hi : 1 ≤ i) {a : R} (ha : (v : R) ^ i ∣ a - 1)
    (ha' : ¬ (v : R) ^ (i + 1) ∣ a - 1) (hN : ¬ v ^ j ∣ N) :
    (v : R) ^ i ∣ a ^ N - 1 ∧ ¬ (v : R) ^ (i + j) ∣ a ^ N - 1 := by
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero _)
  refine ⟨ha.trans (by simpa using sub_dvd_pow_sub_pow a 1 N), fun h => ?_⟩
  have h1 : (v : R) ∣ a - 1 := (dvd_pow_self _ (by omega)).trans ha
  have hna : ¬ (v : R) ∣ a := fun h' => hp.not_dvd_one (by simpa using dvd_sub h' h1)
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 v hv.ne_one
  have he : e < j := by
    by_contra hc
    exact hN ((pow_dvd_pow v (not_lt.1 hc)).trans (dvd_mul_right _ _))
  have hem : emultiplicity (v : R) (a - 1) = i :=
    emultiplicity_eq_coe.2 ⟨ha, ha'⟩
  have hm' : ¬ (v : R) ∣ (m : R) := fun h' => by
    have hc : IsCoprime (v : R) (m : R) :=
      Nat.Coprime.cast ((Nat.Prime.coprime_iff_not_dvd hv).2 hm)
    exact hp.not_isUnit (isCoprime_self.1 (hc.of_isCoprime_of_dvd_right h'))
  have h2 := emultiplicity_pow_prime_pow_sub_pow_prime_pow hp (hv.odd_of_ne_two hv2) h1 hna e
  rw [one_pow, hem] at h2
  have h3 : (v : R) ∣ a ^ v ^ e - 1 := h1.trans (by simpa using sub_dvd_pow_sub_pow a 1 _)
  have h4 := emultiplicity_pow_sub_pow_of_prime hp h3 (fun h' => hna (hp.dvd_of_dvd_pow h')) hm'
  rw [one_pow, ← pow_mul, h2] at h4
  have h5 := (pow_dvd_iff_le_emultiplicity).1 h
  rw [h4] at h5
  have : i + j ≤ i + e := by exact_mod_cast h5
  omega

end OrbitLib
