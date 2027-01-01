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

public import TernaryKernel.Layers.Adeles
public import TernaryKernel.Layers.SL3

/-!
# Valuations of `ℚ_v` and levels
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open TernaryKernel NumberField IsDedekindDomain Filter Topology

noncomputable section

/-- `x ∈ p^n ℤ_p`. -/
def VDeep (v : Place) (n : ℤ) (x : Kv v) : Prop := Valued.v x ≤ WithZero.exp (-n)

/-- `g ≡ 1 mod p^n`, entrywise. -/
def SLCong {v : Place} (n : ℕ) (g : SL3 (Kv v)) : Prop :=
  ∀ i j, VDeep v n ((g : M3 (Kv v)) i j - (1 : M3 (Kv v)) i j)

/-- `g = diag(d)`. -/
def IsDiag {R : Type} [CommRing R] (g : SL3 R) (d : Fin 3 → R) : Prop :=
  (g : M3 R) = Matrix.diagonal d

/-! ## Valuations -/

theorem natCast_ne_zero' (v : Place) {n : ℕ} (hn : n ≠ 0) : (n : Kv v) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ (Kv v))]
  exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)

theorem prime_prime (v : Place) : v.prime.Prime := Rat.HeightOneSpectrum.prime_natGenerator v

theorem prime_ne_zero (v : Place) : (v.prime : Kv v) ≠ 0 :=
  natCast_ne_zero' v (prime_prime v).ne_zero

theorem valued_natCast (v : Place) (n : ℕ) :
    Valued.v (n : Kv v) = v.intValuation (n : 𝓞 ℚ) := by
  rw [← valued_algebraMap]; simp

theorem valued_prime (v : Place) : Valued.v (v.prime : Kv v) = WithZero.exp (-1 : ℤ) := by
  rw [valued_natCast]
  refine v.intValuation_singleton (Nat.cast_ne_zero.2 (prime_prime v).ne_zero) ?_
  ext r
  obtain ⟨z, rfl⟩ := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.surjective r
  rw [Ideal.mem_span_singleton, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm,
    map_dvd_iff, ← Ideal.mem_span_singleton, Rat.HeightOneSpectrum.span_natGenerator]
  have := Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    (I := v.asIdeal) (x := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm z)
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

theorem valued_prime_pow (v : Place) (k : ℕ) :
    Valued.v ((v.prime : Kv v) ^ k) = WithZero.exp (-(k : ℤ)) := by
  rw [map_pow, valued_prime, ← WithZero.exp_nsmul]; simp

theorem valued_of_factorization (v : Place) {n : ℕ} (hn : n ≠ 0) :
    Valued.v (n : Kv v) = WithZero.exp (-(n.factorization v.prime : ℤ)) := by
  have hnd := Nat.not_dvd_ordCompl (prime_prime v) hn
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n v.prime]
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, valued_prime_pow, valued_natCast,
    HeightOneSpectrum.intValuation_eq_one_iff.2 (mt (prime_dvd_iff v _).2 hnd), mul_one]

theorem vdeep_zero {v : Place} {x : Kv v} : VDeep v 0 x ↔ x ∈ Ov v := by
  simp [VDeep, HeightOneSpectrum.mem_adicCompletionIntegers]

theorem vdeep_iff {v : Place} {k : ℕ} {t : Kv v} (ht : Valued.v t = WithZero.exp (-(k : ℤ)))
    (x : Kv v) : VDeep v k x ↔ t⁻¹ * x ∈ Ov v := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, ht,
    VDeep, inv_mul_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), mul_one]

theorem vdeep_pow_iff {v : Place} (k : ℕ) (x : Kv v) :
    VDeep v k x ↔ ((v.prime : Kv v) ^ k)⁻¹ * x ∈ Ov v := vdeep_iff (valued_prime_pow v k) x

theorem vdeep_add {v : Place} {k : ℤ} {x y : Kv v} (hx : VDeep v k x) (hy : VDeep v k y) :
    VDeep v k (x + y) := (Valuation.map_add _ _ _).trans (max_le hx hy)

theorem vdeep_neg {v : Place} {k : ℤ} {x : Kv v} (hx : VDeep v k x) : VDeep v k (-x) := by
  rwa [VDeep, Valuation.map_neg]

theorem vdeep_mul_right {v : Place} {k : ℤ} {x y : Kv v} (hx : VDeep v k x) (hy : y ∈ Ov v) :
    VDeep v k (x * y) := by
  rw [VDeep, map_mul]; exact (mul_le_of_le_one_right' hy).trans hx

theorem vdeep_null {v : Place} (k : ℤ) : VDeep v k 0 := by simp [VDeep]

open Classical in
/-- The places dividing `n`. -/
def placesOf (n : ℕ) : Finset Place :=
  n.primeFactors.attach.image fun p =>
    Rat.HeightOneSpectrum.primesEquiv.symm ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

open Classical in
theorem mem_placesOf {n : ℕ} (hn : n ≠ 0) {v : Place} : v ∈ placesOf n ↔ v.prime ∣ n := by
  simp only [placesOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨p, ⟨hp, hd, -⟩, rfl⟩
    have : Place.prime (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩ : Place) = p :=
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)
    rwa [this]
  · intro h
    exact ⟨v.prime, ⟨prime_prime v, h, hn⟩, Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v⟩

/-- A level: a nonzero natural number. -/
abbrev Lev : Type := {n : ℕ // n ≠ 0}

/-- The level `1`. -/
def lev1 : Lev := ⟨1, one_ne_zero⟩

/-- The level `p^k`. -/
def levPow (v : Place) (k : ℕ) : Lev := ⟨v.prime ^ k, pow_ne_zero _ (prime_prime v).ne_zero⟩

theorem levPow_fac (v : Place) (k : ℕ) : (levPow v k).1.factorization v.prime = k := by
  simp [levPow, Nat.factorization_pow, (prime_prime v).factorization_self]

theorem fac_le_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (p : ℕ) :
    m.factorization p ≤ (m * n).factorization p := by
  rw [Nat.factorization_mul hm hn]; simp

end

end LayerLib
