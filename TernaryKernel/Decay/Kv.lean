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

public import TernaryKernel.Defs
public import TernaryKernel.Decay.Main
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation

/-! # The `p`-adic filtration of `ℚ_v` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Dc

open TernaryKernel NumberField IsDedekindDomain WithZero

noncomputable section

/-- Keeps the `ℚ`-algebra structure of `ℚ_v` used in the statement, which the `CharZero`
instance of `TauCeti` would otherwise displace. -/
instance (priority := high) algKv (v : Place) : Algebra ℚ (Kv v) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {v : Place}

theorem asIdeal_eq (v : Place) : v.asIdeal = Ideal.span {(v.prime : 𝓞 ℚ)} := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h := Rat.HeightOneSpectrum.span_natGenerator v
  have h2 : Ideal.map e (Ideal.span {(v.prime : 𝓞 ℚ)}) = Ideal.map e v.asIdeal := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]; exact h
  have h3 := congrArg (Ideal.comap e) h2
  rwa [Ideal.comap_map_of_bijective e e.bijective, Ideal.comap_map_of_bijective e e.bijective,
    eq_comm] at h3

theorem valued_algebraMap_aux {K : Type} [Field K] [Algebra (𝓞 ℚ) K] [IsFractionRing (𝓞 ℚ) K]
    (v : Place) (q : K) : Valued.v (algebraMap K (v.adicCompletion K) q) = v.valuation K q :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v q

theorem valued_ratCast (q : ℚ) : Valued.v (q : Kv v) = v.valuation ℚ q := by
  rw [← valued_algebraMap_aux, eq_ratCast]

theorem valued_intCast (z : ℤ) : Valued.v (z : Kv v) = v.intValuation (z : 𝓞 ℚ) := by
  rw [← v.valuation_of_algebraMap (K := ℚ), ← valued_ratCast]
  simp

theorem valued_intCast_le_iff (z : ℤ) (n : ℕ) :
    Valued.v (z : Kv v) ≤ exp (-(n : ℤ)) ↔ (v.prime : ℤ) ^ n ∣ z := by
  rw [valued_intCast, HeightOneSpectrum.intValuation_le_pow_iff_mem, asIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have := map_dvd_iff Rat.ringOfIntegersEquiv (a := (v.prime : 𝓞 ℚ) ^ n) (b := (z : 𝓞 ℚ))
  simpa using this.symm

theorem valued_le_succ {n : ℤ} {x : Kv v} (h : ¬ exp (-n) ≤ Valued.v x) :
    Valued.v x ≤ exp (-(n + 1)) := by
  rw [not_le] at h
  by_cases hx : Valued.v x = 0
  · simp [hx]
  rw [← exp_log hx] at h ⊢
  rw [exp_lt_exp] at h
  rw [exp_le_exp]; omega

theorem valued_prime : Valued.v (v.prime : Kv v) = exp (-1) := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  rw [← Int.cast_natCast]
  refine le_antisymm (by simpa using (valued_intCast_le_iff (v := v) v.prime 1).2 (by simp))
    (not_lt.1 fun h ↦ ?_)
  have := (valued_intCast_le_iff (v := v) v.prime 2).1 (valued_le_succ (n := 1) (not_le.2 h))
  have h2 : v.prime ^ 2 ∣ v.prime := by exact_mod_cast this
  have := Nat.le_of_dvd hp.pos h2
  nlinarith [hp.two_le]

theorem valued_prime_pow (n : ℕ) : Valued.v ((v.prime : Kv v) ^ n) = exp (-(n : ℤ)) := by
  rw [map_pow, valued_prime, ← exp_nsmul]; simp

theorem natCast_ne_zero_kv {n : ℕ} (hn : n ≠ 0) : (n : Kv v) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ (Kv v))]
  exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)

theorem mem_O {x : Kv v} : x ∈ (v.adicCompletionIntegers ℚ).toSubring ↔ Valued.v x ≤ 1 :=
  Iff.rfl

/-- The filtration of `ℚ_v` by the powers of `p ℤ_v`. -/
def loc (v : Place) : Loc (Kv v) where
  p := v.prime
  prime := Rat.HeightOneSpectrum.prime_natGenerator v
  O := (v.adicCompletionIntegers ℚ).toSubring
  ne := natCast_ne_zero_kv (Rat.HeightOneSpectrum.prime_natGenerator v).ne_zero
  nat_ne _ := natCast_ne_zero_kv
  approx x hx k := by
    obtain ⟨r, hr⟩ := v.exists_valued_sub_le (K := ℚ) ⟨x, hx⟩ k
    obtain ⟨z, rfl⟩ : ∃ z : ℤ, (z : 𝓞 ℚ) = r :=
      ⟨Rat.ringOfIntegersEquiv r, Rat.ringOfIntegersEquiv.injective (map_intCast _ _)⟩
    refine ⟨z, ?_⟩
    rw [mem_O]
    rw [map_div₀, valued_prime_pow, div_le_one₀ (zero_lt_iff.2 exp_ne_zero)]
    simpa using hr
  inv_mem m hm := by
    have h1 : Valued.v (m : Kv v) = 1 := by
      refine le_antisymm (by rw [valued_intCast]; exact v.intValuation_le_one _)
        (not_lt.1 fun h ↦ hm ?_)
      simpa using (valued_intCast_le_iff (v := v) m 1).1
        (valued_le_succ (n := 0) (not_le.2 (by simpa using h)))
    rw [mem_O]
    rw [map_inv₀, h1, inv_one]
  exh x := by
    by_cases hx : Valued.v x = 0
    · refine ⟨0, ?_⟩
      rw [mem_O]
      simp [hx]
    obtain ⟨k, hk⟩ : ∃ k, Valued.v x = exp k := ⟨_, (exp_log hx).symm⟩
    refine ⟨k.toNat, ?_⟩
    rw [mem_O]
    rw [map_mul, valued_prime_pow, hk, ← exp_add, ← exp_zero, exp_le_exp]; omega

theorem mem_loc_O {x : Kv v} : x ∈ (loc v).O ↔ x ∈ v.adicCompletionIntegers ℚ := Iff.rfl

@[simp] theorem loc_p : (loc v).p = v.prime := rfl

end

end ShellLib.Dc
