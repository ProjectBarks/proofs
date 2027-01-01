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

public import CubicKernel.Base
public import CubicKernel.KernelCount.Interface

@[expose] public section

/-! # Stable range one for Z/q -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

variable {q : ℕ}

/-- An integer that vanishes modulo exactly the chosen prime factors of `q`. -/
theorem exists_sel (hq : q ≠ 0) (P : ℕ → Prop) : ∃ t : ℤ, ∀ p : ℕ, p.Prime → p ∣ q →
    ((t : ZMod p) = 0 ↔ P p) := by
  classical
  refine ⟨((q.primeFactorsList.filter fun p ↦ P p).prod : ℕ), fun p hp hpq ↦ ?_⟩
  rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff, hp.prime.dvd_prod_iff]
  constructor
  · rintro ⟨r, hr, hd⟩
    rw [List.mem_filter, decide_eq_true_eq] at hr
    rw [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactorsList hr.1)).1 hd]; exact hr.2
  · exact fun h ↦ ⟨p, List.mem_filter.2 ⟨(Nat.mem_primeFactorsList hq).2 ⟨hp, hpq⟩,
      decide_eq_true h⟩, dvd_rfl⟩

theorem isUnit_of_primes {a : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ∣ q → (a : ZMod p) ≠ 0) : IsUnit (a : ZMod q) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]
  exact Nat.coprime_of_dvd fun p hp hpq hpa ↦ h p hp hpq
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hpa)))

/-- `ℤ/q` has stable range one, for triples. -/
theorem exists_unit3 (hq : q ≠ 0) {a b c x y z : ZMod q} (h : x * a + y * b + z * c = 1) :
    ∃ s t i : ZMod q, (a + s * b + t * c) * i = 1 := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨s, hs⟩ := exists_sel hq fun p ↦ ¬ ((a : ZMod p) = 0 ∧ (b : ZMod p) ≠ 0)
  obtain ⟨t, ht⟩ := exists_sel hq fun p ↦ ¬ ((a : ZMod p) = 0 ∧ (b : ZMod p) = 0)
  have hu : IsUnit ((a + s * b + t * c : ℤ) : ZMod q) := isUnit_of_primes fun p hp hpq ↦ by
    have := Fact.mk hp
    have h1 := congrArg (ZMod.castHom hpq (ZMod p)) h
    simp only [map_add, map_mul, map_intCast, map_one] at h1
    have hs := hs p hp hpq
    have ht := ht p hp hpq
    push_cast
    by_cases ha : (a : ZMod p) = 0
    · by_cases hb : (b : ZMod p) = 0
      · have ht' : (t : ZMod p) ≠ 0 := fun e ↦ ht.1 e ⟨ha, hb⟩
        have hc : (c : ZMod p) ≠ 0 := fun hc ↦ by simp [ha, hb, hc] at h1
        rw [ha, hb]; simpa using And.intro ht' hc
      · have hs' : (s : ZMod p) ≠ 0 := fun e ↦ hs.1 e ⟨ha, hb⟩
        rw [ha, ht.2 fun e ↦ hb e.2]; simpa using And.intro hs' hb
    · rw [hs.2 fun e ↦ ha e.1, ht.2 fun e ↦ ha e.1]; simpa using ha
  obtain ⟨i, hi⟩ := hu.exists_right_inv
  push_cast at hi
  exact ⟨s, t, i, hi⟩

end

end CubicKernel.Core.BB
