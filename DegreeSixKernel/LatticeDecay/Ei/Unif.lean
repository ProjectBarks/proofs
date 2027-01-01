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
public import DegreeSixKernel.LatticeDecay.Ei.Plc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Uniformizers at split auxiliary primes. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
open WithZero

variable {Z : Setup} {I : Invol Z} {v : Place}

/-- Every residue modulo a prime of prime norm is an integer. -/
theorem exists_int_sub_mem {K : Type} [Field K] [NumberField K] {w : Pl K}
    (hw : (Ideal.absNorm w.asIdeal).Prime) (x : 𝓞 K) : ∃ t : ℤ, x - t ∈ w.asIdeal := by
  rw [Ideal.absNorm_eq_natCard] at hw
  have : Finite (𝓞 K ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero hw.ne_zero
  have := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ w.asIdeal) hw (by rwa [← Nat.card_eq_fintype_card])
  have : NeZero (Nat.card (𝓞 K ⧸ w.asIdeal)) := ⟨hw.ne_zero⟩
  refine ⟨(e.symm (Ideal.Quotient.mk _ x)).val, ?_⟩
  rw [← Ideal.Quotient.eq, map_intCast, Int.cast_natCast, ← map_natCast e, ZMod.natCast_zmod_val,
    RingEquiv.apply_symm_apply]

/-- Adjusting a square root modulo `p` so that `p` divides `t² - r` exactly once. -/
theorem exists_exact {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {r t : ℤ} (hr : ¬ (p : ℤ) ∣ r)
    (ht : (p : ℤ) ∣ t ^ 2 - r) : ∃ t' : ℤ, (p : ℤ) ∣ t' ^ 2 - r ∧ ¬ (p : ℤ) ^ 2 ∣ t' ^ 2 - r := by
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  by_cases h : (p : ℤ) ^ 2 ∣ t ^ 2 - r
  · refine ⟨t + p, ?_, fun h' ↦ ?_⟩
    · rw [show (t + p) ^ 2 - r = (t ^ 2 - r) + p * (2 * t + p) by ring]
      exact dvd_add ht (dvd_mul_right _ _)
    · have h1 : (p : ℤ) * p ∣ p * (2 * t) := by
        rw [← sq]
        have := dvd_sub (dvd_sub h' h) (dvd_refl ((p : ℤ) ^ 2))
        convert this using 1; ring
      rcases hP.dvd_or_dvd ((mul_dvd_mul_iff_left hP.ne_zero).1 h1) with h2 | h2
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h2))
      · exact hr (by simpa using dvd_sub (dvd_pow h2 two_ne_zero) ht)
  · exact ⟨t, ht, h⟩

theorem split_exp {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = exp (-1)) :
    (a = exp (-1) ∧ b = 1) ∨ (a = 1 ∧ b = exp (-1)) := by
  have ha0 : a ≠ 0 := by rintro rfl; exact exp_ne_zero (h.symm.trans (zero_mul _))
  have hb0 : b ≠ 0 := by rintro rfl; exact exp_ne_zero (h.symm.trans (mul_zero _))
  obtain ⟨a, rfl⟩ : ∃ a', exp a' = a := ⟨_, exp_log ha0⟩
  obtain ⟨b, rfl⟩ : ∃ b', exp b' = b := ⟨_, exp_log hb0⟩
  rw [← exp_add, exp_inj] at h
  rw [← exp_zero, exp_le_exp] at ha hb
  simp only [← exp_zero, exp_inj]
  omega

namespace Cen
variable (E : Cen I)

theorem isIntegral_ω : IsIntegral ℤ E.ω :=
  IsIntegral.of_pow two_pos (by rw [sq, ω_sq]; exact isIntegral_intCast _)

theorem exists_root {w : Pl E.F} (hw : (Ideal.absNorm w.asIdeal).Prime) :
    ∃ t : ℤ, ((und w).prime : ℤ) ∣ t ^ 2 - I.r := by
  let o : 𝓞 E.F := ⟨E.ω, E.isIntegral_ω⟩
  have ho : o * o = (I.r : 𝓞 E.F) := RingOfIntegers.ext (by
    change E.ω * E.ω = ((I.r : 𝓞 E.F) : E.F); rw [ω_sq]; simp)
  obtain ⟨t, ht⟩ := exists_int_sub_mem hw o
  refine ⟨t, (memW' w _).1 ?_⟩
  have := w.asIdeal.neg_mem_iff.2 (w.asIdeal.mul_mem_right (o + t) ht)
  convert this using 1
  push_cast; linear_combination ho

/-- `π` generates one of the two places above `v`. -/
structure Gen (v : Place) (π : E.F) where
  w : Pl E.F
  w' : Pl E.F
  hw : und w = v
  hw' : und w' = v
  c1 : ∀ x, vl w (E.cjF x) = vl w' x
  c2 : ∀ x, vl w' (E.cjF x) = vl w x
  all : ∀ u : Pl E.F, und u = v → u = w ∨ u = w'
  h1 : vl w π = exp (-1)
  h2 : vl w' π = 1

theorem exists_gen {w : Pl E.F} (hw : (Ideal.absNorm w.asIdeal).Prime)
    [Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal] (h7 : 7 < (und w).prime)
    (hr : ¬ ((und w).prime : ℤ) ∣ I.r) :
    ∃ t : ℤ, ((und w).prime : ℤ) ∣ t ^ 2 - I.r ∧ ¬ ((und w).prime : ℤ) ^ 2 ∣ t ^ 2 - I.r ∧
      Nonempty (E.Gen (und w) (t + E.ω)) := by
  obtain ⟨t₀, ht₀⟩ := E.exists_root hw
  obtain ⟨t, ht, ht2⟩ := exists_exact (prime_prime _) (by omega) hr ht₀
  obtain ⟨w', e, c1⟩ := E.exists_cjpl w
  have c2 : ∀ x, vl w' (E.cjF x) = vl w x := fun x ↦ by rw [← c1, cjF_cjF]
  have all : ∀ u : Pl E.F, und u = und w → u = w ∨ u = w' := fun u hu ↦ E.eq_or_eq_cj e c1 hu
  have hprod : vl w (t + E.ω) * vl w (t - E.ω) = exp (-1) := by
    rw [← map_mul, show ((t : E.F) + E.ω) * (t - E.ω) = ((t ^ 2 - I.r : ℤ) : E.F) by
      push_cast; linear_combination -E.ω_sq, vl_exact' ht ht2, vl_prime_unr]
  have hω : vl w E.ω ≤ 1 := w.valuation_le_one (K := E.F) ⟨E.ω, E.isIntegral_ω⟩
  have hcj : E.cjF (t + E.ω) = t - E.ω := by rw [map_add, map_intCast, cjF_ω, sub_eq_add_neg]
  rw [← hcj, c1] at hprod
  have hω' : vl w' E.ω ≤ 1 := w'.valuation_le_one (K := E.F) ⟨E.ω, E.isIntegral_ω⟩
  rcases split_exp (Valuation.map_add_le _ (vl_intCast_le w t) hω)
    (Valuation.map_add_le _ (vl_intCast_le w' t) hω') hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨t, ht, ht2, ⟨⟨w, w', rfl, e, c1, c2, all, h1, h2⟩⟩⟩
  · exact ⟨t, ht, ht2, ⟨⟨w', w, e, rfl, c2, c1, fun u hu ↦ (all u hu).symm, h2, h1⟩⟩⟩

namespace Gen
variable {E} {π : E.F} (g : E.Gen v π)
include g

theorem ne : π ≠ 0 := by rintro rfl; simpa using g.h2

theorem sm : Sm (modV {v}) 0 π := sm_zero_iff.2 fun u hu ↦ by
  rcases g.all u (abv_one'.1 hu) with rfl | rfl
  · rw [g.h1]; exact exp_le_exp.2 (by norm_num : (-1 : ℤ) ≤ 0)
  · exact g.h2.le

theorem loc {c : E.F} (hc : c ≠ 0) : ∃ i j : ℤ, Un1 v (c / (π ^ i * E.cjF π ^ j)) := by
  obtain ⟨i, hi⟩ := exists_zpow_eq g.h1 hc
  obtain ⟨j, hj⟩ := exists_zpow_eq (w := g.w') (π := E.cjF π) (by rw [g.c2, g.h1]) hc
  refine ⟨i, j, E.un1_pair g.all ?_ ?_⟩
  · rw [map_div₀, map_mul, hi, map_zpow₀ (vl g.w) (E.cjF π), g.c1, g.h2, one_zpow, mul_one,
      div_self (vl_ne_zero _ hc)]
  · rw [map_div₀, map_mul, hj, map_zpow₀ (vl g.w') π, g.h2, one_zpow, one_mul,
      div_self (vl_ne_zero _ hc)]

theorem loc' {c : E.F} (hc : c ≠ 0) : ∃ i : ℤ, Un1 v (c / E.cjF c / (π / E.cjF π) ^ i) := by
  obtain ⟨i, j, h⟩ := g.loc hc
  refine ⟨i - j, ?_⟩
  have := h.div (E.un1_cjF h)
  convert this using 1
  have := g.ne
  have := E.cjF_ne g.ne
  have := E.cjF_ne hc
  simp only [map_div₀, map_mul, map_zpow₀, cjF_cjF, zpow_sub₀ (div_ne_zero g.ne (E.cjF_ne g.ne)),
    div_zpow]
  field_simp

end Gen
end Cen

end

end LatticeDecay.Ei
end
