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

public import SuperApproximation.Escape.Gap

/-!
# A place at which a representation is unbounded

An infinite set of `S`-integers is unbounded in `ℝ` or in some `ℚ_[p]`.
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Esc

open Module Finset Expansion

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- A finite symmetric generating set. -/
structure GenSet {G : Type*} [Group G] (Ω : Finset G) : Prop where
  nonempty : Ω.Nonempty
  symm : ∀ g ∈ Ω, g⁻¹ ∈ Ω
  gen : Subgroup.closure (Ω : Set G) = ⊤

/-- Induction over words in a symmetric generating set. -/
theorem GenSet.induction {G : Type*} [Group G] {Ω : Finset G} (hΩ : GenSet Ω) {P : G → Prop}
    (h1 : P 1) (hmul : ∀ g ∈ Ω, ∀ h, P h → P (g * h)) (g : G) : P g := by
  have : g ∈ Subgroup.closure (Ω : Set G) := hΩ.gen ▸ trivial
  induction this using Subgroup.closure_induction_left with
  | one => exact h1
  | mul_left x hx y _ ih => exact hmul x hx y ih
  | inv_mul_cancel x hx y _ ih => exact hmul _ (hΩ.symm x hx) y ih

/-- A common positive rate for a finite family. -/
theorem exists_common_rate {ι : Type*} (s : Finset ι) {P : ι → ℝ → Prop}
    (hmono : ∀ i c c', c' ≤ c → P i c → P i c') (h : ∀ i ∈ s, ∃ c > 0, P i c) :
    ∃ c > 0, ∀ i ∈ s, P i c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i s hi ih =>
    obtain ⟨c, hc, H⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨c', hc', H'⟩ := h i (mem_insert_self _ _)
    refine ⟨min c c', lt_min hc hc', fun j hj => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact hmono _ _ _ (min_le_right _ _) H'
    · exact hmono _ _ _ (min_le_left _ _) (H j hj)

theorem escapes_false {G : Type*} [Group G] (Ω : Finset G) (c : ℝ) {E : G → Prop}
    (h : ∀ g, ¬ E g) : Escapes Ω c E := fun n _ => by
  rw [pr_eq_zero fun g _ => h g]; exact (Real.exp_pos _).le

/-- A rational number whose `p`-adic norm is at most `1` at every prime dividing its
denominator is an integer. -/
theorem den_eq_one_of_padic {y : ℚ}
    (h : ∀ (p : ℕ) [Fact p.Prime], p ∣ y.den → ‖(y : ℚ_[p])‖ ≤ 1) : y.den = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact p.Prime := ⟨hp⟩
  have h1 := h p hpd
  have h2 : ‖(y.den : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 hpd
  have h3 : ‖(y.num : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
    exact (Nat.Coprime.coprime_dvd_right hpd y.reduced)
  have h4 : (y : ℚ_[p]) * y.den = y.num := by
    have : y * y.den = y.num := Rat.mul_den_eq_num y
    exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) this
  have h5 := congrArg norm h4
  rw [norm_mul, h3] at h5
  have : ‖(y : ℚ_[p])‖ * ‖(y.den : ℚ_[p])‖ ≤ ‖(y.den : ℚ_[p])‖ :=
    mul_le_of_le_one_left (norm_nonneg _) h1
  linarith

/-- An infinite set of `S`-integers is unbounded at some place of `ℚ`. -/
theorem exists_place {D : ℕ} (hD : D ≠ 0) {S : Set ℚ} (hS : ∀ x ∈ S, x ∈ sint D)
    (hinf : S.Infinite) {P : Prop}
    (H : ∀ (K : Type) [NontriviallyNormedField K] [ProperSpace K] [CharZero K],
      (∀ C : ℝ, ∃ x ∈ S, C < ‖(x : K)‖) → P) : P := by
  classical
  by_contra hP
  have hb : ∀ (K : Type) [NontriviallyNormedField K] [ProperSpace K] [CharZero K],
      ∃ C : ℝ, ∀ x ∈ S, ‖(x : K)‖ ≤ C := fun K _ _ _ => by
    by_contra hc; push Not at hc; exact hP (H K hc)
  obtain ⟨C, hC⟩ := hb ℝ
  have hloc : ∀ p ∈ D.primeFactors, ∃ e : ℕ, ∀ x ∈ S, ∀ [Fact p.Prime],
      ‖(((D ^ e : ℕ) * x : ℚ) : ℚ_[p])‖ ≤ 1 := fun p hp => by
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨B, hB⟩ := hb ℚ_[p]
    have hlt : ‖(D : ℚ_[p])‖ < 1 :=
      Padic.norm_natCast_lt_one_iff.2 (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (x := 1 / (|B| + 1)) (by positivity) hlt
    refine ⟨e, fun x hx _ => ?_⟩
    push_cast
    rw [norm_mul, norm_pow]
    calc ‖(D : ℚ_[p])‖ ^ e * ‖(x : ℚ_[p])‖ ≤ 1 / (|B| + 1) * (|B| + 1) :=
          mul_le_mul he.le ((hB x hx).trans (by linarith [le_abs_self B])) (norm_nonneg _)
            (by positivity)
      _ = 1 := by field_simp
  choose! e he using hloc
  set E := D.primeFactors.sup e
  have hE : ((D ^ E : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hD
  have hint : ∀ x ∈ S, ∃ z : ℤ, (z : ℚ) = (D ^ E : ℕ) * x := fun x hx => by
    obtain ⟨k, hk⟩ := hS x hx
    have hden : (((D ^ E : ℕ) : ℚ) * x).den = 1 := den_eq_one_of_padic fun p hp hpd => by
      have hpx : p ∣ x.den := hpd.trans (by
        simpa using Rat.mul_den_dvd ((D ^ E : ℕ) : ℚ) x)
      have hpD : p ∈ D.primeFactors :=
        Nat.mem_primeFactors.2 ⟨hp.out, hp.out.dvd_of_dvd_pow (hpx.trans hk), hD⟩
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show e p ≤ E from le_sup (f := e) hpD)
      have := he p hpD x hx
      rw [hj, pow_add, show (((D ^ e p * D ^ j : ℕ) : ℚ) * x) =
        ((D ^ j : ℕ) : ℚ) * (((D ^ e p : ℕ) : ℚ) * x) by push_cast; ring, Rat.cast_mul,
        norm_mul, Rat.cast_natCast]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans this
    exact ⟨_, (Rat.den_eq_one_iff _).1 hden⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (((D ^ E : ℕ) : ℝ) * C)
  refine hinf (Set.Finite.of_finite_image (f := fun x => ((D ^ E : ℕ) : ℚ) * x)
    (((Set.finite_Icc (-(M : ℤ)) M).image (Int.cast : ℤ → ℚ)).subset ?_)
    fun x _ y _ h => mul_left_cancel₀ hE h)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz⟩ := hint x hx
  refine ⟨z, ?_, hz⟩
  have h1 : |(z : ℝ)| ≤ M := by
    have : (z : ℝ) = ((D ^ E : ℕ) : ℝ) * x := by exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) hz
    rw [this, abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (hC x hx) (Nat.cast_nonneg _)).trans hM
  exact abs_le.1 (by exact_mod_cast h1)

end
end Calculus.Esc
