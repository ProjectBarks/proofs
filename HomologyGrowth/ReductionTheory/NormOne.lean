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

@[expose] public section

/-!
# Norm-one `S`-units of infinite order

Let `E` be a number field and `σ` an involutive automorphism of `E`. If some infinite place of
`E`, or some finite place in a `σ`-stable set `T`, is moved by `σ`, then there is a `T`-unit `z`
of infinite order with `z * σ z = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ReductionTheory

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {E : Type*} [Field E] [NumberField E]

/-- An element whose image under a monoid homomorphism is not a root of unity has infinite
order. -/
theorem not_isOfFinOrder_of_map {G H F : Type*} [Monoid G] [Monoid H]
    [FunLike F G H] [MonoidHomClass F G H] (f : F) {x : G}
    (hx : ∀ n : ℕ, 0 < n → f x ^ n ≠ 1) : ¬ IsOfFinOrder x := by
  intro h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact hx n hn (by rw [← map_pow, h1, map_one])

/-- The quotient of an element by its conjugate has norm one. -/
theorem div_conj_mul_conj (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) {x : E} (hx : x ≠ 0) :
    x / σ x * σ (x / σ x) = 1 := by
  have : σ x ≠ 0 := (map_ne_zero σ).2 hx
  rw [map_div₀, hσ]
  field_simp

/-- Ordinary units are `T`-units. -/
theorem unit_valuation_eq_one (u : (𝓞 E)ˣ) (v : HeightOneSpectrum (𝓞 E)) :
    v.valuation E ((u : 𝓞 E) : E) = 1 := by
  have h1 : v.valuation E ((u : 𝓞 E) : E) ≤ 1 := v.valuation_le_one (u : 𝓞 E)
  have h2 : v.valuation E (((u⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) ≤ 1 := v.valuation_le_one _
  have h3 : v.valuation E ((u : 𝓞 E) : E) * v.valuation E (((u⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) = 1 := by
    rw [← map_mul, ← map_mul (algebraMap (𝓞 E) E), Units.mul_inv, map_one, map_one]
  exact le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)

/-- If `σ` moves an infinite place, some ordinary unit of norm one has infinite order. -/
theorem exists_normOne_unit_of_infinitePlace (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (w : InfinitePlace E) (hw : w.comap (σ : E →+* E) ≠ w) :
    ∃ z : E, z * σ z = 1 ∧ (∀ v : HeightOneSpectrum (𝓞 E), v.valuation E z = 1) ∧
      ¬ IsOfFinOrder z := by
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit (K := E) w
  set x : E := ((u : 𝓞 E) : E) with hxdef
  have hx : x ≠ 0 := by simp [hxdef]
  have hσx : σ x ≠ 0 := (map_ne_zero σ).2 hx
  have hlt : w (σ x) < 1 := by
    have := hu _ hw
    have hpos : 0 < w (σ x) := InfinitePlace.pos_iff.2 hσx
    exact (Real.log_neg_iff hpos).1 this
  have hgt : 1 < w x := by
    by_contra hle
    push Not at hle
    have hsum := NumberField.Units.sum_mult_mul_log u
    have hneg : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v x) < 0 := by
      refine Finset.sum_neg' (fun v _ => ?_) ⟨w.comap (σ : E →+* E), Finset.mem_univ _, ?_⟩
      · have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
        by_cases hv : v = w
        · subst hv
          exact mul_nonpos_of_nonneg_of_nonpos hm
            (Real.log_nonpos (apply_nonneg _ _) hle)
        · exact mul_nonpos_of_nonneg_of_nonpos hm (hu v hv).le
      · exact mul_neg_of_pos_of_neg (Nat.cast_pos.2 (InfinitePlace.mult_pos)) (hu _ hw)
    exact hneg.ne hsum
  refine ⟨x / σ x, div_conj_mul_conj σ hσ hx, fun v => ?_, ?_⟩
  · let u' : (𝓞 E)ˣ := Units.map (RingOfIntegers.mapRingEquiv σ : 𝓞 E →* 𝓞 E) u
    have h' : v.valuation E (σ x) = 1 := unit_valuation_eq_one u' v
    rw [map_div₀, unit_valuation_eq_one u v, h', div_one]
  · refine not_isOfFinOrder_of_map w fun n hn => ?_
    rw [map_div₀]
    have hpos : 0 < w (σ x) := InfinitePlace.pos_iff.2 hσx
    exact (one_lt_pow₀ ((one_lt_div hpos).2 (hlt.trans hgt)) hn.ne').ne'

/-- A nonzero algebraic integer lying in exactly one prime. -/
theorem exists_mem_unique_prime (v : HeightOneSpectrum (𝓞 E)) :
    ∃ a : 𝓞 E, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 E), a ∈ w.asIdeal ↔ w = v := by
  have hD : v.asIdeal ∈ (Ideal (𝓞 E))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 v.ne_bot
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1
    (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨v.asIdeal, hD⟩))
  obtain ⟨a, ha⟩ : (v.asIdeal ^ n).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hD n), ← hpow, ← map_pow]; rfl
  refine ⟨a, ?_, fun w => ⟨fun h => ?_, ?_⟩⟩
  · rintro rfl
    exact v.ne_bot (pow_eq_zero_iff hn.ne' |>.1 (by simpa using ha))
  · have hle : v.asIdeal ≤ w.asIdeal :=
      w.isPrime.le_of_pow_le (ha.trans_le ((Ideal.span_singleton_le_iff_mem _).2 h))
    exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle)).symm
  · rintro rfl
    exact Ideal.pow_le_self hn.ne' (ha ▸ Submodule.mem_span_singleton_self a)

theorem valuation_eq_one_of_notMem {v : HeightOneSpectrum (𝓞 E)} {a : 𝓞 E}
    (h : a ∉ v.asIdeal) : v.valuation E (a : E) = 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact h

theorem valuation_lt_one_of_mem {v : HeightOneSpectrum (𝓞 E)} {a : 𝓞 E}
    (h : a ∈ v.asIdeal) : v.valuation E (a : E) < 1 :=
  (v.valuation_lt_one_iff_mem a).2 h

/-- The pullback of a finite place under an automorphism. -/
noncomputable def comapPrime (σ : E ≃+* E) (v : HeightOneSpectrum (𝓞 E)) :
    HeightOneSpectrum (𝓞 E) :=
  ⟨v.asIdeal.comap (RingOfIntegers.mapRingEquiv σ), Ideal.comap_isPrime _ _, by
    intro h
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have : (RingOfIntegers.mapRingEquiv σ).symm a ∈
        v.asIdeal.comap (RingOfIntegers.mapRingEquiv σ) := by
      change RingOfIntegers.mapRingEquiv σ _ ∈ v.asIdeal
      rwa [RingEquiv.apply_symm_apply]
    rw [h, Ideal.mem_bot] at this
    exact ha0 (by simpa using this)⟩

theorem mem_comapPrime (σ : E ≃+* E) (v : HeightOneSpectrum (𝓞 E)) (a : 𝓞 E) :
    a ∈ (comapPrime σ v).asIdeal ↔ RingOfIntegers.mapRingEquiv σ a ∈ v.asIdeal := Iff.rfl

theorem comapPrime_comapPrime (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (v : HeightOneSpectrum (𝓞 E)) : comapPrime σ (comapPrime σ v) = v := by
  ext a
  rw [mem_comapPrime, mem_comapPrime]
  have : RingOfIntegers.mapRingEquiv σ (RingOfIntegers.mapRingEquiv σ a) = a :=
    RingOfIntegers.ext (hσ a)
  rw [this]

/-- If `σ` moves a finite place `v`, some `{v, σ v}`-unit of norm one has infinite order. -/
theorem exists_normOne_sUnit_of_prime (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (v : HeightOneSpectrum (𝓞 E)) (hv : comapPrime σ v ≠ v) :
    ∃ z : E, z * σ z = 1 ∧
      (∀ w : HeightOneSpectrum (𝓞 E), w ≠ v → w ≠ comapPrime σ v → w.valuation E z = 1) ∧
      ¬ IsOfFinOrder z := by
  obtain ⟨a, ha0, ha⟩ := exists_mem_unique_prime v
  have hb : ∀ w : HeightOneSpectrum (𝓞 E),
      RingOfIntegers.mapRingEquiv σ a ∈ w.asIdeal ↔ w = comapPrime σ v := by
    intro w
    rw [← mem_comapPrime, ha]
    exact ⟨fun h => by rw [← h, comapPrime_comapPrime σ hσ],
      fun h => by rw [h, comapPrime_comapPrime σ hσ]⟩
  have hx : (a : E) ≠ 0 := by simpa using ha0
  have hσw : ∀ w, w ≠ comapPrime σ v → w.valuation E (σ a) = 1 := fun w hw =>
    valuation_eq_one_of_notMem (mt (hb w).1 hw)
  refine ⟨(a : E) / σ a, div_conj_mul_conj σ hσ hx, fun w h1 h2 => ?_, ?_⟩
  · rw [map_div₀, valuation_eq_one_of_notMem (mt (ha w).1 h1), hσw w h2, div_one]
  · refine not_isOfFinOrder_of_map (v.valuation E) fun n hn => ?_
    rw [map_div₀, hσw v hv.symm, div_one]
    exact (pow_lt_one₀ zero_le (valuation_lt_one_of_mem ((ha v).2 rfl)) hn.ne').ne

end ReductionTheory
