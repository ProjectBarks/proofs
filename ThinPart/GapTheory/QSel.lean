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
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Card
public import TauCeti.RingTheory.DedekindDomain.SInteger.Rank
public import TauCeti.RingTheory.DedekindDomain.SInteger.Power
public import ThinPart.LieArith.Kummer
public import ThinPart.LieArith.ClassNumber

@[expose] public section

set_option linter.all false

/-!
# The number of square classes with even valuations outside a fixed integer
-/

set_option linter.all false

namespace GapTheory

open NumberField IsDedekindDomain Finset Module

noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- `D w_i² / n` is integral for all `i` and `∑ c_i w_i² = D n` with integral `c_i`. -/
def SqCl (D n : K) : Prop :=
  n ≠ 0 ∧ ∃ (w c : Fin 4 → K), ∑ i, c i * w i ^ 2 = D * n ∧
    ∀ i, IsIntegral ℤ (c i) ∧ IsIntegral ℤ (D * w i ^ 2 / n)

theorem val_le_one_of_int {x : K} (hx : IsIntegral ℤ x) (v : HeightOneSpectrum (𝓞 K)) :
    v.valuation K x ≤ 1 := v.valuation_le_one (K := K) (⟨_, hx⟩ : 𝓞 K)

theorem SqCl.mem_selmer {D : 𝓞 K} {a : Kˣ} (ha : SqCl (D : K) (a : K)) :
    (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) ∈
      selmerGroup (R := 𝓞 K) (K := K) (S := {v | D ∈ v.asIdeal}) (n := 2) := by
  intro v hv
  obtain ⟨ha0, w, c, hs, h⟩ := ha
  have hD : v.valuation K (D : K) = 1 := (v.valuation_eq_one_iff_notMem (K := K)).2 hv
  obtain ⟨j, hj⟩ : ∃ j, v.valuation K a ≤ v.valuation K (c j * w j ^ 2) := by
    by_contra! H
    have : v.valuation K (∑ j, c j * w j ^ 2) < v.valuation K a :=
      Valuation.map_sum_lt _ (by simpa using ha0) fun j _ => H j
    rw [hs, map_mul, hD, one_mul] at this
    exact lt_irrefl _ this
  have h1 := val_le_one_of_int (h j).2 v
  rw [map_div₀, map_mul, hD, one_mul] at h1
  have hpos : 0 < v.valuation K a := zero_lt_iff.2 (by simpa using ha0)
  have h2 : v.valuation K a ≤ v.valuation K (w j ^ 2) := by
    rw [map_mul] at hj
    exact hj.trans (mul_le_of_le_one_left' (val_le_one_of_int (h j).1 v))
  have h3 : v.valuation K (w j ^ 2) = v.valuation K a :=
    le_antisymm ((div_le_one₀ hpos).1 h1) h2
  have hw0 : w j ≠ 0 := fun e => by
    rw [e] at h3; simp at h3; exact hpos.ne h3
  let b : Kˣ := Units.mk0 _ hw0
  have : (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) =
      QuotientGroup.mk (a * b⁻¹ ^ 2) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (N := (powMonoidHom 2 : Kˣ →* Kˣ).range)
      (b⁻¹ ^ 2)).2 ⟨b⁻¹, rfl⟩]
    exact (mul_one (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)).symm
  rw [this]
  refine LieArith.valMod_eq_one v _ ?_
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, b,
    Units.val_mk0]
  rw [inv_pow, map_mul, map_inv₀, h3]
  exact mul_inv_cancel₀ hpos.ne'

theorem two_pow_card_le {D : 𝓞 K} (hD : D ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∈ S, D ∈ v.asIdeal) : 2 ^ S.card ≤ Ideal.absNorm (Ideal.span {D}) := by
  classical
  have hI : Ideal.span {D} ≠ ⊥ := by simpa using hD
  have hp : ∀ q ∈ S.image HeightOneSpectrum.asIdeal, Prime q ∧ q ∣ Ideal.span {D} := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hq
    exact ⟨v.prime, Ideal.dvd_span_singleton.2 (hS v hv)⟩
  have hd := map_dvd Ideal.absNorm (prod_primes_dvd _ (fun q hq => (hp q hq).1)
    fun q hq => (hp q hq).2)
  rw [map_prod] at hd
  refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI)) hd)
  rw [← card_image_of_injective S (f := HeightOneSpectrum.asIdeal)
    fun _ _ => HeightOneSpectrum.ext]
  exact pow_card_le_prod _ _ _ fun q hq => LieArith.two_le_absNorm (hp q hq).1

/-- The order of the `2`-Selmer group. -/
theorem card_selmer_le (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set _)) (n := 2)) ≤
      2 ^ (finrank ℚ K + S.card) * 2 * classNumber K := by
  rw [selmerGroup.card_eq K]
  refine Nat.mul_le_mul ?_ ?_
  · rw [← Set.range_powMonoidHom_subgroupOf_unit]
    change (powMonoidHom 2 : Kˣ →* Kˣ).range.relIndex _ ≤ _
    rw [TauCeti.relIndex_range_powMonoidHom_sUnits, NumberField.Units.finrank_eq,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right ?_ _))
      (card_rootsOfUnity K 2)
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    unfold NumberField.Units.rank; omega
  · refine (Subgroup.card_le_card_group _).trans ?_
    rw [classNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ (integer_extendedHom_surjective K _)

/-- Representatives of the square classes of the elements satisfying `SqCl D`. -/
theorem exists_sqCl_reps {D : K} (hDi : IsIntegral ℤ D) (hD : D ≠ 0) :
    ∃ C : Finset K, (C.card : ℝ) ≤
        2 ^ (finrank ℚ K + 1) * |(Algebra.norm ℚ D : ℝ)| * classNumber K ∧
      ∀ n, SqCl D n → ∃ c ∈ C, ∃ t : K, t ≠ 0 ∧ n = c * t ^ 2 := by
  classical
  let D' : 𝓞 K := ⟨D, hDi⟩
  have hD' : D' ≠ 0 := fun e => hD (congrArg Subtype.val e)
  have hS : {v : HeightOneSpectrum (𝓞 K) | D' ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {D'}) (by simpa using hD')).subset
      fun v hv => Ideal.dvd_span_singleton.2 hv
  have := finite_selmerGroup_of_numberField K _ 2 hS
  let G := selmerGroup (R := 𝓞 K) (K := K) (S := {v | D' ∈ v.asIdeal}) (n := 2)
  have := Fintype.ofFinite G
  refine ⟨univ.image fun g : G => ((g.1.out : Kˣ) : K), ?_, fun n hn => ?_⟩
  · have h1 := card_selmer_le hS.toFinset
    rw [hS.coe_toFinset] at h1
    have h2 := two_pow_card_le hD' hS.toFinset fun v hv => hS.mem_toFinset.1 hv
    have h3 : ((Ideal.absNorm (Ideal.span {D'}) : ℕ) : ℝ) = |(Algebra.norm ℚ D : ℝ)| := by
      rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
      have := Algebra.coe_norm_int D'
      change _ = |((Algebra.norm ℚ (algebraMap (𝓞 K) K D') : ℚ) : ℝ)|
      rw [← this]; simp
    rw [← h3]
    have h4 : Nat.card G ≤ 2 ^ (finrank ℚ K + 1) * Ideal.absNorm (Ideal.span {D'}) *
        classNumber K := by
      refine h1.trans (Nat.mul_le_mul_right _ ?_)
      rw [pow_add, pow_succ, mul_right_comm]
      exact Nat.mul_le_mul_left _ h2
    refine le_trans (Nat.cast_le.2 card_image_le) ?_
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast h4
  · let a : Kˣ := Units.mk0 n hn.1
    let g : G := ⟨_, SqCl.mem_selmer (D := D') (a := a) hn⟩
    refine ⟨_, mem_image_of_mem _ (mem_univ g), ?_⟩
    obtain ⟨b, hb⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' g.1)
    refine ⟨b, b.ne_zero, ?_⟩
    rw [powMonoidHom_apply] at hb
    have : a = g.1.out * b ^ 2 := by rw [hb, mul_inv_cancel_left]
    exact congrArg (fun u : Kˣ => (u : K)) this

end

end GapTheory
