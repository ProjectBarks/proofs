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

public import FunctionFieldKernel.Defs.Base

/-!
# Additive valuations at finite places of a function field

`ord v x` is the additive valuation of `x : K` at the finite place `v`, with junk value `0`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

set_option autoImplicit false
set_option linter.all false

namespace SquareClasses

open KernelCore

open IsDedekindDomain

/-- Finite places of `K`. -/
abbrev Pl (K : Type) [Field K] [FFld K] := HeightOneSpectrum (OInt K)

variable {K : Type} [Field K] [FFld K] [RatF K] (v : Pl K) {x y : K}

/-- An integer as an element of `K`. -/
abbrev up (a : OInt K) : K := algebraMap (OInt K) K a

/-- The additive valuation. -/
noncomputable def ord (x : K) : ℤ := -WithZero.log (v.valuation K x)

/-- `x` is integral at `v`. -/
def IntAt (x : K) : Prop := v.valuation K x ≤ 1

theorem val_ne_zero (hx : x ≠ 0) : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx

theorem val_eq_exp (hx : x ≠ 0) : v.valuation K x = WithZero.exp (-ord v x) := by
  rw [ord, neg_neg, WithZero.exp_log (val_ne_zero v hx)]

@[simp] theorem ord_zero : ord v (0 : K) = 0 := by simp [ord]
@[simp] theorem ord_one : ord v (1 : K) = 0 := by simp [ord]
@[simp] theorem ord_neg (x : K) : ord v (-x) = ord v x := by simp [ord]
@[simp] theorem ord_inv (x : K) : ord v x⁻¹ = -ord v x := by simp [ord]

theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : ord v (x * y) = ord v x + ord v y := by
  rw [ord, ord, ord, map_mul, WithZero.log_mul (val_ne_zero v hx) (val_ne_zero v hy)]; ring

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) : ord v (x / y) = ord v x - ord v y := by
  rw [div_eq_mul_inv, ord_mul v hx (inv_ne_zero hy), ord_inv]; ring

theorem ord_pow (x : K) (n : ℕ) : ord v (x ^ n) = n * ord v x := by
  simp [ord, WithZero.log_pow]

theorem ord_zpow (x : K) (n : ℤ) : ord v (x ^ n) = n * ord v x := by
  simp [ord, WithZero.log_zpow]

theorem ord_le_ord (hx : x ≠ 0) (hy : y ≠ 0) : ord v x ≤ ord v y ↔ v.valuation K y ≤ v.valuation K x := by
  rw [ord, ord, neg_le_neg_iff, WithZero.log_le_log (val_ne_zero v hy) (val_ne_zero v hx)]

theorem ord_lt_ord (hx : x ≠ 0) (hy : y ≠ 0) : ord v x < ord v y ↔ v.valuation K y < v.valuation K x := by
  rw [ord, ord, neg_lt_neg_iff, WithZero.log_lt_log (val_ne_zero v hy) (val_ne_zero v hx)]

theorem intAt_iff (hx : x ≠ 0) : IntAt v x ↔ 0 ≤ ord v x := by
  rw [IntAt, ← ord_one v, ord_le_ord v one_ne_zero hx, map_one]

theorem intAt_of_nonneg (h : 0 ≤ ord v x) : IntAt v x := by
  by_cases hx : x = 0
  · simp [IntAt, hx]
  · exact (intAt_iff v hx).2 h

theorem ord_nonneg (h : IntAt v x) : 0 ≤ ord v x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (intAt_iff v hx).1 h

theorem ord_eq_zero_iff (hx : x ≠ 0) : ord v x = 0 ↔ v.valuation K x = 1 := by
  rw [val_eq_exp v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

theorem ord_add_ge {n : ℤ} (hx : n ≤ ord v x) (hy : n ≤ ord v y) (h : x + y ≠ 0) :
    n ≤ ord v (x + y) := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  have key : ∀ z : K, z ≠ 0 → (n ≤ ord v z ↔ v.valuation K z ≤ WithZero.exp (-n)) := by
    intro z hz; rw [val_eq_exp v hz, WithZero.exp_le_exp, neg_le_neg_iff]
  rw [key _ h]
  exact Valuation.map_add_le _ ((key _ hx0).1 hx) ((key _ hy0).1 hy)

theorem ord_add_eq_left (hx : x ≠ 0) (h : y = 0 ∨ ord v x < ord v y) : ord v (x + y) = ord v x := by
  rcases h with rfl | h
  · simp
  by_cases hy : y = 0
  · simp [hy]
  rw [ord, ord, Valuation.map_add_eq_of_lt_left _ ((ord_lt_ord v hx hy).1 h)]

theorem ord_sub_ge {n : ℤ} (hx : n ≤ ord v x) (hy : n ≤ ord v y) (h : x - y ≠ 0) :
    n ≤ ord v (x - y) := by
  rw [sub_eq_add_neg] at h ⊢
  exact ord_add_ge v hx (by rwa [ord_neg]) h

/-! ### Integrality -/

theorem IntAt.add (hx : IntAt v x) (hy : IntAt v y) : IntAt v (x + y) := Valuation.map_add_le _ hx hy
theorem IntAt.sub (hx : IntAt v x) (hy : IntAt v y) : IntAt v (x - y) := Valuation.map_sub_le _ hx hy
theorem IntAt.mul (hx : IntAt v x) (hy : IntAt v y) : IntAt v (x * y) := by
  rw [IntAt, map_mul]; exact mul_le_one' hx hy
theorem IntAt.neg (hx : IntAt v x) : IntAt v (-x) := by rwa [IntAt, Valuation.map_neg]
theorem intAt_coe (a : OInt K) : IntAt v (up a) := v.valuation_le_one a
theorem intAt_one : IntAt v (1 : K) := by simp [IntAt]
theorem intAt_zero : IntAt v (0 : K) := by simp [IntAt]
theorem intAt_ofNat (n : ℕ) [n.AtLeastTwo] : IntAt v (OfNat.ofNat n : K) := by
  have := intAt_coe v (n : OInt K)
  rwa [up, map_natCast] at this

theorem four_ne : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero (KernelCore.two_ne_zero' K) (KernelCore.two_ne_zero' K)

theorem two_notMem : (2 : OInt K) ∉ v.asIdeal := by
  intro h
  have h2 : (2 : Fq K) ≠ 0 := Ring.two_ne_zero FFld.odd
  have hu : IsUnit (2 : OInt K) := by
    have := (IsUnit.mk0 _ h2).map ((algebraMap (Polynomial (Fq K)) (OInt K)).comp Polynomial.C)
    rwa [map_ofNat] at this
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

theorem neg_one_sq : IsSquare (-1 : Fq K) := by
  have := Fintype.ofFinite (Fq K)
  rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card, FFld.mod4 (k := K)]; omega

theorem neg_one_sq' : IsSquare (-1 : K) := by
  obtain ⟨i, hi⟩ := neg_one_sq (K := K)
  exact ⟨algebraMap (Fq K) K i, by rw [← map_mul, ← hi, map_neg, map_one]⟩

theorem intAt_of_sq (h : IntAt v (x * x)) : IntAt v x := by
  by_cases hx : x = 0
  · rw [hx]; exact intAt_zero v
  have := ord_nonneg v h
  rw [ord_mul v hx hx] at this
  exact intAt_of_nonneg v (by omega)

/-- A root of `X² - t X + n` with integral coefficients is integral. -/
theorem intAt_of_quad {t n : K} (ht : IntAt v t) (hn : IntAt v n) (h : x * x = t * x - n) :
    IntAt v x := by
  by_contra hx
  have hx0 : x ≠ 0 := fun e => hx (e ▸ intAt_zero v)
  have h1 : ord v x < 0 := by by_contra h'; exact hx (intAt_of_nonneg v (not_lt.1 h'))
  have h2 : ord v (x * x) = ord v x + ord v x := ord_mul v hx0 hx0
  have hne : x * x ≠ 0 := mul_ne_zero hx0 hx0
  have h3 : ord v x ≤ ord v (t * x) := by
    by_cases ht0 : t = 0
    · have : ord v (x * x) = ord v n := by rw [h, ht0]; simp
      have := ord_nonneg v hn; omega
    · rw [ord_mul v ht0 hx0]; have := ord_nonneg v ht; omega
  have := ord_sub_ge v h3 ((ord_nonneg v hn).trans' h1.le) (h ▸ hne)
  rw [← h] at this; omega

/-! ### Integers -/

theorem coe_ne_zero' {a : OInt K} (ha : a ≠ 0) : (up a) ≠ 0 := by simpa using ha

theorem ord_coe_nonneg (a : OInt K) : 0 ≤ ord v (up a) := ord_nonneg v (intAt_coe v a)

theorem ord_coe_eq_zero {a : OInt K} (ha : a ≠ 0) : ord v (up a) = 0 ↔ a ∉ v.asIdeal := by
  rw [ord_eq_zero_iff v (coe_ne_zero' ha)]
  exact HeightOneSpectrum.valuation_eq_one_iff_notMem v

theorem ord_coe_pos {a : OInt K} (ha : a ≠ 0) : 0 < ord v (up a) ↔ a ∈ v.asIdeal := by
  rw [← not_iff_not, not_lt, ← ord_coe_eq_zero v ha]
  exact ⟨fun h => le_antisymm h (ord_coe_nonneg v a), fun h => h.le⟩

theorem le_ord_coe_iff {a : OInt K} (ha : a ≠ 0) (n : ℕ) : (n : ℤ) ≤ ord v (up a) ↔ a ∈ v.asIdeal ^ n := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := K),
    val_eq_exp v (coe_ne_zero' ha), WithZero.exp_le_exp, neg_le_neg_iff]

theorem ord_coe_eq_multiplicity {a : OInt K} (ha : a ≠ 0) :
    ord v (up a) = multiplicity v.asIdeal (Ideal.span {a}) := by
  simp [ord, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v ha]

theorem exists_coe_of_intAt (h : ∀ v : Pl K, IntAt v x) : ∃ a : OInt K, (up a) = x :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one K x h

theorem exists_frac (h : IntAt v x) : ∃ a d : OInt K, d ∉ v.asIdeal ∧ x * up d = up a := by
  obtain ⟨a, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer x h
  exact ⟨a, d, d.2, e⟩

theorem ne_zero_of_notMem {a : OInt K} (h : a ∉ v.asIdeal) : a ≠ 0 := by
  rintro rfl; exact h v.asIdeal.zero_mem

theorem exists_unif : ∃ π : OInt K, π ≠ 0 ∧ ord v (up π) = 1 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer' K
  refine ⟨π, ?_, by simp [ord, hπ]⟩
  rintro rfl; simp at hπ; exact WithZero.exp_ne_zero hπ.symm

theorem finite_mem {a : OInt K} (ha : a ≠ 0) : {v : Pl K | a ∈ v.asIdeal}.Finite := by
  simpa using Ideal.finite_factors (I := Ideal.span {a}) (by simpa using ha)

theorem finite_ord_ne_zero (x : K) : {v : Pl K | ord v x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := OInt K) x
  have hd' : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  refine ((finite_mem ha).union (finite_mem hd')).subset fun v hv => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hn
  apply hv
  change ord v ((up a) / d) = 0
  rw [ord_div v (coe_ne_zero' ha) (coe_ne_zero' hd'), (ord_coe_eq_zero v ha).2 hn.1,
    (ord_coe_eq_zero v hd').2 hn.2, sub_zero]

/-- Every nonzero ideal is principal. -/
theorem exists_pow_principal {I : Ideal (OInt K)} (hI : I ≠ ⊥) :
    ∃ (n : ℕ) (a : OInt K), 0 < n ∧ a ≠ 0 ∧ I ^ n = Ideal.span {a} := by
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  refine ⟨1, a, one_pos, ?_, by rw [pow_one, ha]⟩
  rintro rfl
  exact hI (by simpa using ha)

/-- A nonzero integer supported exactly at `v`. -/
theorem exists_supp : ∃ a : OInt K, a ≠ 0 ∧ a ∈ v.asIdeal ∧ ∀ w : Pl K, a ∈ w.asIdeal → w = v := by
  obtain ⟨n, a, hn, ha, e⟩ := exists_pow_principal v.ne_bot
  refine ⟨a, ha, Ideal.pow_le_self hn.ne' (e ▸ Ideal.mem_span_singleton_self a), fun w hw => ?_⟩
  have : v.asIdeal ^ n ≤ w.asIdeal := e ▸ (Ideal.span_singleton_le_iff_mem _).2 hw
  exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (w.isPrime.le_of_pow_le this))).symm

end SquareClasses
