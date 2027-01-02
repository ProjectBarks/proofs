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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

import all Mathlib.Analysis.InnerProductSpace.Reproducing
import all Mathlib.Analysis.Normed.Field.WithAbs
public import ThinPart.Quaternion.Algebra.Split
public import ThinPart.Quaternion.Algebra.Sqrt

@[expose] public section

set_option linter.all false

/-!
# Places of a number field and ramification of a quaternion algebra
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Algebra

open IsDedekindDomain HeightOneSpectrum NumberField
open scoped WithZero

/-- Finite places of `K`. -/
abbrev FP (K : Type) [Field K] [NumberField K] := Place K

variable {K : Type} [Field K] [NumberField K]


/-- The embedding `k → k_v`. -/
abbrev emb (v : FP K) : K →+* Kv v := algebraMap K (Kv v)

instance charZeroKv (v : FP K) : CharZero (Kv v) := charZero_of_injective_ringHom (emb v).injective

/-- The local algebra `D_v`. -/
abbrev Dv (a b : K) (v : FP K) := Q (Kv v) (emb v a) (emb v b)

/-- The embedding `D → D_v`. -/
abbrev qemb {a b : K} (v : FP K) : Q K a b →+* Dv a b v := qmap (emb v)

theorem val_emb (v : FP K) (x : K) : Valued.v (emb v x) = v.valuation K x :=
  valuedAdicCompletion_eq_valuation' v x

theorem val_emb_int (v : FP K) (x : 𝓞 K) : Valued.v (emb v (x : K)) = v.intValuation x := by
  rw [val_emb]; exact v.valuation_of_algebraMap x

theorem mem_Ov {v : FP K} {x : Kv v} : x ∈ v.adicCompletionIntegers K ↔ ‖x‖ ≤ 1 :=
  (Valued.toNormedField.norm_le_one_iff (x := x)).symm

theorem nle_one_iff {v : FP K} {x : Kv v} : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff
theorem nlt_one_iff {v : FP K} {x : Kv v} : ‖x‖ < 1 ↔ Valued.v x < 1 :=
  Valued.toNormedField.norm_lt_one_iff
theorem nle_iff {v : FP K} {x y : Kv v} : ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y :=
  Valued.toNormedField.norm_le_iff
theorem nlt_iff {v : FP K} {x y : Kv v} : ‖x‖ < ‖y‖ ↔ Valued.v x < Valued.v y :=
  Valued.toNormedField.norm_lt_iff

theorem norm_int_le (v : FP K) (x : 𝓞 K) : ‖emb v (x : K)‖ ≤ 1 := by
  rw [nle_one_iff, val_emb_int]; exact v.intValuation_le_one x

theorem norm_int_lt_iff (v : FP K) (x : 𝓞 K) : ‖emb v (x : K)‖ < 1 ↔ x ∈ v.asIdeal := by
  rw [nlt_one_iff, val_emb_int, intValuation_lt_one_iff_mem]

theorem norm_int_eq_one {v : FP K} {x : 𝓞 K} (h : x ∉ v.asIdeal) : ‖emb v (x : K)‖ = 1 :=
  le_antisymm (norm_int_le v x) (not_lt.1 fun h' => h ((norm_int_lt_iff v x).1 h'))

theorem norm_emb_le_iff (v : FP K) (x : K) : ‖emb v x‖ ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [nle_one_iff, val_emb]

theorem norm_emb_eq_one_iff (v : FP K) (x : K) : ‖emb v x‖ = 1 ↔ v.valuation K x = 1 := by
  rw [← val_emb]; exact Valued.toNormedField.norm_eq_one_iff

theorem emb_ne_zero (v : FP K) {x : K} (h : x ≠ 0) : emb v x ≠ 0 := (map_ne_zero _).2 h

theorem int_ne_zero {x : 𝓞 K} (h : x ≠ 0) : (x : K) ≠ 0 := by exact_mod_cast h

/-- A global uniformizer at `v`. -/
def unif (v : FP K) : 𝓞 K := v.intValuation_exists_uniformizer.choose

theorem intVal_unif (v : FP K) : v.intValuation (unif v) = WithZero.exp (-1 : ℤ) :=
  v.intValuation_exists_uniformizer.choose_spec

/-- The uniformizer in `k_v`. -/
abbrev pi (v : FP K) : Kv v := emb v (unif v : K)

theorem val_pi (v : FP K) : Valued.v (pi v) = WithZero.exp (-1 : ℤ) := by
  rw [val_emb_int, intVal_unif]

theorem pi_ne_zero (v : FP K) : pi v ≠ 0 := fun h => by
  have := val_pi v; rw [h, map_zero] at this; exact WithZero.exp_ne_zero this.symm

theorem norm_pi_lt (v : FP K) : ‖pi v‖ < 1 := by
  rw [nlt_one_iff, val_pi, WithZero.exp_lt_one_iff]; omega

theorem norm_pi_pos (v : FP K) : 0 < ‖pi v‖ := norm_pos_iff.2 (pi_ne_zero v)

/-- `‖x‖ ≤ ‖π‖ ^ n` is membership in `v ^ n`. -/
theorem norm_le_pi_pow_iff {v : FP K} {x : Kv v} {n : ℕ} :
    ‖x‖ ≤ ‖pi v‖ ^ n ↔ Valued.v x ≤ WithZero.exp (-(n : ℤ)) := by
  rw [← norm_pow, nle_iff, map_pow, val_pi, ← WithZero.exp_nsmul]; simp

theorem norm_le_pi_of_lt_one {v : FP K} {x : Kv v} (h : ‖x‖ < 1) : ‖x‖ ≤ ‖pi v‖ := by
  have := (norm_le_pi_pow_iff (v := v) (x := x) (n := 1)).2 ?_
  · simpa using this
  rw [nlt_one_iff] at h
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]; simpa using h

theorem norm_int_le_pi_pow_iff {v : FP K} {x : 𝓞 K} {n : ℕ} :
    ‖emb v (x : K)‖ ≤ ‖pi v‖ ^ n ↔ x ∈ v.asIdeal ^ n := by
  rw [norm_le_pi_pow_iff, val_emb_int, intValuation_le_pow_iff_mem]

/-- Every nonzero element of `k_v` has the norm of a power of `π`. -/
theorem exists_norm_eq_zpow {v : FP K} {x : Kv v} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖pi v ^ n‖ := by
  have h0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-WithZero.log (Valued.v x), le_antisymm ?_ ?_⟩ <;>
    rw [nle_iff, map_zpow₀, val_pi, ← WithZero.exp_zsmul] <;> simp [WithZero.exp_log h0]

theorem exists_near (v : FP K) (x : Kv v) {ε : ℝ} (hε : 0 < ε) : ∃ y : K, ‖emb v y - x‖ < ε := by
  obtain ⟨y, hy⟩ := (denseRange_algebraMap (K := K) v).exists_dist_lt x hε
  exact ⟨y, by rwa [← dist_eq_norm, dist_comm]⟩

/-- Global integers approximate local integers. -/
theorem exists_int_near {v : FP K} {x : Kv v} (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : 𝓞 K, ‖emb v (y : K) - x‖ ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hε one_pos) (norm_pi_lt v)
  have hp : 0 < ‖pi v‖ ^ n := pow_pos (norm_pi_pos v) n
  obtain ⟨y, hy⟩ := exists_near v x hp
  have hy1 : v.valuation K y ≤ 1 := by
    rw [← norm_emb_le_iff, ← sub_add_cancel (emb v y) x]
    exact nadd_le_of (hy.le.trans (hn.le.trans (min_le_right _ _))) hx
  obtain ⟨c, hc⟩ := v.exists_valuation_sub_lt_of_integer hy1
    (Units.mk0 (WithZero.exp (-(n : ℤ))) WithZero.exp_ne_zero)
  refine ⟨c, le_trans ?_ (hn.le.trans (min_le_left _ _))⟩
  rw [← sub_add_sub_cancel _ (emb v y)]
  refine nadd_le_of ?_ hy.le
  rw [← map_sub, norm_le_pi_pow_iff, val_emb]; exact hc.le

/-- Almost all places give valuation one to a nonzero element. -/
theorem finite_norm_ne_one {x : K} (hx : x ≠ 0) : {v : FP K | ‖emb v x‖ ≠ 1}.Finite := by
  refine ((Support.finite (𝓞 K) x).union (Support.finite (𝓞 K) x⁻¹)).subset fun v hv => ?_
  have hv : v.valuation K x ≠ 1 := fun h => hv ((norm_emb_eq_one_iff v x).2 h)
  rcases lt_or_gt_of_ne hv with h | h
  · right
    change 1 < v.valuation K x⁻¹
    rw [map_inv₀]; exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx))).2 h
  · exact Or.inl h

theorem finite_norm_gt_one (x : K) : {v : FP K | 1 < ‖emb v x‖}.Finite :=
  (Support.finite (𝓞 K) x).subset fun v hv => not_le.1 fun h => (not_le.2 hv) ((norm_emb_le_iff v x).2 h)

theorem finite_mem {x : 𝓞 K} (hx : x ≠ 0) : {v : FP K | x ∈ v.asIdeal}.Finite :=
  (finite_norm_ne_one (int_ne_zero hx)).subset fun v hv => ((norm_int_lt_iff v x).2 hv).ne

theorem exists_int_of_norm_le {x : K} (h : ∀ v : FP K, ‖emb v x‖ ≤ 1) : ∃ y : 𝓞 K, (y : K) = x :=
  mem_integers_of_valuation_le_one K x fun v => (norm_emb_le_iff v x).1 (h v)

/-! ### Ramification at finite places -/

/-- Every quaternion algebra over a finite field of odd characteristic splits. -/
theorem splits_finite {F : Type} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0)
    (b : F) : Splits a b := by
  have := Fintype.ofFinite F
  open Polynomial in
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic (R := F)
    (f := C 1 * X ^ 2 + C 0 * X + C 0) (g := C (-a) * X ^ 2 + C 0 * X + C (-b))
    (degree_quadratic one_ne_zero) (degree_quadratic (neg_ne_zero.2 ha))
    (FiniteField.odd_card_of_char_ne_two fun e => h2 (by
      have := ringChar.Nat.cast_ringChar (R := F); rw [e] at this; exact_mod_cast this))
  refine ⟨x, y, ?_⟩
  simp at h
  linear_combination h

theorem norm_eq_of_sub_lt {F : Type} [NormedField F] [IsUltrametricDist F] {x y : F}
    (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← add_sub_cancel y x, nadd_eq_left h]

theorem emb_two (v : FP K) : emb v ((2 : 𝓞 K) : K) = 2 := by
  rw [show ((2 : 𝓞 K) : K) = 2 from map_ofNat (algebraMap (𝓞 K) K) 2, map_ofNat]

/-- A unit at an odd place is a square in `k_v` iff it is a square modulo `v`. -/
theorem isSquare_emb_iff {v : FP K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal) {c : 𝓞 K} (hc : c ∉ v.asIdeal) :
    (∃ z : Kv v, z ^ 2 = emb v c) ↔ ∃ y : 𝓞 K, y ^ 2 - c ∈ v.asIdeal := by
  have hc1 := norm_int_eq_one hc
  have h21 : ‖(2 : Kv v)‖ = 1 := by rw [← emb_two v]; exact norm_int_eq_one h2
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := exists_int_near (norm_eq_one_of_sq (hz ▸ hc1)).le (half_pos one_pos)
    refine ⟨y, (norm_int_lt_iff v _).1 ?_⟩
    have : emb v ((y ^ 2 - c : 𝓞 K) : K) = (emb v y - z) * (emb v y + z) := by
      simp only [map_sub, map_pow]; rw [← hz]; ring
    rw [this, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (nadd_le_of (norm_int_le v y) (norm_eq_one_of_sq (hz ▸ hc1)).le)).trans_lt (by linarith)
  · rintro ⟨y, hy⟩
    have hy' := (norm_int_lt_iff v _).2 hy
    simp only [map_sub, map_pow] at hy'
    have hy1 : ‖emb v (y : K)‖ = 1 := norm_eq_one_of_sq ((norm_eq_of_sub_lt (hc1 ▸ hy')).trans hc1)
    exact exists_sqrt (x₀ := emb v y) (by rwa [norm_mul, h21, hy1, one_mul, one_pow])

/-- If `a`, `b` are units at an odd place `v`, then `(a, b)` splits at `v`. -/
theorem splits_of_units {v : FP K} (h2 : ‖(2 : Kv v)‖ = 1) {a b : Kv v} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) : Splits a b := by
  obtain ⟨A, hA⟩ := exists_int_near ha.le (half_pos one_pos)
  obtain ⟨B, hB⟩ := exists_int_near hb.le (half_pos one_pos)
  have hA' : ‖emb v (A : K) - a‖ < 1 := hA.trans_lt (by norm_num)
  have hB' : ‖emb v (B : K) - b‖ < 1 := hB.trans_lt (by norm_num)
  have hA1 : ‖emb v (A : K)‖ = 1 := (norm_eq_of_sub_lt (ha ▸ hA')).trans ha
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hne : ∀ c : 𝓞 K, ‖emb v (c : K)‖ = 1 → Ideal.Quotient.mk v.asIdeal c ≠ 0 := fun c hc h => by
    have := (norm_int_lt_iff v c).2 (Ideal.Quotient.eq_zero_iff_mem.1 h); linarith
  obtain ⟨X, Y, hXY⟩ := splits_finite (F := 𝓞 K ⧸ v.asIdeal)
    (by rw [← map_ofNat (Ideal.Quotient.mk v.asIdeal) 2]; exact hne 2 (by rwa [emb_two])) (hne A hA1) (Ideal.Quotient.mk v.asIdeal B)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective X
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective Y
  have hmem : x ^ 2 - A * y ^ 2 - B ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq]; simpa using hXY
  have hres := (norm_int_lt_iff v _).2 hmem
  simp only [map_sub, map_pow, map_mul] at hres
  set X' := emb v (x : K)
  set Y' := emb v (y : K)
  have hx1 : ‖X'‖ ≤ 1 := norm_int_le v x
  have hy1 : ‖Y'‖ ≤ 1 := norm_int_le v y
  have hY2 : ‖Y' ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy1
  -- `‖X'² - a Y'² - b‖ < 1`
  have hclose : ‖X' ^ 2 - a * Y' ^ 2 - b‖ < 1 := by
    rw [show X' ^ 2 - a * Y' ^ 2 - b = (X' ^ 2 - emb v A * Y' ^ 2 - emb v B) +
      ((emb v A - a) * Y' ^ 2 + (emb v B - b)) by ring]
    refine (nadd_le _ _).trans_lt (max_lt hres ((nadd_le _ _).trans_lt (max_lt ?_ hB')))
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hY2).trans_lt hA'
  by_cases hx : ‖X'‖ = 1
  · obtain ⟨z, hz⟩ := exists_sqrt (c := b + a * Y' ^ 2) (x₀ := X') (by
      rw [norm_mul, h2, hx, one_mul, one_pow, show X' ^ 2 - (b + a * Y' ^ 2) = X' ^ 2 - a * Y' ^ 2 - b by ring]
      exact hclose)
    exact ⟨z, Y', by rw [hz]; ring⟩
  · have hx' : ‖X' ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_ne hx1 hx) two_ne_zero
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha
    have hc : ‖a * Y' ^ 2 - -b‖ < 1 := by
      rw [show a * Y' ^ 2 - -b = X' ^ 2 - (X' ^ 2 - a * Y' ^ 2 - b) by ring]
      exact (nsub_le _ _).trans_lt (max_lt hx' hclose)
    have hy : ‖Y'‖ = 1 := norm_eq_one_of_sq (by
      have : ‖a * Y' ^ 2‖ = 1 := by
        rw [norm_eq_of_sub_lt (y := -b) (by rwa [norm_neg, hb]), norm_neg, hb]
      rwa [norm_mul, ha, one_mul] at this)
    obtain ⟨z, hz⟩ := exists_sqrt (c := -b / a) (x₀ := Y') (by
      rw [norm_mul, h2, hy, one_mul, one_pow,
        show Y' ^ 2 - -b / a = (a * Y' ^ 2 - -b) / a by field_simp, norm_div, ha, div_one]
      exact hc)
    exact ⟨0, z, by rw [hz]; field_simp; ring⟩

/-- `D` ramifies at the finite place `v`. -/
def Ram (a b : K) (v : FP K) : Prop := ¬ Splits (emb v a) (emb v b)

theorem finite_ram {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : {v : FP K | Ram a b v}.Finite := by
  refine (((finite_norm_ne_one ha).union (finite_norm_ne_one hb)).union
    (finite_norm_ne_one (two_ne_zero (α := K)))).subset fun v hv => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, map_ofNat] at hc
  exact hv (splits_of_units hc.2 hc.1.1 hc.1.2)

/-- The finite set `Ram`. -/
def ramSet {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : Finset (FP K) := (finite_ram ha hb).toFinset

@[simp] theorem mem_ramSet {a b : K} {ha : a ≠ 0} {hb : b ≠ 0} {v : FP K} :
    v ∈ ramSet ha hb ↔ Ram a b v := Set.Finite.mem_toFinset _

/-! ### Ramification at archimedean places -/

/-- `D` ramifies at the archimedean place `w`. -/
def Om (a b : K) (w : InfinitePlace K) : Prop :=
  ∃ hw : w.IsReal, InfinitePlace.embedding_of_isReal hw a < 0 ∧
    InfinitePlace.embedding_of_isReal hw b < 0

theorem splits_equiv_iff {F E : Type} [Field F] [Field E] (e : F ≃+* E) {a b : F} :
    Splits (e a) (e b) ↔ Splits a b :=
  ⟨fun ⟨x, y, h⟩ => ⟨e.symm x, e.symm y, e.injective (by simpa using h)⟩,
    fun ⟨x, y, h⟩ => ⟨e x, e y, by rw [← h]; simp⟩⟩

theorem om_iff_real {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {w : InfinitePlace K} (hw : w.IsReal) :
    Om a b w ↔ ¬ Splits (InfinitePlace.embedding_of_isReal hw a)
      (InfinitePlace.embedding_of_isReal hw b) := by
  set f := InfinitePlace.embedding_of_isReal hw
  have ha' : f a ≠ 0 := (map_ne_zero f).2 ha
  have hb' : f b ≠ 0 := (map_ne_zero f).2 hb
  rw [splits_real_iff ha' hb', not_or, not_lt, not_lt]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1.le, h2.le⟩,
    fun ⟨h1, h2⟩ => ⟨hw, lt_of_le_of_ne h1 ha', lt_of_le_of_ne h2 hb'⟩⟩

/-- `Om` is ramification in the completion at `w`. -/
theorem om_iff_completion {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (w : InfinitePlace K) :
    Om a b w ↔ ¬ Splits (algebraMap K w.Completion a) (algebraMap K w.Completion b) := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [om_iff_real ha hb hw, ← splits_equiv_iff
      (InfinitePlace.Completion.ringEquivRealOfIsReal hw)]
    have key : ∀ x : K, InfinitePlace.Completion.ringEquivRealOfIsReal hw
        (algebraMap K w.Completion x) = InfinitePlace.embedding_of_isReal hw x := fun x =>
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hw (WithAbs.toAbs w.1 x)
    rw [key, key]
  · rw [← splits_equiv_iff (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)]
    exact iff_of_false (fun ⟨h, _⟩ => InfinitePlace.not_isReal_iff_isComplex.2 hw h)
      (not_not.2 (splits_complex _ _))

end GapTheory.QF.Algebra

end
