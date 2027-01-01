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

public import OddDegreeKernel.Prelude
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import all TauCeti.Algebra.Group.ForwardDiff
import all TauCeti.Algebra.Group.Subgroup.Map
import all TauCeti.Algebra.GroupAction.AlgHom
import all TauCeti.Algebra.Order.Ring.Units
import all TauCeti.Analysis.AbsoluteValue.Equivalence
import all TauCeti.Analysis.Normed.Ring.Basic
import all TauCeti.Analysis.Normed.Ring.Ultra
import all TauCeti.Analysis.Normed.Ring.WithAbs
import all TauCeti.FieldTheory.Normal.Embeddings
import all TauCeti.GroupTheory.Coset.Basic
import all TauCeti.GroupTheory.GroupAction.Transitive
import all TauCeti.GroupTheory.Index.Basic
import all TauCeti.GroupTheory.QuotientGroup.KerEquiv
import all TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import all TauCeti.NumberTheory.NumberField.SignApproximation
import all TauCeti.NumberTheory.NumberField.TotallyPositive
import all TauCeti.NumberTheory.NumberField.Units.Signature.Basic
import all TauCeti.NumberTheory.NumberField.Units.Signature.Integer
import all TauCeti.NumberTheory.NumberField.Units.Signature.Surjective
import all TauCeti.NumberTheory.Padics.AlgebraicClosure
import all TauCeti.RingTheory.DedekindDomain.PrimesAbove
import all TauCeti.RingTheory.Polynomial.Pochhammer
import all TauCeti.RingTheory.Valuation.AbsoluteValue
import all TauCeti.RingTheory.Valuation.Approximation

/-! # Depth at the places of a number field above a fixed integer `m` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

namespace Inputs.MN

noncomputable section

/-- Finite places of a number field. -/
abbrev Pl (K : Type) [Field K] [NumberField K] : Type := HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K]

/-- The valuation at `v`. -/
abbrev vl (v : Pl K) : Valuation K ℤᵐ⁰ := v.valuation K

/-- `v` lies above a prime dividing `m`. -/
def Abv (m : ℕ) (v : Pl K) : Prop := vl v (m : K) < 1

/-- `x ∈ m^k 𝒪_v` at every place `v` above `m`. -/
def Sm (m k : ℕ) (x : K) : Prop := ∀ v : Pl K, Abv m v → vl v x ≤ vl v (m : K) ^ k

theorem vl_natCast (v : Pl K) (n : ℕ) : vl v (n : K) = v.intValuation (n : 𝓞 K) := by
  rw [← valuation_of_algebraMap (K := K)]; simp

theorem vl_natCast_le (v : Pl K) (n : ℕ) : vl v (n : K) ≤ 1 := by
  rw [vl_natCast]; exact v.intValuation_le_one _

theorem vl_intCast_le (v : Pl K) (n : ℤ) : vl v (n : K) ≤ 1 := by
  have := v.valuation_le_one (K := K) (n : 𝓞 K)
  simpa using this

theorem vl_ofNat_le (v : Pl K) (n : ℕ) [n.AtLeastTwo] : vl v (OfNat.ofNat n : K) ≤ 1 :=
  vl_natCast_le v n

theorem abv_iff {m : ℕ} {v : Pl K} : Abv m v ↔ (m : 𝓞 K) ∈ v.asIdeal := by
  rw [Abv, vl_natCast, intValuation_lt_one_iff_mem]

theorem vl_ne_zero (v : Pl K) {x : K} (hx : x ≠ 0) : vl v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx

theorem vl_natCast_ne_zero (v : Pl K) {n : ℕ} (hn : n ≠ 0) : vl v (n : K) ≠ 0 :=
  vl_ne_zero v (Nat.cast_ne_zero.2 hn)

theorem finite_abv {m : ℕ} (hm : m ≠ 0) : {v : Pl K | Abv m v}.Finite := by
  have h : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by simpa using hm
  refine (Ideal.finite_factors h).subset fun v hv ↦ ?_
  exact Ideal.dvd_span_singleton.2 (abv_iff.1 hv)

/-- The finite set of places above `m`. -/
def abvSet (K : Type) [Field K] [NumberField K] (m : ℕ) : Finset (Pl K) :=
  open Classical in if h : m = 0 then ∅ else (finite_abv (K := K) h).toFinset

theorem mem_abvSet {m : ℕ} (hm : m ≠ 0) {v : Pl K} : v ∈ abvSet K m ↔ Abv m v := by
  simp [abvSet, hm]

theorem finite_not_le_one (x : K) : {v : Pl K | ¬ vl v x ≤ 1}.Finite := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (𝓞 K)) x
  have hb : Ideal.span {(b : 𝓞 K)} ≠ ⊥ := by simpa using nonZeroDivisors.coe_ne_zero b
  refine (Ideal.finite_factors hb).subset fun v hv ↦ ?_
  by_contra h
  apply hv
  have h1 : vl v (algebraMap (𝓞 K) K b) = 1 :=
    (valuation_eq_one_iff_notMem v).2 fun h' ↦ h (Ideal.dvd_span_singleton.2 h')
  have h2 := IsLocalization.mk'_spec K a b
  have h3 := congrArg (vl v) h2
  rw [map_mul, h1, mul_one] at h3
  rw [h3]; exact v.valuation_le_one a

theorem finite_not_unit {x : K} (hx : x ≠ 0) : {v : Pl K | vl v x ≠ 1}.Finite := by
  refine ((finite_not_le_one x).union (finite_not_le_one x⁻¹)).subset fun v hv ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  apply hv
  refine le_antisymm h.1 ?_
  have := h.2
  rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (vl_ne_zero v hx))] at this

/-! ### Arithmetic of `ℤᵐ⁰` -/

theorem le_exp_neg_one {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1) := by
  induction a using WithZero.expRecOn with
  | zero => exact zero_le
  | exp n =>
    rw [← exp_zero, exp_lt_exp] at h
    rw [exp_le_exp]; omega

theorem exists_pow_le {a b : ℤᵐ⁰} (ha : a < 1) (hb : b ≠ 0) : ∃ k : ℕ, a ^ k ≤ b := by
  induction b using WithZero.expRecOn with
  | zero => exact absurd rfl hb
  | exp n =>
    refine ⟨n.natAbs, (pow_le_pow_left' (le_exp_neg_one ha) _).trans ?_⟩
    rw [← exp_nsmul, exp_le_exp]; simp only [nsmul_eq_mul, mul_neg, mul_one]; omega

theorem exists_exp_neg_le {b : ℤᵐ⁰} (hb : b ≠ 0) : ∃ k : ℕ, exp (-(k : ℤ)) ≤ b := by
  obtain ⟨k, hk⟩ := exists_pow_le (a := exp (-1)) (by rw [← exp_zero, exp_lt_exp]; omega) hb
  exact ⟨k, by rwa [← exp_nsmul, show (k • (-1 : ℤ)) = -(k : ℤ) by simp] at hk⟩

theorem exists_bound {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (hmono : ∀ i j k, j ≤ k → P i j → P i k) (h : ∀ i ∈ s, ∃ k, P i k) :
    ∃ k, ∀ i ∈ s, P i k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨k, hk⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    obtain ⟨j, hj⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨max j k, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hmono _ _ _ (le_max_left _ _) hj
    · exact hmono _ _ _ (le_max_right _ _) (hk i hi)

/-- A uniform depth beating prescribed nonzero bounds. -/
theorem exists_depth {m : ℕ} (hm : m ≠ 0) (b : Pl K → ℤᵐ⁰) (hb : ∀ v, Abv m v → b v ≠ 0) :
    ∃ k : ℕ, ∀ v, Abv m v → vl v (m : K) ^ k ≤ b v := by
  obtain ⟨k, hk⟩ := exists_bound (abvSet K m) (fun v k ↦ vl v (m : K) ^ k ≤ b v)
    (fun v j k hjk h ↦ (pow_le_pow_right_of_le_one' (vl_natCast_le v m) hjk).trans h)
    fun v hv ↦ exists_pow_le ((mem_abvSet hm).1 hv) (hb v ((mem_abvSet hm).1 hv))
  exact ⟨k, fun v hv ↦ hk v ((mem_abvSet hm).2 hv)⟩

/-! ### Calculus of `Sm` -/

variable {m k j : ℕ} {x y : K}

theorem pow_vl_le_one (v : Pl K) (m k : ℕ) : vl v (m : K) ^ k ≤ 1 :=
  pow_le_one' (vl_natCast_le v m) _

theorem pow_vl_anti (v : Pl K) (m : ℕ) (h : j ≤ k) : vl v (m : K) ^ k ≤ vl v (m : K) ^ j :=
  pow_le_pow_right_of_le_one' (vl_natCast_le v m) h

theorem sm_zero (m k : ℕ) : Sm m k (0 : K) := fun v _ ↦ by simp

theorem Sm.mono (h : Sm m k x) (hjk : j ≤ k) : Sm m j x :=
  fun v hv ↦ (h v hv).trans (pow_vl_anti v m hjk)

theorem Sm.add (hx : Sm m k x) (hy : Sm m k y) : Sm m k (x + y) :=
  fun v hv ↦ Valuation.map_add_le _ (hx v hv) (hy v hv)

theorem Sm.neg (hx : Sm m k x) : Sm m k (-x) := fun v hv ↦ by rw [Valuation.map_neg]; exact hx v hv

theorem Sm.sub (hx : Sm m k x) (hy : Sm m k y) : Sm m k (x - y) :=
  fun v hv ↦ Valuation.map_sub_le _ (hx v hv) (hy v hv)

theorem Sm.mul (hx : Sm m j x) (hy : Sm m k y) : Sm m (j + k) (x * y) :=
  fun v hv ↦ by rw [map_mul, pow_add]; exact mul_le_mul' (hx v hv) (hy v hv)

theorem Sm.mul_left (hx : Sm m 0 x) (hy : Sm m k y) : Sm m k (x * y) := by
  simpa using hx.mul hy

theorem Sm.mul_right (hx : Sm m k x) (hy : Sm m 0 y) : Sm m k (x * y) := hx.mul hy

theorem sm_of_le_one (h : ∀ v : Pl K, vl v x ≤ 1) : Sm m 0 x := fun v _ ↦ by simpa using h v

theorem sm_one : Sm m 0 (1 : K) := sm_of_le_one fun v ↦ by simp

theorem sm_natCast (n : ℕ) : Sm m 0 (n : K) := sm_of_le_one fun v ↦ vl_natCast_le v n

theorem sm_intCast (n : ℤ) : Sm m 0 (n : K) := sm_of_le_one fun v ↦ vl_intCast_le v n

theorem sm_ofNat (n : ℕ) [n.AtLeastTwo] : Sm m 0 (OfNat.ofNat n : K) := sm_natCast n

theorem sm_int (a : 𝓞 K) : Sm m 0 (a : K) := sm_of_le_one fun v ↦ v.valuation_le_one a

theorem Sm.le_one (h : Sm m k x) {v : Pl K} (hv : Abv m v) : vl v x ≤ 1 :=
  (h v hv).trans (pow_vl_le_one v m k)

theorem Sm.pow (h : Sm m 0 x) (n : ℕ) : Sm m 0 (x ^ n) := fun v hv ↦ by
  rw [map_pow, pow_zero]; exact pow_le_one' (h.le_one hv) _

theorem sm_sum {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Sm m k (f i)) :
    Sm m k (∑ i ∈ s, f i) := fun v hv ↦ Valuation.map_sum_le _ fun i hi ↦ h i hi v hv

theorem sm_pow_self (m k : ℕ) : Sm m k ((m : K) ^ k) := fun v _ ↦ by rw [map_pow]

theorem sm_iff_div (hm : m ≠ 0) : Sm m k x ↔ Sm m 0 (x / (m : K) ^ k) := by
  refine forall₂_congr fun v _ ↦ ?_
  have : (0 : ℤᵐ⁰) < vl v (m : K) ^ k := zero_lt_iff.2 (pow_ne_zero _ (vl_natCast_ne_zero v hm))
  rw [map_div₀, map_pow, pow_zero, div_le_one₀ this]

/-- `x ≡ 1 mod m^k`. -/
def Nr (m k : ℕ) (x : K) : Prop := Sm m k (x - 1)

theorem nr_one : Nr m k (1 : K) := by simpa [Nr] using sm_zero (K := K) m k

theorem Nr.mono (h : Nr m k x) (hjk : j ≤ k) : Nr m j x := Sm.mono h hjk

theorem vl_eq_one_of_lt {v : Pl K} (h : vl v (x - 1) < 1) : vl v x = 1 := by
  have := Valuation.map_one_add_of_lt (vl v) h
  simpa using this

theorem Nr.unit (h : Nr m k x) (hk : k ≠ 0) {v : Pl K} (hv : Abv m v) : vl v x = 1 :=
  vl_eq_one_of_lt ((h v hv).trans_lt (pow_lt_one' hv hk))

theorem Nr.sm (h : Nr m k x) : Sm m 0 x := by
  simpa using (Sm.mono h (Nat.zero_le k)).add sm_one

theorem Nr.mul (hx : Nr m k x) (hy : Nr m k y) : Nr m k (x * y) := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [Nr, this]; exact (Sm.mul_left hx.sm hy).add hx

theorem Nr.pow (hx : Nr m k x) (n : ℕ) : Nr m k (x ^ n) := by
  induction n with
  | zero => simpa using nr_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem Nr.inv (hx : Nr m k x) (hk : k ≠ 0) : Nr m k x⁻¹ := fun v hv ↦ by
  have h1 := hx.unit hk hv
  have h0 : x ≠ 0 := by rintro rfl; simp at h1
  have : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
  rw [this, Valuation.map_neg, map_div₀, h1, div_one]; exact hx v hv

theorem Nr.div (hx : Nr m k x) (hy : Nr m k y) (hk : k ≠ 0) : Nr m k (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul (hy.inv hk)

theorem sm_inv_of_unit (h : ∀ v : Pl K, Abv m v → vl v x = 1) : Sm m 0 x⁻¹ :=
  fun v hv ↦ by rw [map_inv₀, h v hv]; simp

/-! ### Extensions -/

section Ext

variable {L : Type} [Field L] [NumberField L] [Algebra K L]

theorem ram_ne_zero (v : Pl K) (w : Pl L) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) ≠ 0 :=
  (Ideal.ramificationIdx_pos (𝓞 K) w.asIdeal).ne'

theorem vl_algebraMap (v : Pl K) (w : Pl L) [w.asIdeal.LiesOver v.asIdeal] (x : K) :
    vl w (algebraMap K L x) = vl v x ^ w.asIdeal.ramificationIdx (𝓞 K) :=
  (valuation_liesOver L v w x).symm

theorem vl_algebraMap_le_iff (v : Pl K) (w : Pl L) [w.asIdeal.LiesOver v.asIdeal] (x y : K) :
    vl w (algebraMap K L x) ≤ vl w (algebraMap K L y) ↔ vl v x ≤ vl v y := by
  rw [vl_algebraMap v w, vl_algebraMap v w, pow_le_pow_iff_left₀ zero_le zero_le (ram_ne_zero v w)]

theorem abv_under (w : Pl L) : Abv m (w.under (𝓞 K)) ↔ Abv m w := by
  rw [abv_iff, abv_iff, under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem abv_liesOver (v : Pl K) (w : Pl L) [w.asIdeal.LiesOver v.asIdeal] :
    Abv m w ↔ Abv m v := by
  rw [← abv_under (K := K) w, (under_eq_iff_liesOver (v := v)).2 inferInstance]

theorem exists_above (L : Type) [Field L] [NumberField L] [Algebra K L] (v : Pl K) :
    ∃ w : Pl L, w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨w, rfl⟩ := under_surjective (𝓞 K) (𝓞 L) v
  exact ⟨w, inferInstance⟩

theorem sm_algebraMap_iff : Sm m k (algebraMap K L x) ↔ Sm m k x := by
  have key : ∀ (v : Pl K) (w : Pl L) [w.asIdeal.LiesOver v.asIdeal],
      vl w (algebraMap K L x) ≤ vl w (m : L) ^ k ↔ vl v x ≤ vl v (m : K) ^ k := by
    intro v w _
    rw [← map_pow, ← map_pow, ← map_natCast (algebraMap K L), ← map_pow,
      vl_algebraMap_le_iff v w]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨w, _⟩ := exists_above L v
    exact (key v w).1 (h w ((abv_liesOver v w).2 hv))
  · exact (key (w.under (𝓞 K)) w).2 (h _ ((abv_under w).2 hw))

theorem nr_algebraMap_iff : Nr m k (algebraMap K L x) ↔ Nr m k x := by
  rw [Nr, Nr, ← map_one (algebraMap K L), ← map_sub, sm_algebraMap_iff]

end Ext

end

end Inputs.MN
