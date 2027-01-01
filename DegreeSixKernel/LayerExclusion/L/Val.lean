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
public import DegreeSixKernel.KernelCore.Defs
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Depth and reduction modulo `p^n` in `ℚ_v` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

open KernelCore DegreeSixKernel NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Filter Topology Metric

noncomputable section
section

variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))

/-- The completion `k_v`. -/
abbrev Kvv : Type := v.adicCompletion k

theorem norm_le_one_iff_mem (x : Kvv v) :
    ‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers k := Valued.toNormedField.norm_le_one_iff

theorem norm_algebraMap_le_one (r : 𝓞 k) : ‖algebraMap (𝓞 k) (Kvv v) r‖ ≤ 1 :=
  FinitePlace.norm_le_one k v r

theorem norm_algebraMap_lt_one (r : 𝓞 k) :
    ‖algebraMap (𝓞 k) (Kvv v) r‖ < 1 ↔ r ∈ v.asIdeal :=
  FinitePlace.norm_lt_one_iff_mem k v r

theorem norm_algebraMap_eq_one (r : 𝓞 k) :
    ‖algebraMap (𝓞 k) (Kvv v) r‖ = 1 ↔ r ∉ v.asIdeal :=
  FinitePlace.norm_eq_one_iff_notMem k v r

theorem valued_algebraMap (r : 𝓞 k) :
    Valued.v (algebraMap (𝓞 k) (Kvv v) r) = v.intValuation r := by
  rw [IsScalarTower.algebraMap_apply (𝓞 k) k (Kvv v)]
  exact (valuedAdicCompletion_eq_valuation' v _).trans (v.valuation_of_algebraMap (K := k) r)

/-- A uniformizer chosen in `𝓞 k`. -/
noncomputable def unif : 𝓞 k := v.intValuation_exists_uniformizer.choose

theorem intValuation_unif : v.intValuation (unif v) = WithZero.exp (-1 : ℤ) :=
  v.intValuation_exists_uniformizer.choose_spec

theorem valued_unif_pow (n : ℕ) :
    Valued.v (algebraMap (𝓞 k) (Kvv v) (unif v) ^ n) = WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, valued_algebraMap, intValuation_unif, ← WithZero.exp_nsmul]
  simp

theorem norm_unif_lt_one : ‖algebraMap (𝓞 k) (Kvv v) (unif v)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff, valued_algebraMap, intValuation_unif]
  exact WithZero.exp_lt_one_iff.2 (by norm_num)

theorem unif_ne_zero : algebraMap (𝓞 k) (Kvv v) (unif v) ≠ 0 := by
  rw [← (Valued.v : Valuation (Kvv v) _).ne_zero_iff, valued_algebraMap, intValuation_unif]
  exact WithZero.exp_ne_zero

/-- Every element of `O_v` is close to an element of `𝓞 k`. -/
theorem exists_int_near {x : Kvv v} (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : 𝓞 k, ‖algebraMap (𝓞 k) (Kvv v) r - x‖ < ε := by
  obtain ⟨_, hy, y, rfl⟩ := (denseRange_algebraMap k v).inter_open_nonempty _
    (isOpen_ball (x := x) (ε := min ε 1)) ⟨x, mem_ball_self (lt_min hε one_pos)⟩
  rw [mem_ball, dist_eq_norm, lt_min_iff] at hy
  have hy1 : v.valuation k y ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation', ← Valued.toNormedField.norm_le_one_iff]
    have := IsUltrametricDist.norm_add_le_max (algebraMap k (Kvv v) y - x) x
    rw [sub_add_cancel] at this
    exact this.trans (max_le hy.2.le hx)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_unif_lt_one v)
  obtain ⟨r, hr⟩ := v.exists_valuation_sub_lt_of_integer hy1
    (Units.mk0 (WithZero.exp (-(n : ℤ))) WithZero.exp_ne_zero)
  refine ⟨r, ?_⟩
  have h1 : ‖algebraMap (𝓞 k) (Kvv v) r - algebraMap k (Kvv v) y‖ < ε := by
    refine lt_trans ?_ hn
    rw [← norm_pow, Valued.toNormedField.norm_lt_iff, valued_unif_pow,
      IsScalarTower.algebraMap_apply (𝓞 k) k (Kvv v), ← map_sub]
    exact (valuedAdicCompletion_eq_valuation' v _).trans_lt hr
  have := IsUltrametricDist.norm_add_le_max
    (algebraMap (𝓞 k) (Kvv v) r - algebraMap k (Kvv v) y) (algebraMap k (Kvv v) y - x)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt h1 hy.1)

end

instance charZeroKv (v : Place) : CharZero (Kv v) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (Kv v)).injective

/-- `ℤ_v`. -/
abbrev Zv (v : Place) : Type := v.adicCompletionIntegers ℚ

theorem prime_prime (v : Place) : v.prime.Prime := Rat.HeightOneSpectrum.prime_natGenerator v

theorem prime_injective : Function.Injective Place.prime := fun v w h ↦
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext h)

/-- The place over a prime. -/
def placeOf (p : ℕ) (hp : p.Prime) : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩

@[simp] theorem prime_placeOf (p : ℕ) (hp : p.Prime) : (placeOf p hp).prime = p :=
  congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)

theorem finite_dvd {n : ℕ} (hn : n ≠ 0) : {v : Place | v.prime ∣ n}.Finite :=
  (n.primeFactors.finite_toSet.preimage prime_injective.injOn).subset fun v hv ↦
    Nat.mem_primeFactors.2 ⟨prime_prime v, hv, hn⟩

theorem asIdeal_eq (v : Place) : v.asIdeal = Ideal.span {(v.prime : 𝓞 ℚ)} := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h := Rat.HeightOneSpectrum.span_natGenerator v
  have h2 : Ideal.map e (Ideal.span {(v.prime : 𝓞 ℚ)}) = Ideal.map e v.asIdeal := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]; exact h
  have h3 := congrArg (Ideal.comap e) h2
  rwa [Ideal.comap_map_of_bijective e e.bijective, Ideal.comap_map_of_bijective e e.bijective,
    eq_comm] at h3

variable {v : Place}

theorem vdeep_zero_iff {x : Kv v} : VDeep v 0 x ↔ Valued.v x ≤ 1 := by simp [VDeep]

theorem vdeep_succ_of_not_le {n : ℤ} {x : Kv v} (h : ¬ exp (-n) ≤ Valued.v x) :
    VDeep v (n + 1) x := by
  rw [not_le] at h
  rw [VDeep]
  by_cases hx : Valued.v x = 0
  · simp [hx]
  rw [← exp_log hx] at h ⊢
  rw [exp_lt_exp] at h
  rw [exp_le_exp]; omega

theorem vdeep_one_iff {x : Kv v} : VDeep v 1 x ↔ Valued.v x < 1 := by
  refine ⟨fun h ↦ lt_of_le_of_lt h (by simp), fun h ↦ ?_⟩
  simpa using vdeep_succ_of_not_le (n := 0) (x := x) (by simpa using h)

theorem valued_algebraMap_aux {K : Type} [Field K] [Algebra (𝓞 ℚ) K] [IsFractionRing (𝓞 ℚ) K]
    (v : Place) (q : K) : Valued.v (algebraMap K (v.adicCompletion K) q) = v.valuation K q :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v q

theorem valued_ratCast (q : ℚ) : Valued.v (q : Kv v) = v.valuation ℚ q := by
  rw [← valued_algebraMap_aux, eq_ratCast]

theorem valued_intCast (z : ℤ) :
    Valued.v (z : Kv v) = v.intValuation (z : 𝓞 ℚ) := by
  rw [← v.valuation_of_algebraMap (K := ℚ), ← valued_ratCast]
  simp

theorem vdeep_intCast (z : ℤ) : VDeep v 0 (z : Kv v) := by
  rw [vdeep_zero_iff, valued_intCast]; exact v.intValuation_le_one _

theorem vdeep_intCast_iff (z : ℤ) (n : ℕ) : VDeep v n (z : Kv v) ↔ (v.prime : ℤ) ^ n ∣ z := by
  rw [VDeep, valued_intCast, HeightOneSpectrum.intValuation_le_pow_iff_mem, asIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have := map_dvd_iff Rat.ringOfIntegersEquiv (a := (v.prime : 𝓞 ℚ) ^ n) (b := (z : 𝓞 ℚ))
  simpa using this.symm

theorem vdeep_natCast_iff (m n : ℕ) : VDeep v n (m : Kv v) ↔ v.prime ^ n ∣ m := by
  have := vdeep_intCast_iff (v := v) m n
  rw [Int.cast_natCast] at this
  rw [this]; exact_mod_cast Iff.rfl

theorem vdeep_null (n : ℤ) : VDeep v n 0 := by simp [VDeep]

theorem vdeep_one : VDeep v 0 (1 : Kv v) := by simp [VDeep]

theorem vd_mono {m n : ℤ} {x : Kv v} (h : VDeep v n x) (hmn : m ≤ n) : VDeep v m x :=
  le_trans h (exp_le_exp.2 (neg_le_neg hmn))

theorem vd_add {n : ℤ} {x y : Kv v} (hx : VDeep v n x) (hy : VDeep v n y) :
    VDeep v n (x + y) := Valuation.map_add_le _ hx hy

theorem vd_neg {n : ℤ} {x : Kv v} (hx : VDeep v n x) : VDeep v n (-x) := by
  rwa [VDeep, Valuation.map_neg]

theorem vd_sub {n : ℤ} {x y : Kv v} (hx : VDeep v n x) (hy : VDeep v n y) :
    VDeep v n (x - y) := Valuation.map_sub_le _ hx hy

theorem vd_mul {m n : ℤ} {x y : Kv v} (hx : VDeep v m x) (hy : VDeep v n y) :
    VDeep v (m + n) (x * y) := by
  rw [VDeep, map_mul, neg_add, exp_add]; exact mul_le_mul' hx hy

theorem vd_mul0 {n : ℤ} {x y : Kv v} (hx : VDeep v 0 x) (hy : VDeep v n y) :
    VDeep v n (x * y) := by simpa using vd_mul hx hy

theorem vd_mul0' {n : ℤ} {x y : Kv v} (hx : VDeep v n x) (hy : VDeep v 0 y) :
    VDeep v n (x * y) := by simpa using vd_mul hx hy

theorem vdeep_sum {ι : Type} (s : Finset ι) {n : ℤ} {f : ι → Kv v}
    (h : ∀ i ∈ s, VDeep v n (f i)) : VDeep v n (∑ i ∈ s, f i) :=
  Valuation.map_sum_le _ h

theorem exists_vdeep (x : Kv v) : ∃ n : ℕ, VDeep v (-n) x := by
  by_cases hx : Valued.v x = 0
  · exact ⟨0, by simp [VDeep, hx]⟩
  obtain ⟨j, hj⟩ : ∃ j, Valued.v x = exp j := ⟨_, (exp_log hx).symm⟩
  refine ⟨j.toNat, ?_⟩
  rw [VDeep, neg_neg, hj, exp_le_exp]; omega

theorem exists_vdeep_all {ι : Type} [Finite ι] (f : ι → Kv v) :
    ∃ n : ℕ, ∀ i, VDeep v (-n) (f i) := by
  have := Fintype.ofFinite ι
  choose n hn using fun i ↦ exists_vdeep (f i)
  exact ⟨Finset.univ.sup n, fun i ↦ vd_mono (hn i)
    (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (Finset.mem_univ i))))⟩

theorem eq_zero_of_forall_vdeep {x : Kv v} (h : ∀ n : ℕ, VDeep v n x) : x = 0 := by
  by_contra hx
  have hx' : Valued.v x ≠ 0 := by simpa using hx
  obtain ⟨j, hj⟩ : ∃ j, Valued.v x = exp j := ⟨_, (exp_log hx').symm⟩
  have := h ((-j).toNat + 1)
  rw [VDeep, hj, exp_le_exp] at this
  push_cast at this; omega

theorem vdeep_mul_of_eq {n j : ℤ} {c x : Kv v} (hc : Valued.v c = exp (-j)) :
    VDeep v (j + n) (c * x) ↔ VDeep v n x := by
  rw [VDeep, VDeep, map_mul, hc, neg_add, exp_add,
    mul_le_mul_iff_right₀ (zero_lt_iff.2 exp_ne_zero)]

theorem ne_zero_of_valued {j : ℤ} {c : Kv v} (hc : Valued.v c = exp (-j)) : c ≠ 0 := by
  rintro rfl; exact exp_ne_zero (hc.symm.trans (map_zero _))

theorem vdeep_of_eq {j : ℤ} {c x : Kv v} (hc : Valued.v c = exp (-j)) :
    VDeep v j x ↔ VDeep v 0 (c⁻¹ * x) := by
  rw [← vdeep_mul_of_eq (n := 0) hc, add_zero, mul_inv_cancel_left₀ (ne_zero_of_valued hc)]

theorem vdeep_inv {c : Kv v} (hc : Valued.v c = 1) : VDeep v 0 c⁻¹ := by
  rw [vdeep_zero_iff, map_inv₀, hc, inv_one]

theorem valued_natCast' (n : ℕ) : Valued.v (n : Kv v) = v.intValuation (n : 𝓞 ℚ) := by
  rw [← valued_algebraMap]; simp

theorem vdeep_natCast (n : ℕ) : VDeep v 0 (n : Kv v) := by
  rw [vdeep_zero_iff, valued_natCast']; exact v.intValuation_le_one _

theorem valued_natCast {m : ℕ} (hm : m ≠ 0) :
    Valued.v (m : Kv v) = exp (-(m.factorization v.prime : ℤ)) := by
  have hp := prime_prime v
  refine le_antisymm ((vdeep_natCast_iff m _).2 (Nat.ordProj_dvd m _)) (not_lt.1 fun h ↦ ?_)
  have := (vdeep_natCast_iff m (m.factorization v.prime + 1)).1
    (by simpa using vdeep_succ_of_not_le (not_le.2 h))
  exact Nat.pow_succ_factorization_not_dvd hm hp this

theorem valued_prime : Valued.v (v.prime : Kv v) = exp (-1) := by
  rw [valued_natCast (prime_prime v).ne_zero, (prime_prime v).factorization_self]; rfl

theorem prime_ne_zero' : (v.prime : Kv v) ≠ 0 := Nat.cast_ne_zero.2 (prime_prime v).ne_zero

theorem valued_natCast_of_not_dvd {m : ℕ} (h : ¬ v.prime ∣ m) : Valued.v (m : Kv v) = 1 := by
  have hm : m ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  rw [valued_natCast hm, Nat.factorization_eq_zero_of_not_dvd h]; simp

theorem valued_pow_prime (n : ℤ) : Valued.v ((v.prime : Kv v) ^ n) = exp (-n) := by
  rw [map_zpow₀, valued_prime, ← exp_zsmul]; simp

/-- Scaling by a power of `p` shifts the depth. -/
theorem vdeep_zpow_mul {m n : ℤ} {x : Kv v} :
    VDeep v (m + n) ((v.prime : Kv v) ^ m * x) ↔ VDeep v n x := by
  rw [VDeep, VDeep, map_mul, valued_pow_prime, neg_add, exp_add,
    mul_le_mul_iff_right₀ (zero_lt_iff.2 exp_ne_zero)]

theorem vdeep_pow_mul {m n : ℕ} {x : Kv v} :
    VDeep v (m + n : ℕ) ((v.prime : Kv v) ^ m * x) ↔ VDeep v n x := by
  rw [Nat.cast_add, ← zpow_natCast, vdeep_zpow_mul]

theorem valued_eq_one' {x : Kv v} (h0 : VDeep v 0 x) (h1 : ¬ VDeep v 1 x) : Valued.v x = 1 :=
  le_antisymm (vdeep_zero_iff.1 h0) (not_lt.1 (mt vdeep_one_iff.2 h1))

theorem not_vdeep_one {x : Kv v} (h : Valued.v x = 1) : ¬ VDeep v 1 x := by
  rw [vdeep_one_iff, h]; exact lt_irrefl _

theorem vd_mul' {x y : Kv v} (hx : VDeep v 0 x) (hy : VDeep v 0 y) : VDeep v 0 (x * y) :=
  vd_mul0 hx hy

theorem vd_pow {x : Kv v} (hx : VDeep v 0 x) (n : ℕ) : VDeep v 0 (x ^ n) := by
  induction n with
  | zero => simp [VDeep]
  | succ n ih => rw [pow_succ]; exact vd_mul' ih hx

/-- `ℤ_v`. -/
abbrev Ov (v : Place) : ValuationSubring (Kv v) := v.adicCompletionIntegers ℚ

theorem natCast_ne_zero' (v : Place) {n : ℕ} (hn : n ≠ 0) : (n : Kv v) ≠ 0 := Nat.cast_ne_zero.2 hn

theorem prime_ne_zero (v : Place) : (v.prime : Kv v) ≠ 0 :=
  natCast_ne_zero' v (prime_prime v).ne_zero

theorem valued_prime_pow (v : Place) (k : ℕ) :
    Valued.v ((v.prime : Kv v) ^ k) = WithZero.exp (-(k : ℤ)) := by
  rw [← zpow_natCast, valued_pow_prime]

theorem vdeep_pow_iff {v : Place} (k : ℕ) (x : Kv v) :
    VDeep v k x ↔ ((v.prime : Kv v) ^ k)⁻¹ * x ∈ Ov v :=
  (vdeep_of_eq (valued_prime_pow v k)).trans vdeep_zero_iff

theorem inv_natCast_mem_Ov {v : Place} {n : ℕ} (h : ¬ v.prime ∣ n) : (n : Kv v)⁻¹ ∈ Ov v :=
  vdeep_zero_iff.1 (vdeep_inv (valued_natCast_of_not_dvd h))

variable {v : Place}

instance factPrime (v : Place) : Fact v.prime.Prime := ⟨prime_prime v⟩

instance neZeroPow (v : Place) (n : ℕ) : NeZero (v.prime ^ n) :=
  ⟨pow_ne_zero _ (prime_prime v).ne_zero⟩

variable (v) in
/-- `p^n` in `ℚ_v`. -/
abbrev pp (n : ℕ) : Kv v := (v.prime : Kv v) ^ n

theorem pp_ne (n : ℕ) : pp v n ≠ 0 := pow_ne_zero _ (prime_ne_zero v)

theorem pp_mem (n : ℕ) : pp v n ∈ Ov v := pow_mem (natCast_mem _ _) _

theorem pp_add (m n : ℕ) : pp v (m + n) = pp v m * pp v n := pow_add _ _ _

variable (v) in
/-- `x ∈ p^n ℤ_v`. -/
def Dp (n : ℕ) (x : Kv v) : Prop := x * (pp v n)⁻¹ ∈ Ov v

theorem Dp.iff {n : ℕ} {x : Kv v} : Dp v n x ↔ ∃ y ∈ Ov v, x = pp v n * y := by
  constructor
  · intro h
    exact ⟨_, h, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ (pp_ne n), mul_one]⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [Dp, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pp_ne n), one_mul]

theorem Dp.vdeep {n : ℕ} {x : Kv v} : Dp v n x ↔ VDeep v n x := by
  rw [vdeep_pow_iff, Dp, mul_comm]

theorem Dp.zero_iff {x : Kv v} : Dp v 0 x ↔ x ∈ Ov v := by simp [Dp]

theorem Dp.zero (n : ℕ) : Dp v n 0 := by simp [Dp]

theorem Dp.add {n : ℕ} {x y : Kv v} (hx : Dp v n x) (hy : Dp v n y) : Dp v n (x + y) := by
  rw [Dp, add_mul]; exact add_mem hx hy

theorem Dp.neg {n : ℕ} {x : Kv v} (hx : Dp v n x) : Dp v n (-x) := by
  rw [Dp, neg_mul]; exact neg_mem hx

theorem Dp.sub {n : ℕ} {x y : Kv v} (hx : Dp v n x) (hy : Dp v n y) : Dp v n (x - y) := by
  rw [Dp, sub_mul]; exact sub_mem hx hy

theorem Dp.mul_left {n : ℕ} {x y : Kv v} (hx : Dp v n x) (hy : y ∈ Ov v) : Dp v n (y * x) := by
  rw [Dp, mul_assoc]; exact mul_mem hy hx

theorem Dp.mul_right {n : ℕ} {x y : Kv v} (hx : Dp v n x) (hy : y ∈ Ov v) : Dp v n (x * y) := by
  rw [mul_comm]; exact hx.mul_left hy

theorem Dp.mul {m n : ℕ} {x y : Kv v} (hx : Dp v m x) (hy : Dp v n y) : Dp v (m + n) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := Dp.iff.mp hx
  obtain ⟨b, hb, rfl⟩ := Dp.iff.mp hy
  exact Dp.iff.mpr ⟨a * b, mul_mem ha hb, by ring⟩

theorem Dp.mem {n : ℕ} {x : Kv v} (hx : Dp v n x) : x ∈ Ov v := by
  obtain ⟨a, ha, rfl⟩ := Dp.iff.mp hx
  exact mul_mem (pp_mem n) ha

theorem Dp.mono {m n : ℕ} {x : Kv v} (h : m ≤ n) (hx : Dp v n x) : Dp v m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a, ha, rfl⟩ := Dp.iff.mp hx
  exact Dp.iff.mpr ⟨pp v k * a, mul_mem (pp_mem k) ha, by ring⟩

theorem Dp.self (n : ℕ) : Dp v n (pp v n) := Dp.iff.mpr ⟨1, one_mem _, (mul_one _).symm⟩

theorem Dp.pp_mul {m n : ℕ} {x : Kv v} : Dp v (m + n) (pp v m * x) ↔ Dp v n x := by
  have : pp v m * x * (pp v (m + n))⁻¹ = x * (pp v n)⁻¹ := by
    have := pp_ne (v := v) m
    rw [pp_add]; field_simp
  rw [Dp, this, Dp]

theorem Dp.sum {ι : Type*} {n : ℕ} {s : Finset ι} {f : ι → Kv v} (h : ∀ i ∈ s, Dp v n (f i)) :
    Dp v n (∑ i ∈ s, f i) := by
  rw [Dp, Finset.sum_mul]; exact sum_mem h

theorem Dp.symm {n : ℕ} {x y : Kv v} (h : Dp v n (x - y)) : Dp v n (y - x) := by
  simpa using h.neg

theorem Dp.trans {n : ℕ} {x y z : Kv v} (h : Dp v n (x - y)) (h' : Dp v n (y - z)) :
    Dp v n (x - z) := by simpa using h.add h'

theorem not_dp_one : ¬ Dp v 1 1 := by
  rw [Dp.vdeep, VDeep, map_one]; simp

theorem dp_natCast_iff (k a : ℕ) : Dp v k (a : Kv v) ↔ v.prime ^ k ∣ a :=
  Dp.vdeep.trans (vdeep_natCast_iff a k)

theorem valued_eq_one {x : Kv v} (hx : x ∈ Ov v) (h : ¬ Dp v 1 x) : Valued.v x = 1 := by
  have h1 : Valued.v x ≤ 1 := hx
  refine h1.eq_or_lt.resolve_right fun hlt => h ?_
  rw [Dp.vdeep, VDeep]
  rcases eq_or_ne (Valued.v x) 0 with h0 | h0
  · rw [h0]; exact bot_le
  rw [← WithZero.exp_log h0] at hlt ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  rw [WithZero.exp_le_exp]; omega

theorem inv_mem_of_not_dp {x : Kv v} (hx : x ∈ Ov v) (h : ¬ Dp v 1 x) : x⁻¹ ∈ Ov v := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, valued_eq_one hx h, inv_one]

theorem ne_zero_of_not_dp {n : ℕ} {x : Kv v} (h : ¬ Dp v n x) : x ≠ 0 := by
  rintro rfl; exact h (Dp.zero n)

theorem dp_of_exact {k : ℕ} {x : Kv v} (h : Valued.v x = WithZero.exp (-(k : ℤ))) :
    Dp v k x ∧ ¬ Dp v (k + 1) x := by
  rw [Dp.vdeep, Dp.vdeep, VDeep, VDeep, h]; simp

/-! ## Reduction -/

theorem exists_nat_near {x : Kv v} (hx : x ∈ Ov v) (n : ℕ) :
    ∃ a : ℕ, Dp v n (x - a) := by
  have hpos : 0 < ‖pp v n‖ := norm_pos_iff.2 (pp_ne n)
  obtain ⟨r, hr⟩ := exists_int_near v ((norm_le_one_iff_mem v x).2 hx) hpos
  obtain ⟨z, rfl⟩ := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.surjective r
  have hz : Dp v n (x - z) := by
    rw [Dp.vdeep, VDeep, ← valued_prime_pow, ← Valued.toNormedField.norm_le_iff, norm_sub_rev]
    simpa using hr.le
  have hN : (0 : ℤ) < (v.prime ^ n : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨(z % (v.prime ^ n : ℕ)).toNat, hz.trans ?_⟩
  have e : (((z % (v.prime ^ n : ℕ)).toNat : ℕ) : ℤ) = z - (v.prime ^ n : ℕ) * (z / (v.prime ^ n : ℕ)) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne'), Int.emod_def]
  have e' : (z : Kv v) - ((z % (v.prime ^ n : ℕ)).toNat : ℕ) =
      pp v n * ((z / (v.prime ^ n : ℕ) : ℤ) : Kv v) := by
    rw [← Int.cast_natCast, e]; push_cast; simp only [pp]; ring
  rw [e']
  exact (Dp.self n).mul_right (intCast_mem _ _)

theorem natCast_eq_of_dp {n a b : ℕ} (h : Dp v n ((a : Kv v) - b)) :
    (a : ZMod (v.prime ^ n)) = b := by
  rcases le_total b a with hab | hab
  · rw [← Nat.cast_sub hab, dp_natCast_iff] at h
    rw [← sub_eq_zero, ← Nat.cast_sub hab, ZMod.natCast_eq_zero_iff]; exact h
  · have h := h.symm
    rw [← Nat.cast_sub hab, dp_natCast_iff] at h
    rw [eq_comm, ← sub_eq_zero, ← Nat.cast_sub hab, ZMod.natCast_eq_zero_iff]; exact h

variable (v) in
open Classical in
/-- Reduction modulo `p^n`, meaningful on `ℤ_v`. -/
def red (n : ℕ) (x : Kv v) : ZMod (v.prime ^ n) :=
  if h : x ∈ Ov v then ((exists_nat_near h n).choose : ℕ) else 0

theorem dp_red {x : Kv v} (hx : x ∈ Ov v) (n : ℕ) :
    ∃ a : ℕ, Dp v n (x - a) ∧ red v n x = a :=
  ⟨_, (exists_nat_near hx n).choose_spec, by rw [red, dif_pos hx]⟩

theorem red_eq {n a : ℕ} {x : Kv v} (h : Dp v n (x - a)) : red v n x = a := by
  have hx : x ∈ Ov v := by simpa using add_mem h.mem (natCast_mem (Ov v) a)
  obtain ⟨b, hb, e⟩ := dp_red hx n
  rw [e]; exact natCast_eq_of_dp (hb.symm.trans h)

theorem red_natCast (n a : ℕ) : red v n (a : Kv v) = a := red_eq (by simpa using Dp.zero n)

theorem red_zero (n : ℕ) : red v n 0 = 0 := by simpa using red_natCast (v := v) n 0

theorem red_one (n : ℕ) : red v n 1 = 1 := by simpa using red_natCast (v := v) n 1

theorem red_add {n : ℕ} {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) :
    red v n (x + y) = red v n x + red v n y := by
  obtain ⟨a, ha, e⟩ := dp_red hx n
  obtain ⟨b, hb, e'⟩ := dp_red hy n
  rw [e, e', ← Nat.cast_add]
  refine red_eq ?_
  convert ha.add hb using 1; push_cast; ring

theorem red_mul {n : ℕ} {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) :
    red v n (x * y) = red v n x * red v n y := by
  obtain ⟨a, ha, e⟩ := dp_red hx n
  obtain ⟨b, hb, e'⟩ := dp_red hy n
  rw [e, e', ← Nat.cast_mul]
  refine red_eq ?_
  convert (ha.mul_right hy).add (hb.mul_left (natCast_mem (Ov v) a)) using 1; push_cast; ring

theorem red_neg {n : ℕ} {x : Kv v} (hx : x ∈ Ov v) : red v n (-x) = -red v n x := by
  rw [eq_neg_iff_add_eq_zero, ← red_add (neg_mem hx) hx, neg_add_cancel, red_zero]

theorem red_sub {n : ℕ} {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) :
    red v n (x - y) = red v n x - red v n y := by
  rw [sub_eq_add_neg, red_add hx (neg_mem hy), red_neg hy, sub_eq_add_neg]

theorem red_eq_zero_iff {n : ℕ} {x : Kv v} (hx : x ∈ Ov v) : red v n x = 0 ↔ Dp v n x := by
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := dp_red hx n
    rw [e, ZMod.natCast_eq_zero_iff, ← dp_natCast_iff] at h
    simpa using ha.add h
  · intro h; simpa using red_eq (a := 0) (by simpa using h)

theorem red_eq_iff {n : ℕ} {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) :
    red v n x = red v n y ↔ Dp v n (x - y) := by
  rw [← red_eq_zero_iff (sub_mem hx hy), red_sub hx hy, sub_eq_zero]

theorem red_val {n : ℕ} (a : ZMod (v.prime ^ n)) : red v n (a.val : Kv v) = a := by
  rw [red_natCast, ZMod.natCast_zmod_val]

/-- Reduction modulo `p`. -/
def rd (x : Kv v) : ZMod v.prime := ZMod.castHom (show v.prime ∣ v.prime ^ 1 by simp) _ (red v 1 x)

theorem rd_eq_zero_iff {x : Kv v} (hx : x ∈ Ov v) : rd x = 0 ↔ Dp v 1 x := by
  obtain ⟨a, ha, e⟩ := dp_red hx 1
  rw [rd, e, map_natCast, ZMod.natCast_eq_zero_iff, ← red_eq_zero_iff hx, e,
    ZMod.natCast_eq_zero_iff, pow_one]

theorem rd_add {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) : rd (x + y) = rd x + rd y := by
  rw [rd, red_add hx hy, map_add]; rfl

theorem rd_mul {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) : rd (x * y) = rd x * rd y := by
  rw [rd, red_mul hx hy, map_mul]; rfl

theorem rd_sub {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) : rd (x - y) = rd x - rd y := by
  rw [rd, red_sub hx hy, map_sub]; rfl

theorem rd_natCast (a : ℕ) : rd (a : Kv v) = a := by rw [rd, red_natCast, map_natCast]

theorem rd_one : rd (1 : Kv v) = 1 := by rw [rd, red_one, map_one]

theorem rd_zero : rd (0 : Kv v) = 0 := by rw [rd, red_zero, map_zero]

theorem rd_pow {x : Kv v} (hx : x ∈ Ov v) (k : ℕ) : rd (x ^ k) = rd x ^ k := by
  induction k with
  | zero => simp [rd_one]
  | succ k ih => rw [pow_succ, pow_succ, rd_mul (pow_mem hx _) hx, ih]

theorem rd_eq_iff {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) :
    rd x = rd y ↔ Dp v 1 (x - y) := by
  rw [← rd_eq_zero_iff (sub_mem hx hy), rd_sub hx hy, sub_eq_zero]

theorem rd_eq_redv {n : ℕ} (hn : 1 ≤ n) (h : v.prime ∣ v.prime ^ n) {x : Kv v} (hx : x ∈ Ov v) :
    ZMod.castHom h (ZMod v.prime) (red v n x) = rd x := by
  obtain ⟨a, ha, e⟩ := dp_red hx n
  rw [e, map_natCast, rd, red_eq (ha.mono hn), map_natCast]

end

end LayerExclusion.L
end
