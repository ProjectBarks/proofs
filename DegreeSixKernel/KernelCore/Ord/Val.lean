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
public import DegreeSixKernel.KernelCore.Ord.Cpt
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Depth in the completion at a finite place -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

set_option autoImplicit false

namespace KernelCore.Ord

open KernelCore DegreeSixKernel NumberField IsDedekindDomain WithZero Filter Topology Metric

noncomputable section
/-- Keeps the `ℚ`-algebra structure of `ℚ_v` used in the challenge, which the `CharZero`
instance of `TauCeti` would otherwise displace. -/
instance (priority := high) algKv (v : Place) : Algebra ℚ (Kv v) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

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

/-- The absolute norm `Nv`. -/
abbrev nv (v : Place) : ℕ := Ideal.absNorm v.asIdeal

/-- `ord_v(m)`. -/
abbrev ordN (v : Place) (m : ℕ) : ℕ := m.factorization v.prime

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

/-- The ring of integers of `k_v`. -/
abbrev Ov (v : Place) : ValuationSubring (Kv v) := v.adicCompletionIntegers ℚ

/-- The image of `q` in `k_v`. -/
abbrev kv (v : Place) (q : ℚ) : Kv v := algebraMap ℚ (Kv v) q

theorem mem_Ov {x : Kv v} : x ∈ Ov v ↔ VDeep v 0 x := vdeep_zero_iff.symm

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

/-- An element of depth exactly `n`. -/
def pw (v : Place) (n : ℕ) : Kv v := algebraMap (𝓞 ℚ) (Kv v) (unif v) ^ n

theorem valued_pw (n : ℕ) : Valued.v (pw v n) = exp (-(n : ℤ)) := valued_unif_pow v n

theorem valued_kv (q : ℚ) : Valued.v (kv v q) = v.valuation ℚ q :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v q

theorem vdeep_int (r : 𝓞 ℚ) : VDeep v 0 (kv v (r : ℚ)) := by
  rw [vdeep_zero_iff, valued_kv]; exact v.valuation_le_one r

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

theorem valued_eq_one {x : Kv v} (h0 : VDeep v 0 x) (h1 : ¬ VDeep v 1 x) : Valued.v x = 1 :=
  le_antisymm (vdeep_zero_iff.1 h0) (not_lt.1 (mt vdeep_one_iff.2 h1))

theorem not_vdeep_one {x : Kv v} (h : Valued.v x = 1) : ¬ VDeep v 1 x := by
  rw [vdeep_one_iff, h]; exact lt_irrefl _

theorem ordN_one : ordN v 1 = 0 := by simp [ordN]

theorem ordN_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : ordN v (m * n) = ordN v m + ordN v n := by
  simp [ordN, Nat.factorization_mul hm hn]

theorem ordN_pow {m : ℕ} (hm : m ≠ 0) (j : ℕ) : ordN v (m ^ j) = j * ordN v m := by
  simp [ordN, Nat.factorization_pow]

theorem ordN_eq_zero_iff {n : ℕ} (hn : n ≠ 0) : ordN v n = 0 ↔ (n : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [← HeightOneSpectrum.intValuation_eq_one_iff, ← valued_natCast', valued_natCast hn,
    ← exp_zero, exp_inj]
  simp [ordN]

theorem nv_ne_zero (v : Place) : nv v ≠ 0 := fun h ↦ v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem ordN_nv_pos (v : Place) : 0 < ordN v (nv v) :=
  Nat.pos_of_ne_zero fun h ↦ (ordN_eq_zero_iff (nv_ne_zero v)).1 h (Ideal.absNorm_mem _)

theorem le_ordN_nv_pow (v : Place) (j : ℕ) : j ≤ ordN v (nv v ^ j) := by
  rw [ordN_pow (nv_ne_zero v)]; exact Nat.le_mul_of_pos_right _ (ordN_nv_pos v)

theorem finite_ordN {n : ℕ} (hn : n ≠ 0) : {v : Place | ordN v n ≠ 0}.Finite := by
  have h0 : Ideal.span {(n : 𝓞 ℚ)} ≠ 0 := by simpa using hn
  refine (Ideal.finite_factors h0).subset fun v hv ↦ ?_
  have h : (n : 𝓞 ℚ) ∈ v.asIdeal := by_contra fun h ↦ hv ((ordN_eq_zero_iff hn).2 h)
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h)

theorem finite_not_vdeep (q : ℚ) : {v : Place | ¬ VDeep v 0 (kv v q)}.Finite := by
  refine (HeightOneSpectrum.Support.finite (𝓞 ℚ) q).subset fun v hv ↦ ?_
  change 1 < v.valuation ℚ q
  rw [← valued_kv]; exact not_le.1 fun h ↦ hv (vdeep_zero_iff.2 h)

theorem finite_not_unit {q : ℚ} (hq : q ≠ 0) : {v : Place | Valued.v (kv v q) ≠ 1}.Finite := by
  refine ((finite_not_vdeep q).union (finite_not_vdeep q⁻¹)).subset fun v hv ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, vdeep_zero_iff, map_inv₀] at h
  apply hv
  refine le_antisymm h.1 ?_
  have : Valued.v (kv v q) ≠ 0 := by simpa using hq
  exact (inv_le_one₀ (zero_lt_iff.2 this)).1 h.2

/-! ## Rationals -/

/-- A rational that is integral at every place is an integer. -/
theorem exists_int_of_vdeep {q : ℚ} (h : ∀ v : Place, VDeep v 0 (q : Kv v)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 ℚ) ℚ q
    fun v ↦ by rw [← valued_ratCast]; exact vdeep_zero_iff.1 (h v)
  exact ⟨Rat.ringOfIntegersEquiv r, (Rat.ringOfIntegersEquiv_apply_coe r).trans hr⟩

theorem exists_int_of_vdeep_fact {q : ℚ} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ v : Place, VDeep v (n.factorization v.prime) (q : Kv v)) :
    ∃ z : ℤ, (n : ℚ) * z = q := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  obtain ⟨z, hz⟩ := exists_int_of_vdeep (q := q / n) fun v ↦ by
    rw [← vdeep_mul_of_eq (valued_natCast hn), add_zero, Rat.cast_div, Rat.cast_natCast,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
    exact h v
  exact ⟨z, by rw [hz, mul_div_cancel₀ _ hn']⟩

/-! ## Approximation -/

theorem exists_int_eq (r : 𝓞 ℚ) : ∃ z : ℤ, (z : 𝓞 ℚ) = r :=
  ⟨Rat.ringOfIntegersEquiv r, Rat.ringOfIntegersEquiv.injective (map_intCast _ _)⟩

theorem mem_Zv {x : Kv v} : x ∈ v.adicCompletionIntegers ℚ ↔ VDeep v 0 x :=
  vdeep_zero_iff.symm

theorem vdeep_coe (x : Zv v) : VDeep v 0 (x : Kv v) := mem_Zv.1 x.2

/-- Simultaneous approximation of local integers by an integer. -/
theorem exists_int_approx (s : Finset Place) (x : ∀ v : Place, Kv v)
    (hx : ∀ v ∈ s, VDeep v 0 (x v)) (n : Place → ℕ) :
    ∃ z : ℤ, ∀ v ∈ s, VDeep v (n v) (x v - z) := by
  classical
  obtain ⟨r, hr⟩ := HeightOneSpectrum.exists_forall_valued_sub_le (K := ℚ) s
    (fun v ↦ if h : v ∈ s then ⟨x v, mem_Zv.2 (hx v h)⟩ else 0) n
  obtain ⟨z, rfl⟩ := exists_int_eq r
  exact ⟨z, fun v hv ↦ by simpa [hv, VDeep] using hr v hv⟩

theorem exists_zint_near {x : Kv v} (hx : VDeep v 0 x) (n : ℕ) :
    ∃ z : ℤ, VDeep v n (x - z) := by
  obtain ⟨r, hr⟩ := v.exists_valued_sub_le (K := ℚ) ⟨x, mem_Zv.2 hx⟩ n
  obtain ⟨z, rfl⟩ := exists_int_eq r
  exact ⟨z, by simpa [VDeep] using hr⟩

theorem exists_rat_near (x : Kv v) (n : ℤ) : ∃ q : ℚ, VDeep v n (x - q) := by
  obtain ⟨k, hk⟩ := exists_vdeep x
  have hk' : VDeep v 0 ((v.prime : Kv v) ^ (k : ℤ) * x) := by
    simpa using (vdeep_zpow_mul (m := k) (n := -k)).2 hk
  obtain ⟨z, hz⟩ := exists_zint_near hk' (n + k).toNat
  refine ⟨z / (v.prime : ℚ) ^ k, ?_⟩
  rw [← vdeep_zpow_mul (m := k)]
  have hp : (v.prime : Kv v) ^ k ≠ 0 := pow_ne_zero _ prime_ne_zero'
  have : (v.prime : Kv v) ^ (k : ℤ) * (x - ((z / (v.prime : ℚ) ^ k : ℚ) : Kv v)) =
      (v.prime : Kv v) ^ (k : ℤ) * x - z := by
    push_cast; rw [zpow_natCast, mul_sub, mul_div_cancel₀ _ hp]
  rw [this]
  exact vd_mono hz (by omega)

theorem vd_mul' {x y : Kv v} (hx : VDeep v 0 x) (hy : VDeep v 0 y) : VDeep v 0 (x * y) :=
  vd_mul0 hx hy

theorem vd_pow {x : Kv v} (hx : VDeep v 0 x) (n : ℕ) : VDeep v 0 (x ^ n) := by
  induction n with
  | zero => simp [VDeep]
  | succ n ih => rw [pow_succ]; exact vd_mul' ih hx

theorem vdeep_ofNat (n : ℕ) [n.AtLeastTwo] : VDeep v 0 (OfNat.ofNat n : Kv v) := vdeep_natCast n

theorem valued_le_of_vdeep {x y : Kv v} {k : ℤ} (hx : Valued.v x = exp (-k)) :
    VDeep v k y ↔ Valued.v y ≤ Valued.v x := by rw [VDeep, hx]

theorem vdeep_of_valued {x : Kv v} {k : ℤ} (hx : Valued.v x = exp (-k)) : VDeep v k x := hx.le

theorem vdeep_div {x y : Kv v} (hy : y ≠ 0) (h : Valued.v x ≤ Valued.v y) : VDeep v 0 (x / y) := by
  rw [vdeep_zero_iff, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem vdeep_one_div {x y : Kv v} (hy : y ≠ 0) (h : Valued.v x < Valued.v y) :
    VDeep v 1 (x / y) := by
  rw [vdeep_one_iff, map_div₀]
  exact (div_lt_one₀ (zero_lt_iff.2 (by simpa using hy))).2 h

theorem isUnit_Zv {x : Zv v} : IsUnit x ↔ Valued.v (x : Kv v) = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one

theorem mem_maxIdeal_Zv {x : Zv v} :
    x ∈ IsLocalRing.maximalIdeal (Zv v) ↔ VDeep v 1 (x : Kv v) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_Zv, vdeep_one_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne x.2 h, fun h ↦ h.ne⟩

/-- An integer of depth at least `j` at `v` and a unit elsewhere. -/
theorem exists_only_at (v : Place) (j : ℕ) :
    ∃ s : 𝓞 ℚ, s ≠ 0 ∧ VDeep v j (kv v s) ∧ ∀ w : Place, w ≠ v → s ∉ w.asIdeal := by
  have hp := prime_prime v
  have h0 : v.prime ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
  refine ⟨((v.prime ^ j : ℕ) : 𝓞 ℚ), Nat.cast_ne_zero.2 h0, ?_, fun w hw ↦ ?_⟩
  · have : Valued.v ((v.prime ^ j : ℕ) : Kv v) = exp (-(j : ℤ)) := by
      rw [Nat.cast_pow, ← zpow_natCast, valued_pow_prime]
    have e : kv v ((((v.prime ^ j : ℕ) : 𝓞 ℚ)) : ℚ) = ((v.prime ^ j : ℕ) : Kv v) := by simp
    rw [e]; exact this.le
  · refine (ordN_eq_zero_iff h0).1 (Nat.factorization_eq_zero_of_not_dvd fun h ↦ hw ?_)
    exact prime_injective ((Nat.prime_dvd_prime_iff_eq (prime_prime w) hp).1
      ((prime_prime w).dvd_of_dvd_pow h))

/-! ## Topology -/

theorem isOpen_vdeep (j : ℤ) : IsOpen {x : Kv v | VDeep v j x} := by
  obtain ⟨c, hc⟩ := v.valuedAdicCompletion_surjective ℚ (exp (-j))
  have : {x : Kv v | VDeep v j x} = (fun x ↦ c⁻¹ * x) ⁻¹' (Ov v : Set (Kv v)) := by
    ext x; exact (vdeep_of_eq hc).trans mem_Ov.symm
  rw [this]
  exact (Valued.isOpen_valuationSubring _).preimage (continuous_const.mul continuous_id)

theorem isClosed_vdeep (j : ℤ) : IsClosed {x : Kv v | VDeep v j x} := by
  obtain ⟨c, hc⟩ := v.valuedAdicCompletion_surjective ℚ (exp (-j))
  have : {x : Kv v | VDeep v j x} = (fun x ↦ c⁻¹ * x) ⁻¹' (Ov v : Set (Kv v)) := by
    ext x; exact (vdeep_of_eq hc).trans mem_Ov.symm
  rw [this]
  exact (Valued.isClosed_valuationSubring _).preimage (continuous_const.mul continuous_id)

theorem isCompact_vdeep (j : ℤ) : IsCompact {x : Kv v | VDeep v j x} := by
  obtain ⟨c, hc⟩ := v.valuedAdicCompletion_surjective ℚ (exp (-j))
  have : {x : Kv v | VDeep v j x} = (fun x ↦ c * x) '' (Ov v : Set (Kv v)) := by
    ext x
    constructor
    · intro h
      exact ⟨c⁻¹ * x, mem_Ov.2 ((vdeep_of_eq hc).1 h),
        mul_inv_cancel_left₀ (ne_zero_of_valued hc) x⟩
    · rintro ⟨y, hy, rfl⟩
      exact (vdeep_of_eq hc).2 (by
        rw [inv_mul_cancel_left₀ (ne_zero_of_valued hc)]; exact mem_Ov.1 hy)
  rw [this]
  exact ((isCompact_unitBall v).of_isClosed_subset (Valued.isClosed_valuationSubring _) fun x hx ↦ mem_closedBall_zero_iff.2 ((norm_le_one_iff_mem v x).2 hx)).image
    (continuous_const.mul continuous_id)

theorem vdeep_mem_nhds (x : Kv v) (j : ℤ) : {y | VDeep v j (y - x)} ∈ 𝓝 x :=
  ((isOpen_vdeep j).preimage (continuous_id.sub continuous_const)).mem_nhds
    (by simpa using vdeep_null (v := v) j)

theorem exists_vdeep_subset {x : Kv v} {U : Set (Kv v)} (hU : U ∈ 𝓝 x) :
    ∃ n : ℕ, ∀ y, VDeep v n (y - x) → y ∈ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_unif_lt_one v)
  refine ⟨n, fun y hy ↦ h ?_⟩
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ?_ hn
  rw [← norm_pow, Valued.toNormedField.norm_le_iff, valued_unif_pow]
  exact hy

end

end KernelCore.Ord
end
