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
public import CubicKernel.Interface

@[expose] public section

/-! # Valuations at the finite places of `ℚ` -/

open NumberField IsDedekindDomain WithZero Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Defs CubicKernel.Core

noncomputable section

/-- Keeps the `ℚ`-algebra structure of `ℚ_v` used in `Challenge.lean`, which the `CharZero`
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

variable {v : Place}

/-! ## Depth -/

theorem vdeep_iff {n : ℤ} {x : Kv v} : VDeep v n x ↔ Valued.v x ≤ exp (-n) := Iff.rfl

theorem vdeep_zero_iff {x : Kv v} : VDeep v 0 x ↔ Valued.v x ≤ 1 := by simp [VDeep]

theorem vdeep_zero (n : ℤ) : VDeep v n 0 := by simp [VDeep]

theorem VDeep.mono {m n : ℤ} {x : Kv v} (h : VDeep v n x) (hmn : m ≤ n) : VDeep v m x :=
  le_trans h (exp_le_exp.2 (neg_le_neg hmn))

theorem VDeep.add {n : ℤ} {x y : Kv v} (hx : VDeep v n x) (hy : VDeep v n y) :
    VDeep v n (x + y) := Valuation.map_add_le _ hx hy

theorem VDeep.neg {n : ℤ} {x : Kv v} (hx : VDeep v n x) : VDeep v n (-x) := by
  rwa [VDeep, Valuation.map_neg]

theorem VDeep.sub {n : ℤ} {x y : Kv v} (hx : VDeep v n x) (hy : VDeep v n y) :
    VDeep v n (x - y) := Valuation.map_sub_le _ hx hy

theorem VDeep.mul {m n : ℤ} {x y : Kv v} (hx : VDeep v m x) (hy : VDeep v n y) :
    VDeep v (m + n) (x * y) := by
  rw [VDeep, map_mul, neg_add, exp_add]; exact mul_le_mul' hx hy

theorem VDeep.mul0 {n : ℤ} {x y : Kv v} (hx : VDeep v 0 x) (hy : VDeep v n y) :
    VDeep v n (x * y) := by simpa using VDeep.mul hx hy

theorem vdeep_sum {ι : Type} (s : Finset ι) {n : ℤ} {f : ι → Kv v}
    (h : ∀ i ∈ s, VDeep v n (f i)) : VDeep v n (∑ i ∈ s, f i) :=
  Valuation.map_sum_le _ h

theorem vdeep_swap {n : ℤ} {x y : Kv v} : VDeep v n (x - y) ↔ VDeep v n (y - x) := by
  rw [VDeep, VDeep, Valuation.map_sub_swap]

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

theorem exists_vdeep (x : Kv v) : ∃ n : ℕ, VDeep v (-n) x := by
  by_cases hx : Valued.v x = 0
  · exact ⟨0, by simp [VDeep, hx]⟩
  obtain ⟨k, hk⟩ : ∃ k, Valued.v x = exp k := ⟨_, (exp_log hx).symm⟩
  refine ⟨k.toNat, ?_⟩
  rw [VDeep, neg_neg, hk, exp_le_exp]; omega

theorem eq_zero_of_forall_vdeep {x : Kv v} (h : ∀ n : ℕ, VDeep v n x) : x = 0 := by
  by_contra hx
  have hx' : Valued.v x ≠ 0 := by simpa using hx
  obtain ⟨k, hk⟩ : ∃ k, Valued.v x = exp k := ⟨_, (exp_log hx').symm⟩
  have := h ((-k).toNat + 1)
  rw [VDeep, hk, exp_le_exp] at this
  push_cast at this; omega

/-! ## Integers -/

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

theorem vdeep_natCast (m : ℕ) : VDeep v 0 (m : Kv v) := by simpa using vdeep_intCast (v := v) m

theorem vdeep_intCast_iff (z : ℤ) (n : ℕ) : VDeep v n (z : Kv v) ↔ (v.prime : ℤ) ^ n ∣ z := by
  rw [VDeep, valued_intCast, HeightOneSpectrum.intValuation_le_pow_iff_mem, asIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have := map_dvd_iff Rat.ringOfIntegersEquiv (a := (v.prime : 𝓞 ℚ) ^ n) (b := (z : 𝓞 ℚ))
  simpa using this.symm

theorem vdeep_natCast_iff (m n : ℕ) : VDeep v n (m : Kv v) ↔ v.prime ^ n ∣ m := by
  have := vdeep_intCast_iff (v := v) m n
  rw [Int.cast_natCast] at this
  rw [this]; exact_mod_cast Iff.rfl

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

theorem vdeep_mul_of_eq {n k : ℤ} {c x : Kv v} (hc : Valued.v c = exp (-k)) :
    VDeep v (k + n) (c * x) ↔ VDeep v n x := by
  rw [VDeep, VDeep, map_mul, hc, neg_add, exp_add,
    mul_le_mul_iff_right₀ (zero_lt_iff.2 exp_ne_zero)]

theorem vdeep_inv {c : Kv v} (hc : Valued.v c = 1) : VDeep v 0 c⁻¹ := by
  rw [vdeep_zero_iff, map_inv₀, hc, inv_one]

theorem valued_eq_one {x : Kv v} (h0 : VDeep v 0 x) (h1 : ¬ VDeep v 1 x) : Valued.v x = 1 :=
  le_antisymm (vdeep_zero_iff.1 h0) (not_lt.1 (mt vdeep_one_iff.2 h1))

theorem not_vdeep_one {x : Kv v} (h : Valued.v x = 1) : ¬ VDeep v 1 x := by
  rw [vdeep_one_iff, h]; exact lt_irrefl _

theorem exists_valued_eq {x : Kv v} (hx : x ≠ 0) : ∃ k : ℤ, Valued.v x = exp (-k) :=
  ⟨-log (Valued.v x), by rw [neg_neg, exp_log (by simpa using hx)]⟩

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

theorem exists_int_near {x : Kv v} (hx : VDeep v 0 x) (n : ℕ) :
    ∃ z : ℤ, VDeep v n (x - z) := by
  obtain ⟨r, hr⟩ := v.exists_valued_sub_le (K := ℚ) ⟨x, mem_Zv.2 hx⟩ n
  obtain ⟨z, rfl⟩ := exists_int_eq r
  exact ⟨z, by simpa [VDeep] using hr⟩

theorem exists_rat_near (x : Kv v) (n : ℤ) : ∃ q : ℚ, VDeep v n (x - q) := by
  obtain ⟨k, hk⟩ := exists_vdeep x
  have hk' : VDeep v 0 ((v.prime : Kv v) ^ (k : ℤ) * x) := by
    simpa using (vdeep_zpow_mul (m := k) (n := -k)).2 hk
  obtain ⟨z, hz⟩ := exists_int_near hk' (n + k).toNat
  refine ⟨z / (v.prime : ℚ) ^ k, ?_⟩
  rw [← vdeep_zpow_mul (m := k)]
  have hp : (v.prime : Kv v) ^ k ≠ 0 := pow_ne_zero _ prime_ne_zero'
  have : (v.prime : Kv v) ^ (k : ℤ) * (x - ((z / (v.prime : ℚ) ^ k : ℚ) : Kv v)) =
      (v.prime : Kv v) ^ (k : ℤ) * x - z := by
    push_cast; rw [zpow_natCast, mul_sub, mul_div_cancel₀ _ hp]
  rw [this]
  exact VDeep.mono hz (by omega)

theorem VDeep.mul' {x y : Kv v} (hx : VDeep v 0 x) (hy : VDeep v 0 y) : VDeep v 0 (x * y) :=
  VDeep.mul0 hx hy

theorem VDeep.mul0' {n : ℤ} {x y : Kv v} (hx : VDeep v n x) (hy : VDeep v 0 y) :
    VDeep v n (x * y) := by simpa using VDeep.mul hx hy

theorem VDeep.pow {x : Kv v} (hx : VDeep v 0 x) (n : ℕ) : VDeep v 0 (x ^ n) := by
  induction n with
  | zero => simp [VDeep]
  | succ n ih => rw [pow_succ]; exact VDeep.mul' ih hx

theorem vdeep_one : VDeep v 0 (1 : Kv v) := by simp [VDeep]

theorem vdeep_ofNat (n : ℕ) [n.AtLeastTwo] : VDeep v 0 (OfNat.ofNat n : Kv v) := vdeep_natCast n

theorem exists_vdeep_all {ι : Type} [Finite ι] (f : ι → Kv v) : ∃ n : ℕ, ∀ i, VDeep v (-n) (f i) := by
  have := Fintype.ofFinite ι
  choose n hn using fun i ↦ exists_vdeep (f i)
  exact ⟨Finset.univ.sup n, fun i ↦ VDeep.mono (hn i)
    (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (Finset.mem_univ i))))⟩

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

/-- A rational is integral at almost every place. -/
theorem finite_not_vdeep (q : ℚ) : {v : Place | ¬ VDeep v 0 (q : Kv v)}.Finite := by
  refine (finite_dvd q.den_nz).subset fun v hv ↦ ?_
  by_contra h
  apply hv
  have : (q : Kv v) = q.num * (q.den : Kv v)⁻¹ := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast; rfl
  rw [this]
  exact VDeep.mul' (vdeep_intCast _) (vdeep_inv (valued_natCast_of_not_dvd h))

theorem finite_not_unit {q : ℚ} (hq : q ≠ 0) : {v : Place | Valued.v (q : Kv v) ≠ 1}.Finite := by
  refine ((finite_not_vdeep q).union (finite_not_vdeep q⁻¹)).subset fun v hv ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, vdeep_zero_iff, Rat.cast_inv,
    map_inv₀] at h
  apply hv
  refine le_antisymm h.1 ?_
  have : Valued.v (q : Kv v) ≠ 0 := by simpa using hq
  exact (inv_le_one₀ (zero_lt_iff.2 this)).1 h.2

/-! ## Hensel's lemma for cubics -/

theorem isUnit_Zv {x : Zv v} : IsUnit x ↔ Valued.v (x : Kv v) = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one

theorem mem_maxIdeal_Zv {x : Zv v} :
    x ∈ IsLocalRing.maximalIdeal (Zv v) ↔ VDeep v 1 (x : Kv v) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_Zv, vdeep_one_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne x.2 h, fun h ↦ h.ne⟩

theorem hensel_aux {R K : Type} [CommRing R] [CommRing K] (ι : R →+* K) {J : Ideal R}
    [HenselianRing R J] (a b c d r : R)
    (h1 : ∀ t : R, ι t = ι a * ι r ^ 3 + ι b * ι r ^ 2 + ι c * ι r + ι d → t ∈ J)
    (h2 : ∀ t : R, ι t = 3 * ι a * ι r ^ 2 + 2 * ι b * ι r + ι c → IsUnit t) :
    ∃ s : R, ι a * ι s ^ 3 + ι b * ι s ^ 2 + ι c * ι s + ι d = 0 ∧ ∃ t ∈ J, ι t = ι s - ι r := by
  let f : R[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  have hf : ∀ t : R, ι (f.eval t) = ι a * ι t ^ 3 + ι b * ι t ^ 2 + ι c * ι t + ι d := by
    intro t; simp [f]
  have hf' : ι (f.derivative.eval r) = 3 * ι a * ι r ^ 2 + 2 * ι b * ι r + ι c := by
    have : f.derivative.eval r = 3 * a * r ^ 2 + 2 * b * r + c := by simp [f]; ring
    rw [this]; simp [map_ofNat]
  obtain ⟨s, hs, hs'⟩ := Polynomial.exists_isRoot_sub_mem (J := J) f (a₀ := r)
    (h1 _ (hf r)) ((h2 _ hf').map _)
  exact ⟨s, by rw [← hf, hs.eq_zero, map_zero], _, hs', map_sub _ _ _⟩

theorem hensel_aux2 {K : Type} [Field K] [Algebra (𝓞 ℚ) K] [IsFractionRing (𝓞 ℚ) K]
    (v : Place) (a b c d r : v.adicCompletionIntegers K)
    (h1 : Valued.v ((a : v.adicCompletion K) * (r : v.adicCompletion K) ^ 3 +
      (b : v.adicCompletion K) * (r : v.adicCompletion K) ^ 2 +
      (c : v.adicCompletion K) * r + d) < 1)
    (h2 : Valued.v (3 * (a : v.adicCompletion K) * (r : v.adicCompletion K) ^ 2 +
      2 * (b : v.adicCompletion K) * r + c) = 1) :
    ∃ s : v.adicCompletion K, (a : v.adicCompletion K) * s ^ 3 + (b : v.adicCompletion K) * s ^ 2 +
      (c : v.adicCompletion K) * s + d = 0 ∧ Valued.v (s - r) < 1 := by
  obtain ⟨s, hs, t, ht, ht'⟩ := hensel_aux (v.adicCompletionIntegers K).subtype
    (J := IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) a b c d r
    (fun t ht ↦ (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation
      (v.adicCompletion K) ℤᵐ⁰))).2 (lt_of_eq_of_lt (congrArg _ ht) h1))
    (fun t ht ↦ HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.2
      ((congrArg _ ht).trans h2))
  exact ⟨s, hs, lt_of_eq_of_lt (congrArg _ ht'.symm) ((Valuation.mem_maximalIdeal_iff
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))).1 ht)⟩

/-- Hensel's lemma for a cubic: a simple approximate root lifts to a root. -/
theorem hensel_cubic {a b c d r : Kv v} (ha : VDeep v 0 a) (hb : VDeep v 0 b)
    (hc : VDeep v 0 c) (hd : VDeep v 0 d) (hr : VDeep v 0 r)
    (h1 : VDeep v 1 (a * r ^ 3 + b * r ^ 2 + c * r + d))
    (h2 : Valued.v (3 * a * r ^ 2 + 2 * b * r + c) = 1) :
    ∃ s : Kv v, a * s ^ 3 + b * s ^ 2 + c * s + d = 0 ∧ VDeep v 1 (s - r) := by
  obtain ⟨s, hs, hs'⟩ := hensel_aux2 v ⟨a, mem_Zv.2 ha⟩ ⟨b, mem_Zv.2 hb⟩ ⟨c, mem_Zv.2 hc⟩
    ⟨d, mem_Zv.2 hd⟩ ⟨r, mem_Zv.2 hr⟩ (vdeep_one_iff.1 h1) h2
  exact ⟨s, hs, vdeep_one_iff.2 hs'⟩

end

end CubicKernel.Arith
