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

public import FunctionFieldKernel.Trees.Gauge
public import FunctionFieldKernel.Defs.InfNorm

/-! # The valuations of the completions

`DVal` for `k_v` and for `k_∞`, with residue fields of the expected sizes. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace TreeSystem

open KernelCore KernelCore.Trees IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

noncomputable section

variable {k : Type} [Field k] [FFld k] (v : HeightOneSpectrum (OInt k))

/-- The inclusion of `k` into its completion at `v`. -/
abbrev embv : k →+* v.adicCompletion k := algebraMap k (v.adicCompletion k)

theorem valued_emb (x : k) : Valued.v (embv v x) = v.valuation k x :=
  valuedAdicCompletion_eq_valuation' v x

theorem valued_emb_int (r : OInt k) : Valued.v (embv v (r : k)) = v.intValuation r := by
  rw [valued_emb, valuation_of_algebraMap]

/-- `k` is dense in its completion. -/
theorem exists_emb_close (x : v.adicCompletion k) (n : ℤ) :
    ∃ r : k, Valued.v (embv v r - x) ≤ WithZero.exp n := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  set c : v.adicCompletion k := embv v (π ^ (-n)) with hc
  have hcv : Valued.v c = WithZero.exp n := by
    rw [hc, valued_emb, map_zpow₀, hπ, ← WithZero.exp_zsmul]; simp
  have hc0 : c ≠ 0 := by
    intro h; rw [h, map_zero] at hcv; exact WithZero.exp_ne_zero hcv.symm
  let f : v.adicCompletion k → v.adicCompletion k := fun y => c⁻¹ * (y - x)
  have hf : Continuous f := continuous_const.mul (continuous_id.sub continuous_const)
  have hU : f ⁻¹' ((Valued.v (R := v.adicCompletion k)).integer : Set _) ∈ nhds x :=
    hf.continuousAt.preimage_mem_nhds ((Valued.isOpen_integer _).mem_nhds (by
      simp only [f, sub_self, mul_zero]; exact zero_mem _))
  obtain ⟨r, hr⟩ := (denseRange_algebraMap k v).mem_nhds hU
  refine ⟨r, ?_⟩
  have hr' : Valued.v (c⁻¹ * (embv v r - x)) ≤ 1 := hr
  rw [map_mul, map_inv₀, hcv] at hr'
  calc Valued.v (embv v r - x)
      = WithZero.exp n * ((WithZero.exp n)⁻¹ * Valued.v (embv v r - x)) := by
        rw [mul_inv_cancel_left₀ WithZero.exp_ne_zero]
    _ ≤ WithZero.exp n * 1 := mul_le_mul' le_rfl hr'
    _ = _ := mul_one _

/-- Integers of `k` approximate the integers of the completion. -/
theorem exists_int_close {x : v.adicCompletion k} (hx : Valued.v x ≤ 1) (n : ℤ) :
    ∃ a : OInt k, Valued.v (embv v (a : k) - x) ≤ WithZero.exp n := by
  obtain ⟨r, hr⟩ := exists_emb_close v x (min n 0)
  have hr1 : v.valuation k r ≤ 1 := by
    rw [← valued_emb, ← sub_add_cancel (embv v r) x]
    exact Valuation.map_add_le _ (hr.trans (WithZero.exp_le_one_iff.2 (min_le_right _ _))) hx
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hr1
    (Units.mk0 (WithZero.exp n) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  have ha' : Valued.v (embv v (a : k) - embv v r) ≤ WithZero.exp n := by
    rw [← map_sub, valued_emb]; exact ha.le
  rw [← sub_add_sub_cancel _ (embv v r)]
  exact Valuation.map_add_le _ ha' (hr.trans (WithZero.exp_le_exp.2 (min_le_left _ _)))

/-- The integers of the completion. -/
abbrev LocInt := (Valued.v (R := v.adicCompletion k)).valuationSubring

/-- The map from `OInt k` to the residue field of the completion. -/
def resMap : OInt k →+* IsLocalRing.ResidueField (LocInt v) :=
  (IsLocalRing.residue _).comp
    (((embv v).comp (algebraMap (OInt k) k)).codRestrict (LocInt v) fun r => by
      change Valued.v (embv v (r : k)) ≤ 1
      rw [valued_emb_int]; exact v.intValuation_le_one r)

theorem ker_resMap : RingHom.ker (resMap v) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, resMap, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff, ← v.intValuation_lt_one_iff_mem, ← valued_emb_int]
  rfl

theorem resMap_surjective : Function.Surjective (resMap v) := by
  intro s
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective s
  obtain ⟨a, ha⟩ := exists_int_close v (x := x) x.2 (-1)
  refine ⟨a, ?_⟩
  rw [resMap, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  exact lt_of_le_of_lt ha (WithZero.exp_lt_one_iff.2 (by omega))

/-- The residue field of the completion is `OInt k ⧸ v`. -/
def resEquiv : (OInt k ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (LocInt v) :=
  (Ideal.quotEquivOfEq (ker_resMap v).symm).trans
    (RingHom.quotientKerEquivOfSurjective (resMap_surjective v))

theorem finite_quot : Finite (OInt k ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- A global uniformizer at `v`. -/
def unifInt : OInt k := v.intValuation_exists_uniformizer.choose

theorem intValuation_unifInt : v.intValuation (unifInt v) = WithZero.exp (-1 : ℤ) :=
  v.intValuation_exists_uniformizer.choose_spec

instance dval : DVal (v.adicCompletion k) where
  val := Valued.v
  unif := embv v (unifInt v)
  val_unif := by rw [valued_emb_int, intValuation_unifInt]
  finite_res := have := finite_quot v; Finite.of_equiv _ (resEquiv v).toEquiv

theorem val_completion (x : v.adicCompletion k) : val x = Valued.v x := rfl

theorem qres_eq : qres (v.adicCompletion k) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (resEquiv v).toEquiv).symm

theorem ex_embv (x : k) : ex (embv v x) = WithZero.log (v.valuation k x) := by
  rw [ex, val_completion, valued_emb]

/-! ### The place at infinity -/

section Inf

open Polynomial
open scoped WithZero

variable [RatF k]

variable (k) in
/-- `F[T] → k`. -/
def pk : (Fq k)[X] →+* k := (algebraMap (OInt k) k).comp (RatF.poly (k := k)).toRingHom

theorem vinf_pk {f : (Fq k)[X]} (hf : f ≠ 0) :
    vinf k (pk k f) = WithZero.exp (f.natDegree : ℤ) :=
  vinf_ofPoly hf

theorem vinf_C_le (c : Fq k) : vinf k (pk k (C c)) ≤ 1 := by
  by_cases h : c = 0
  · rw [h, map_zero, map_zero, map_zero]; exact zero_le
  · rw [vinf_pk (C_ne_zero.2 h), natDegree_C]; simp

theorem exists_frac (y : k) : ∃ a b : (Fq k)[X], b ≠ 0 ∧ y = pk k a / pk k b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := OInt k) y
  refine ⟨toPoly a, toPoly b, toPoly_eq_zero.not.2 (nonZeroDivisors.ne_zero hb), ?_⟩
  change _ = algebraMap (OInt k) k (ofPoly (toPoly a)) / algebraMap (OInt k) k (ofPoly (toPoly b))
  rw [ofPoly_toPoly, ofPoly_toPoly]

/-- An element of `k` integral at `∞` is congruent to a constant. -/
theorem exists_C_near {y : k} (hy : vinf k y ≤ 1) :
    ∃ c : Fq k, vinf k (pk k (C c) - y) < 1 := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac y
  have hb' : pk k b ≠ 0 := fun h => WithZero.exp_ne_zero (by rw [← vinf_pk (k := k) hb, h, map_zero])
  have hlt : vinf k (pk k (a / b) - pk k a / pk k b) < 1 := by
    have e : pk k (a / b) - pk k a / pk k b = -(pk k (a % b)) / pk k b := by
      rw [eq_div_iff hb', sub_mul, div_mul_cancel₀ _ hb', ← map_mul, ← map_sub, ← map_neg]
      congr 1
      linear_combination EuclideanDomain.mod_add_div a b
    rw [e, map_div₀, Valuation.map_neg, vinf_pk hb, div_lt_one₀ WithZero.exp_pos]
    by_cases h0 : a % b = 0
    · rw [h0, map_zero, map_zero]; exact WithZero.exp_pos
    · rw [vinf_pk h0, WithZero.exp_lt_exp]
      exact_mod_cast natDegree_lt_natDegree h0 (degree_mod_lt a hb)
  have hr : vinf k (pk k (a / b)) ≤ 1 := by
    rw [← sub_add_cancel (pk k (a / b)) (pk k a / pk k b)]
    exact Valuation.map_add_le _ hlt.le hy
  have hd : (a / b).natDegree = 0 := by
    by_cases h0 : a / b = 0
    · rw [h0, natDegree_zero]
    · rw [vinf_pk h0, WithZero.exp_le_one_iff] at hr; omega
  refine ⟨(a / b).coeff 0, ?_⟩
  rwa [← eq_C_of_natDegree_eq_zero hd]

variable (k) in
/-- The integers of `k_∞`. -/
abbrev InfInt := (Valued.v (R := Kinf k)).valuationSubring

variable (k) in
/-- The map from the constants to the residue field of `k_∞`. -/
def resInf : Fq k →+* IsLocalRing.ResidueField (InfInt k) :=
  (IsLocalRing.residue _).comp
    ((((toInf k).comp (pk k)).comp C).codRestrict (InfInt k) fun c => by
      change (Valued.v (toInf k (pk k (C c))) : ℤᵐ⁰) ≤ 1
      rw [valued_toInf]; exact vinf_C_le c)

theorem resInf_bijective : Function.Bijective (resInf k) := by
  refine ⟨(resInf k).injective, fun s => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective s
  obtain ⟨y, hy⟩ := exists_near_inf (x : Kinf k) one_pos
  rw [Valued.toNormedField.norm_lt_one_iff] at hy
  have hy1 : vinf k y ≤ 1 := by
    rw [← valued_toInf, ← sub_add_cancel (toInf k y) (x : Kinf k)]
    exact Valuation.map_add_le _ hy.le x.2
  obtain ⟨c, hc⟩ := exists_C_near hy1
  refine ⟨c, ?_⟩
  rw [resInf, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  change (Valued.v (toInf k (pk k (C c)) - x) : ℤᵐ⁰) < 1
  rw [← valued_toInf, map_sub] at hc
  rw [← sub_add_sub_cancel _ (toInf k y)]
  exact Valuation.map_add_lt _ hc hy

instance dvalInf : DVal (Kinf k) where
  val := Valued.v
  unif := toInf k (tvar k)⁻¹
  val_unif := by rw [valued_toInf, map_inv₀, vinf_tvar, WithZero.exp_neg]
  finite_res := Finite.of_surjective _ (resInf_bijective (k := k)).2

theorem qres_inf : qres (Kinf k) = qcard k :=
  (Nat.card_congr (Equiv.ofBijective _ (resInf_bijective (k := k)))).symm

theorem ex_toInf (x : k) : ex (toInf k x) = -ordInf x := by
  rw [ex, ordInf, neg_neg]; exact congrArg WithZero.log (valued_toInf x)

end Inf

end

end TreeSystem
