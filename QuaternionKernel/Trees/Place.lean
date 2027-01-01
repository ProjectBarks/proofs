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

public import QuaternionKernel.Trees.Gauge

/-!
# The valuation of the completion of a number field at a finite place

`DVal` for `v.adicCompletion k`, with residue field of cardinality `Nm v`.
-/

@[expose] public section

namespace QuaternionKernel.Trees

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

noncomputable section

variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))

/-- The inclusion of `k` into its completion at `v`. -/
abbrev emb : k →+* v.adicCompletion k := algebraMap k (v.adicCompletion k)

theorem valued_emb (x : k) : Valued.v (emb v x) = v.valuation k x :=
  valuedAdicCompletion_eq_valuation' v x

theorem valued_emb_int (r : 𝓞 k) : Valued.v (emb v (r : k)) = v.intValuation r := by
  rw [valued_emb, valuation_of_algebraMap]

/-- `k` is dense in its completion. -/
theorem exists_emb_close (x : v.adicCompletion k) (n : ℤ) :
    ∃ r : k, Valued.v (emb v r - x) ≤ WithZero.exp n := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  set c : v.adicCompletion k := emb v (π ^ (-n)) with hc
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
  have hr' : Valued.v (c⁻¹ * (emb v r - x)) ≤ 1 := hr
  rw [map_mul, map_inv₀, hcv] at hr'
  calc Valued.v (emb v r - x)
      = WithZero.exp n * ((WithZero.exp n)⁻¹ * Valued.v (emb v r - x)) := by
        rw [mul_inv_cancel_left₀ WithZero.exp_ne_zero]
    _ ≤ WithZero.exp n * 1 := mul_le_mul' le_rfl hr'
    _ = _ := mul_one _

/-- Integers of `k` approximate the integers of the completion. -/
theorem exists_int_close {x : v.adicCompletion k} (hx : Valued.v x ≤ 1) (n : ℤ) :
    ∃ a : 𝓞 k, Valued.v (emb v (a : k) - x) ≤ WithZero.exp n := by
  obtain ⟨r, hr⟩ := exists_emb_close v x (min n 0)
  have hr1 : v.valuation k r ≤ 1 := by
    rw [← valued_emb, ← sub_add_cancel (emb v r) x]
    exact Valuation.map_add_le _ (hr.trans (WithZero.exp_le_one_iff.2 (min_le_right _ _))) hx
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hr1
    (Units.mk0 (WithZero.exp n) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  have ha' : Valued.v (emb v (a : k) - emb v r) ≤ WithZero.exp n := by
    rw [← map_sub, valued_emb]; exact ha.le
  rw [← sub_add_sub_cancel _ (emb v r)]
  exact Valuation.map_add_le _ ha' (hr.trans (WithZero.exp_le_exp.2 (min_le_left _ _)))

/-- The integers of the completion. -/
abbrev LocInt := (Valued.v (R := v.adicCompletion k)).valuationSubring

/-- The map from `𝓞 k` to the residue field of the completion. -/
def resMap : 𝓞 k →+* IsLocalRing.ResidueField (LocInt v) :=
  (IsLocalRing.residue _).comp
    (((emb v).comp (algebraMap (𝓞 k) k)).codRestrict (LocInt v) fun r => by
      change Valued.v (emb v (r : k)) ≤ 1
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

/-- The residue field of the completion is `𝓞 k ⧸ v`. -/
def resEquiv : (𝓞 k ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (LocInt v) :=
  (Ideal.quotEquivOfEq (ker_resMap v).symm).trans
    (RingHom.quotientKerEquivOfSurjective (resMap_surjective v))

theorem finite_quot : Finite (𝓞 k ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- A global uniformizer at `v`. -/
def unifInt : 𝓞 k := v.intValuation_exists_uniformizer.choose

theorem intValuation_unifInt : v.intValuation (unifInt v) = WithZero.exp (-1 : ℤ) :=
  v.intValuation_exists_uniformizer.choose_spec

instance dval : DVal (v.adicCompletion k) where
  val := Valued.v
  unif := emb v (unifInt v)
  val_unif := by rw [valued_emb_int, intValuation_unifInt]
  finite_res := have := finite_quot v; Finite.of_equiv _ (resEquiv v).toEquiv

theorem val_completion (x : v.adicCompletion k) : val x = Valued.v x := rfl

theorem qcard_eq : qcard (v.adicCompletion k) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (resEquiv v).toEquiv).symm

/-- The additive valuation `ord_v` on `k` (junk value `0` at `0`). -/
def ordv (x : k) : ℤ := -WithZero.log (v.valuation k x)

theorem ex_emb (x : k) : ex (emb v x) = -ordv v x := by
  rw [ex, val_completion, valued_emb, ordv, neg_neg]

theorem ordv_int {r : 𝓞 k} (hr : r ≠ 0) :
    ordv v (r : k) = multiplicity v.asIdeal (Ideal.span {r}) := by
  rw [ordv, valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hr,
    WithZero.log_exp, neg_neg]

end

end QuaternionKernel.Trees
