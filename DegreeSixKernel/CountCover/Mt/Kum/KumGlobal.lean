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
public import DegreeSixKernel.CountCover.Mt.Kum.KumLocal
public import DegreeSixKernel.CountCover.Mt.Ray.Supp
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
set_option autoImplicit false
set_option linter.all false

/-! Global reciprocity for a Kummer extension of prime degree. -/

set_option linter.unusedSectionVars false

namespace CountCover.Mt.Kum

open NumberField IsDedekindDomain TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

noncomputable section

variable (k : Type) [Field k] [NumberField k] (L : Type) [Field L] [NumberField L]
  [_root_.Algebra k L] [IsAbelianGalois k L]

/-- The Artin map on ideles. -/
def psi : IdeleGroup (𝓞 k) k →* Group.Abelianization Gal(L/k) where
  toFun x := (globalArtinMap k L IsSepClosed.lift
    (.ofMul (x : IdeleClassGroup (𝓞 k) k))).toMul
  map_one' := by simp
  map_mul' x y := by simp

variable {k L}

theorem psi_loc (v : Place k) (x : (Kv v)ˣ) :
    psi k L (IdeleGroup.ofAdicCompletion (𝓞 k) k v x) = localArtinAt k L v x := by
  change (globalArtinMap k L IsSepClosed.lift _).toMul = _
  rw [globalArtinMap_local]; rfl

theorem psi_inf (v : InfinitePlace k) (x : v.Completionˣ) :
    psi k L (IdeleGroup.ofCompletion (𝓞 k) k v x) = infiniteLocalArtinAt k L v x := by
  change (globalArtinMap k L IsSepClosed.lift _).toMul = _
  rw [globalArtinMap_infiniteLocal]; rfl

open scoped IsMulCommutative in
theorem card_ab : Nat.card (Group.Abelianization Gal(L/k)) = Module.finrank k L :=
  (Nat.card_congr (Group.Abelianization.equivOfComm (H := Gal(L/k))).toEquiv).symm.trans
    (IsGalois.card_aut_eq_finrank k L)

theorem exists_of_psi_eq_one {x : IdeleGroup (𝓞 k) k} (h : psi k L x = 1) :
    ∃ (b : kˣ) (J : IdeleGroup (𝓞 L) L),
      IdeleGroup.unitEmbedding (𝓞 k) k b * ideleNormMap k L J = x := by
  have h' : globalArtinMap k L IsSepClosed.lift
      (.ofMul (x : IdeleClassGroup (𝓞 k) k)) = 0 := h
  obtain ⟨c, hc⟩ := (globalArtinMap_eq_zero_iff k L _ _).mp h'
  induction c using QuotientGroup.induction_on with
  | H J =>
    have hc' : ((ideleNormMap k L J : IdeleGroup (𝓞 k) k) : IdeleClassGroup (𝓞 k) k) = x := by
      rw [← ideleClassNormMap_mk]; exact hc
    obtain ⟨b, hb⟩ := QuotientGroup.eq.mp hc'
    exact ⟨b, J, by rw [hb, mul_comm, mul_inv_cancel_left]⟩

theorem artin_norm (v : Place k) (J : IdeleGroup (𝓞 L) L) :
    localArtinAt k L v (v.ideleFiniteCoord (ideleNormMap k L J)) = 1 := by
  rw [ideleFiniteCoord_ideleNormMap]
  refine finprod_induction (fun y => localArtinAt k L v y = 1) (map_one _)
    (fun x y hx hy => by rw [map_mul, hx, hy, one_mul]) fun w => ?_
  have := w.2
  exact normGroup_le_ker_localArtinAt v w.1 (normUnits_mem_normGroup _ _ _)

theorem lg_of_mem {v : Place k} {m : ℕ} {u : (Kv v)ˣ} (h : u ∈ unitFiltration (Kv v) m) :
    (lg v u).toAdd = 0 :=
  (lg_eq_zero_iff v u).mpr ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).mp h).1

/-- An idele in the kernel of the Artin map is, up to a norm that is deep on `T`, a
principal idele. -/
theorem exists_global {x : IdeleGroup (𝓞 k) k} (h : psi k L x = 1) (B : Finset (Place ℚ))
    (T : Finset (Place k)) (m : ℕ) :
    ∃ (b : kˣ) (J : IdeleGroup (𝓞 L) L),
      IdeleGroup.unitEmbedding (𝓞 k) k b * ideleNormMap k L J = x ∧
      (∀ v ∈ T, v.ideleFiniteCoord (ideleNormMap k L J) ∈ unitFiltration (Kv v) m) ∧
      ∀ v, v ∉ T → v ∉ Ray.good B →
        (lg v (v.ideleFiniteCoord (ideleNormMap k L J))).toAdd = 0 := by
  obtain ⟨b, J, rfl⟩ := exists_of_psi_eq_one h
  have hS := HeightOneSpectrum.primesAbove_finite (𝓞 k) (𝓞 L) T.finite_toSet
  obtain ⟨c, hc, hc'⟩ := Ray.exists_idele_approx B hS.toFinset (Module.finrank k L * m + 1) J
  refine ⟨b * (TauCeti.Algebra.normUnits k c)⁻¹, IdeleGroup.unitEmbedding (𝓞 L) L c * J, ?_,
    fun v hv => ?_, fun v hv hg => ?_⟩
  · rw [map_mul, map_mul, map_inv, ideleNormMap_unitEmbedding, mul_assoc, inv_mul_cancel_left]
  · rw [ideleFiniteCoord_ideleNormMap]
    refine finprod_induction (· ∈ unitFiltration (Kv v) m) (one_mem _)
      (fun x y hx hy => mul_mem hx hy) ?_
    rintro ⟨w, hw⟩
    have hmem : w ∈ hS.toFinset := by
      rw [Set.Finite.mem_toFinset, HeightOneSpectrum.mem_primesAbove_iff,
        HeightOneSpectrum.under_eq_iff_liesOver.mpr hw]
      exact hv
    have hcw : w.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 L) L c * J) ∈
        unitFiltration (Kv w) (Module.finrank k L * m) := by
      have h := hc w hmem
      refine (HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff w).mpr ⟨?_,
        h.trans (WithZero.exp_le_exp.mpr (by omega))⟩
      have hlt : Valued.v (((w.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 L) L c * J) :
          (Kv w)ˣ) : Kv w) - 1) < 1 :=
        h.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
      simpa using Valuation.map_one_add_of_lt _ hlt
    refine normUnits_mem_unitFiltration_of_mem (w.adicCompletion L)
      (unitFiltration_antitone (Nat.mul_le_mul_right m ?_) hcw)
    refine (Nat.le_of_dvd ?_ (Dvd.intro _ (ramificationIndex_mul_inertiaDegree (Kv v)
      (w.adicCompletion L)))).trans ?_
    · exact Module.finrank_pos
    · rw [← IsGalois.card_aut_eq_finrank k L,
        ← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w]
      exact Subgroup.card_le_card_group _
  · rw [ideleFiniteCoord_ideleNormMap]
    refine finprod_induction (fun y => (lg v y).toAdd = 0) (by simp)
      (fun x y hx hy => by rw [map_mul, toAdd_mul, hx, hy, add_zero]) ?_
    rintro ⟨w, hw⟩
    obtain rfl : w.under (𝓞 k) = v := HeightOneSpectrum.under_eq_iff_liesOver.mpr hw
    have hmem : w ∉ hS.toFinset := fun h => hv ((HeightOneSpectrum.mem_primesAbove_iff _ _ _ _).1
      (hS.mem_toFinset.1 h))
    have hgw : w ∉ Ray.good B := fun ⟨h1, h2, h3⟩ => by
      have hu : w.under (𝓞 ℚ) = (w.under (𝓞 k)).under (𝓞 ℚ) :=
        HeightOneSpectrum.ext (Ideal.under_under _).symm
      rw [hu] at h2 h3
      rw [← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 k)).asIdeal w.asIdeal] at h1
      rw [((Nat.Prime.pow_eq_iff h1).1 rfl).2, pow_one] at h1
      exact hg ⟨h1, fun h => h2 (NumberField.Chebotarev.ramifiedPrimes_subset_ramifiedPrimes
        (M := L) h), h3⟩
    have h0 := hc' w hmem hgw
    refine lg_of_mem (m := 0) (normUnits_mem_unitFiltration_of_mem (w.adicCompletion L)
      ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff w).mpr ⟨h0, ?_⟩))
    rw [mul_zero, Nat.cast_zero, neg_zero, WithZero.exp_zero]
    exact Valuation.map_sub_le _ h0.le (map_one _).le

/-- The Kummer pair, for a given extension. -/
theorem pair_of_ext {q : ℕ} (hq : q.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ q)
    (hL : Module.finrank k L = q) {a : kˣ} {s : L} (hs : s ^ q = algebraMap k L a)
    (p : Place k) (r : Place k ⊕ InfinitePlace k) (V : Finset (Place k)) (n : ℕ)
    (B : Finset (Place ℚ))
    (hp : ¬ (q : ℤ) ∣ ordv p (a : k)) (hpV : p ∉ V)
    (hr : match r with
        | .inl r => r ≠ p ∧ r ∉ V ∧ ¬ (q : ℤ) ∣ ordv r (a : k)
        | .inr w => q = 2 ∧ w.IsReal ∧ (w.embedding (a : k)).re < 0) :
    ∃ b : k, b ≠ 0 ∧ (∀ v ∈ V, OrdGe v n (b - 1)) ∧
        p.valuation k b = 1 ∧ ¬ LocPow q p b ∧
        (∀ w : Place k, w ≠ p → r ≠ .inl w → w ∉ V → (q : 𝓞 k) ∉ w.asIdeal →
          (q : ℤ) ∣ ordv w b ∨ LocPow q w a) ∧
        (∀ w : Place k, w ≠ p → r ≠ .inl w → w ∉ V → (q : 𝓞 k) ∉ w.asIdeal →
          ¬ (q : ℤ) ∣ ordv w (a : k) → w.valuation k b = 1 ∧ LocPow q w b) ∧
        ∀ w : Place k, w ∉ Ray.good B → w.valuation k b = 1 := by
  classical
  -- the idele at the second place
  obtain ⟨y, hy, hyr, hyrw⟩ : ∃ y : IdeleGroup (𝓞 k) k, psi k L y ≠ 1 ∧
      (∀ w : Place k, r ≠ .inl w → w.ideleFiniteCoord y = 1) ∧
      ∀ w : Place k, (lg w (w.ideleFiniteCoord y)).toAdd = 0 := by
    rcases r with r | r
    · obtain ⟨u, hu0, hu⟩ := exists_nonnorm hq hL hs r hr.2.2
      refine ⟨IdeleGroup.ofAdicCompletion (𝓞 k) k r u, by rwa [psi_loc], fun w hw =>
        w.ideleFiniteCoord_ofAdicCompletion_of_ne (fun h => hw (by rw [h])) u, fun w => ?_⟩
      by_cases hw : w = r
      · subst hw; rwa [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
      · rw [w.ideleFiniteCoord_ofAdicCompletion_of_ne hw]; simp
    · obtain ⟨rfl, hreal, hneg⟩ := hr
      obtain ⟨u, hu⟩ := exists_nonnorm_real hs r hreal hneg
      exact ⟨IdeleGroup.ofCompletion (𝓞 k) k r u, by rwa [psi_inf], fun w _ =>
        w.ideleFiniteCoord_ofCompletion r u, fun w => by
          rw [w.ideleFiniteCoord_ofCompletion r u]; simp⟩
  obtain ⟨u, hu0, hu⟩ := exists_nonnorm hq hL hs p hp
  obtain ⟨i, hi⟩ := exists_cancel hq (card_ab.trans hL)
    (psi k L (IdeleGroup.ofAdicCompletion (𝓞 k) k p u)) hy
  rw [← map_pow, ← map_mul] at hi
  have hA := HeightOneSpectrum.finite_setOfPred_valuation_ne_one (R := 𝓞 k) a.ne_zero
  let T := insert p (V ∪ hA.toFinset)
  obtain ⟨b, J, hI, hJ, hJ'⟩ := exists_global hi B T n
  have hcoord : ∀ w : Place k, loc w b * w.ideleFiniteCoord (ideleNormMap k L J) =
      w.ideleFiniteCoord (IdeleGroup.ofAdicCompletion (𝓞 k) k p u) *
        w.ideleFiniteCoord y ^ i := by
    intro w
    rw [← map_pow, ← map_mul, ← hI, map_mul, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]
    rfl
  have hval : ∀ w : Place k, (lg w (loc w b)).toAdd = 0 → w.valuation k b = 1 := fun w h => by
    rwa [lg_eq_zero_iff, coe_loc, valued_alg] at h
  refine ⟨b, b.ne_zero, fun v hv => ?_, ?_, ?_, fun w hwp hwr _ hwt => ?_,
    fun w hwp hwr hwV hwt hwa => ?_, fun w hw => ?_⟩
  · have h := hcoord v
    rw [v.ideleFiniteCoord_ofAdicCompletion_of_ne (fun e => hpV (by rw [← e]; exact hv)),
      hyr v (by rintro rfl; exact hr.2.1 hv), one_pow, one_mul] at h
    have hT : v ∈ T := by simp [T, hv]
    have h1 : loc v b ∈ unitFiltration (Kv v) n := by
      rw [eq_inv_of_mul_eq_one_left h]
      exact inv_mem (hJ v hT)
    have h2 := ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).mp h1).2
    rwa [coe_loc, ← map_one (algebraMap k (Kv v)), ← map_sub, valued_alg] at h2
  · have h := congrArg (fun z => (lg p z).toAdd) (hcoord p)
    simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, lg_of_mem (hJ p (by simp [T])),
      HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self, hu0,
      hyr p (by rintro h; subst h; exact hr.1 rfl)] at h
    exact hval p (by simpa using h)
  · rw [locPow_iff q hq.ne_zero]
    rintro ⟨z, hz⟩
    have h := congrArg (localArtinAt k L p) (hcoord p)
    rw [map_mul, map_mul, map_pow, artin_norm, ← hz,
      HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self,
      hyr p (by rintro h; subst h; exact hr.1 rfl), map_one, one_pow, mul_one, mul_one] at h
    exact hu (h.symm.trans ((local_facts hq hL hs p hp).2.1 z))
  · have h := hcoord w
    rw [w.ideleFiniteCoord_ofAdicCompletion_of_ne hwp, hyr w hwr, one_pow, one_mul] at h
    rw [← dvd_neg, ← lg_loc, eq_inv_of_mul_eq_one_left h]
    by_cases hT : w ∈ T
    · left; rw [map_inv, toAdd_inv, lg_of_mem (hJ w hT)]; simp
    · have ha : w.valuation k a = 1 := by
        by_contra hne; exact hT (by simp [T, hne])
      refine or_iff_not_imp_right.mpr fun hna => dvd_of_norm hq hL hs w hwt ha hna ?_
      rw [map_inv, artin_norm, inv_one]
  · have hT : w ∈ T := by
      have : w.valuation k a ≠ 1 := fun e => hwa (by simp [ordv, e])
      simp [T, this]
    have h := hcoord w
    rw [w.ideleFiniteCoord_ofAdicCompletion_of_ne hwp, hyr w hwr, one_pow, one_mul] at h
    rw [locPow_iff q hq.ne_zero]
    have h0 : (lg w (loc w b)).toAdd = 0 := by
      rw [eq_inv_of_mul_eq_one_left h, map_inv, toAdd_inv, lg_of_mem (hJ w hT), neg_zero]
    refine ⟨hval w h0, pow_of_norm hq hζ hL hs w hwt hwa h0 ?_⟩
    rw [eq_inv_of_mul_eq_one_left h, map_inv, artin_norm, inv_one]
  · have h0 : (lg w (w.ideleFiniteCoord (ideleNormMap k L J))).toAdd = 0 := by
      by_cases hT : w ∈ T
      exacts [lg_of_mem (hJ w hT), hJ' w hT hw]
    have hp0 : (lg w (w.ideleFiniteCoord (IdeleGroup.ofAdicCompletion (𝓞 k) k p u))).toAdd = 0 := by
      by_cases hwp : w = p
      · subst hwp; rwa [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
      · rw [w.ideleFiniteCoord_ofAdicCompletion_of_ne hwp]; simp
    have h := congrArg (fun z => (lg w z).toAdd) (hcoord w)
    simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, h0, hp0, hyrw w, add_zero, smul_zero] at h
    exact hval w h

end

end CountCover.Mt.Kum
end
