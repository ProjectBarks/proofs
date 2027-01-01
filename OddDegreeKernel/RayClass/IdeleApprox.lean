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

public import OddDegreeKernel.RayClass.RayBound
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import all OddDegreeKernel.RayClass.RayBound
import all TauCeti.Algebra.Algebra.Subalgebra.Lattice
import all TauCeti.Algebra.BigOperators.Finprod
import all TauCeti.Data.Int.WithZero
import all TauCeti.GroupTheory.Finiteness
import all TauCeti.NumberTheory.LocalField.NormalizedValuation
import all TauCeti.NumberTheory.LocalField.Uniformizer
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import all TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.Subgroup
import all TauCeti.NumberTheory.NumberField.Global.Places.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Lattice
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
import all TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Away
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units
import all TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import all TauCeti.RingTheory.DedekindDomain.SelmerGroup
import all TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import all TauCeti.RingTheory.Henselian.Basic
import all TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng
import all TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace
import all TauCeti.Topology.Algebra.RestrictedProduct.Units

/-!
Almost strong approximation in `Lˣ`: if a set `W` of primes has upper Dirichlet density at
least `1/B`, then every `B!`-th power is approximated at any finite set of primes outside
`W` by a global element that is a unit at all other primes outside `W`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart.Ray

open NumberField IsDedekindDomain Filter TauCeti.GlobalNumberFields
open scoped Topology
open Classical

variable {L : Type} [Field L] [NumberField L]

/-- The modulus `∏_{v ∈ T} v^(m+1)` with all real places. -/
def md (T : Finset (Plc L)) (m : ℕ) : Modulus L where
  finitePart := ∏ v ∈ T, v.asIdeal ^ (m + 1)
  finitePart_ne_bot := by
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    exact fun v _ ↦ pow_ne_zero _ (by simpa using v.ne_bot)
  infinitePart := Finset.univ

variable {T : Finset (Plc L)} {m : ℕ}

theorem dvd_md {v : Plc L} : v.asIdeal ∣ (md T m).finitePart ↔ v ∈ T := by
  refine ⟨fun h => ?_, fun h => (dvd_pow_self _ m.succ_ne_zero).trans
    (Finset.dvd_prod_of_mem (fun v : Plc L => v.asIdeal ^ (m + 1)) h)⟩
  obtain ⟨w, hw, hd⟩ := (Prime.dvd_finsetProd_iff v.prime _).1 h
  rwa [HeightOneSpectrum.ext (associated_iff_eq.1 (v.irreducible.associated_of_dvd
    w.irreducible (v.prime.dvd_of_dvd_pow hd)))]

/-- The ray class of an idele. -/
def rc (𝔪 : Modulus L) : IdeleGroup (𝓞 L) L →* RayClassGroup 𝔪 :=
  (rayClassQuotient 𝔪).comp (QuotientGroup.mk' _)

/-- Ideles supported on `W`. -/
def supp (W : Set (Plc L)) : Subgroup (IdeleGroup (𝓞 L) L) where
  carrier := {y | (∀ v, v ∉ W → v.ideleFiniteCoord y = 1) ∧
    ∀ w : InfinitePlace L, w.ideleInfiniteCoord y = 1}
  one_mem' := ⟨fun v _ => map_one _, fun w => map_one _⟩
  mul_mem' hx hy := ⟨fun v hv => by rw [map_mul, hx.1 v hv, hy.1 v hv, one_mul],
    fun w => by rw [map_mul, hx.2 w, hy.2 w, one_mul]⟩
  inv_mem' hx := ⟨fun v hv => by rw [map_inv, hx.1 v hv, inv_one],
    fun w => by rw [map_inv, hx.2 w, inv_one]⟩

theorem mem_rayPrimes {W : Set (Plc L)} {v : Plc L} (hv : v ∈ W) (hT : v ∉ T) :
    v ∈ rayPrimes ((supp W).map (rc (md T m))) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion L)
  have hI : v.asIdeal ∈ integralIdealsPrimeTo (md T m) :=
    TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr fun h => hT (dvd_md.1 ((Modulus.mem_support_iff _ _).1 h)))
  refine ⟨hI, IdeleGroup.ofAdicCompletion (𝓞 L) L v π, ⟨fun w hw =>
    w.ideleFiniteCoord_ofAdicCompletion_of_ne (fun e => hw (e ▸ hv)) π,
    fun w => w.ideleInfiniteCoord_ofAdicCompletion v π⟩, ?_⟩
  rw [idealClass_apply]
  exact rayClassQuotient_ofAdicCompletion_of_isUniformizer hπ _
    (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom _ _)

/-- `W` has upper Dirichlet density at least `1/B`. -/
def UpperDense (B : ℕ) (W : Set (Plc L)) : Prop :=
  ∃ M : ℝ, ∃ᶠ s in 𝓝[>] (1 : ℝ), lam s / B - M ≤ zs W s

theorem index_supp_le {B : ℕ} (hB : 0 < B) {W : Set (Plc L)}
    (hW : UpperDense B W) (hWT : ∀ v ∈ W, v ∉ T) :
    ((supp W).map (rc (md T m))).index ≤ B := by
  by_contra hlt
  set H := (supp W).map (rc (md T m))
  obtain ⟨M, hM⟩ := exists_zs_rayPrimes_le H
  obtain ⟨M', hM'⟩ := hW
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hlt' : (B : ℝ) + 1 ≤ H.index := by exact_mod_cast not_le.1 hlt
  obtain ⟨s, h2, h1, h3, hs⟩ := (hM'.and_eventually (hM.and ((tendsto_lam.eventually_gt_atTop
    (max 0 (B * (M + H.index * M')))).and self_mem_nhdsWithin))).exists
  have hs : 1 < s := hs
  have h4 : zs W s ≤ zs (rayPrimes H) s := zs_mono (fun v hv => mem_rayPrimes hv (hWT v hv)) hs
  have h5 : (H.index : ℝ) * (lam s / B - M') ≤ lam s + M :=
    (mul_le_mul_of_nonneg_left (h2.trans h4) (Nat.cast_nonneg _)).trans h1
  have h6 : (H.index : ℝ) * lam s ≤ B * (lam s + M + H.index * M') := by
    have : (H.index : ℝ) * lam s / B ≤ lam s + M + H.index * M' := by
      rw [mul_div_assoc]; linarith
    rw [div_le_iff₀ hB'] at this; linarith
  have h7 : 0 < lam s := (le_max_left _ _).trans_lt h3
  have h8 : B * (M + H.index * M') < lam s := (le_max_right _ _).trans_lt h3
  nlinarith

theorem valued_alg (v : Plc L) (x : L) :
    Valued.v (algebraMap L (v.adicCompletion L) x) = v.valuation L x := by
  simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    _root_.Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

/-- The image of `α` in the completion at `v`. -/
def locU (v : Plc L) : Lˣ →* (v.adicCompletion L)ˣ :=
  Units.map (algebraMap L (v.adicCompletion L)).toMonoidHom

/-- A power of `α` is approximated on `T` by an element that is a unit outside `T ∪ W`. -/
theorem exists_approx_of_index' {N : ℕ} {W : Set (Plc L)} (hWT : ∀ v ∈ W, v ∉ T)
    (hN : ((supp W).map (rc (md T m))).index ∣ N) (α : Plc L → Lˣ) :
    ∃ β : Lˣ, (∀ v ∈ T, v.valuation L ((β : L) / (α v : L) ^ N - 1) ≤ WithZero.exp (-(m : ℤ))) ∧
      ∀ v, v ∉ T → v ∉ W → v.valuation L β = 1 := by
  set x : IdeleGroup (𝓞 L) L := ∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 L) L v (locU v (α v))
  have hx : ∀ v : Plc L, v.ideleFiniteCoord x = if v ∈ T then locU v (α v) else 1 :=
    fun v => v.ideleFiniteCoord_prod_ofAdicCompletion T _
  obtain ⟨k, hk⟩ := hN
  obtain ⟨y, hy, hyx⟩ : rc (md T m) x ^ N ∈ (supp W).map (rc (md T m)) := by
    rw [hk, pow_mul]; exact pow_mem (Subgroup.pow_index_mem _ _) _
  have h0 : ((x ^ N * y⁻¹ : IdeleGroup (𝓞 L) L) : IdeleClassGroup (𝓞 L) L) ∈
      raySubgroup (md T m) := by
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker]
    change rc (md T m) _ = 1
    rw [map_mul, map_inv, map_pow, hyx, mul_inv_cancel]
  obtain ⟨z, hz, _, ⟨β, rfl⟩, e⟩ := Subgroup.mem_sup.1 (mk_mem_raySubgroup_iff.1 h0)
  have hz' : IdeleGroup.unitEmbedding (𝓞 L) L β * (x ^ N)⁻¹ * y ∈
      ideleCongruenceSubgroup (md T m) := by
    have : IdeleGroup.unitEmbedding (𝓞 L) L β * (x ^ N)⁻¹ * y = z⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_right_comm, mul_comm _ z, ← mul_assoc z, e,
      mul_right_comm, inv_mul_cancel_right, mul_inv_cancel]
    rw [this]; exact inv_mem hz
  obtain ⟨h1, h2, -⟩ := mem_ideleCongruenceSubgroup_iff.1 hz'
  have hc : ∀ v : Plc L, ((v.ideleFiniteCoord
      (IdeleGroup.unitEmbedding (𝓞 L) L β * (x ^ N)⁻¹ * y) : (v.adicCompletion L)ˣ) :
        v.adicCompletion L) =
      algebraMap L (v.adicCompletion L) β /
        ((v.ideleFiniteCoord x : (v.adicCompletion L)ˣ) : v.adicCompletion L) ^ N *
        ((v.ideleFiniteCoord y : (v.adicCompletion L)ˣ) : v.adicCompletion L) := fun v => by
    rw [map_mul, map_mul, map_inv, map_pow, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
      div_eq_mul_inv]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rfl
  refine ⟨β, fun v hv => ?_, fun v hv hw => ?_⟩
  · have hpow : v.asIdeal ^ (m + 1) ∣ (md T m).finitePart := Finset.dvd_prod_of_mem _ hv
    have hexp := (Modulus.pow_dvd_finitePart_iff_le_exponent (md T m) v).1 hpow
    have h := (h2 v (dvd_md.2 hv)).trans (WithZero.exp_le_exp.2 (show -(↑((md T m).exponent v) : ℤ)
      ≤ -(m : ℤ) by omega))
    rw [hc, hx, ite_eq_left hv, hy.1 v fun h => hWT v h hv,
      show ((locU v (α v) : (v.adicCompletion L)ˣ) : v.adicCompletion L) =
        algebraMap L (v.adicCompletion L) (α v) from rfl, Units.val_one, mul_one,
      ← map_pow, ← map_div₀, ← map_one (algebraMap L (v.adicCompletion L)), ← map_sub,
      valued_alg] at h
    exact h
  · have h := h1 v (mt dvd_md.1 hv)
    rwa [hc, hx, ite_eq_right hv, hy.1 v hw, Units.val_one, one_pow, div_one, mul_one,
      valued_alg] at h

/-- **Almost strong approximation in `Lˣ`.** If `W` has upper density at least `1/B`, then
for every finite `T`, depth `m` and `α ∈ Lˣ` there is `β ∈ Lˣ` with `β ≡ α^{B!}` modulo `v^m`
at `v ∈ T` and `β` a unit at every `v ∉ T ∪ W`. -/
theorem exists_approx_pow' {B : ℕ} (hB : 0 < B) {W : Set (Plc L)} (hW : UpperDense B W)
    (T : Finset (Plc L)) (m : ℕ) (α : Plc L → Lˣ) :
    ∃ β : Lˣ, (∀ v ∈ T, v.valuation L ((β : L) / (α v : L) ^ B.factorial - 1) ≤
      WithZero.exp (-(m : ℤ))) ∧ ∀ v, v ∉ T → v ∉ W → v.valuation L β = 1 := by
  have hW' : UpperDense B (W \ T) := by
    obtain ⟨M, hM⟩ := hW
    refine ⟨M + T.card, (hM.and_eventually self_mem_nhdsWithin).mono fun s ⟨h, hs⟩ => ?_⟩
    have hs : 1 < s := hs
    have h1 := zs_le_add_sum W (W \ T) {()} (fun _ => (T : Set (Plc L)))
      (fun v hv => by by_cases hT : v ∈ T; exacts [Or.inr ⟨(), by simp, hT⟩, Or.inl ⟨hv, hT⟩]) hs
    have h2 := zs_finset_le T (s := s) (by linarith)
    simp only [Finset.sum_singleton] at h1
    linarith
  have hWT : ∀ v ∈ W \ (T : Set (Plc L)), v ∉ T := fun v hv => hv.2
  obtain ⟨β, hβ, hβ'⟩ := exists_approx_of_index' (m := m) hWT
    (Nat.dvd_factorial (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (index_supp_le hB hW' hWT)) α
  exact ⟨β, hβ, fun v hv hw => hβ' v hv fun h => hw h.1⟩

theorem exists_approx_pow {B : ℕ} (hB : 0 < B) {W : Set (Plc L)} (hW : UpperDense B W)
    (T : Finset (Plc L)) (m : ℕ) (α : Lˣ) :
    ∃ β : Lˣ, (∀ v ∈ T, v.valuation L ((β : L) / (α : L) ^ B.factorial - 1) ≤
      WithZero.exp (-(m : ℤ))) ∧ ∀ v, v ∉ T → v ∉ W → v.valuation L β = 1 :=
  exists_approx_pow' hB hW T m fun _ => α

end CoverPart.Ray
end
