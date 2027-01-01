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

public import OddDegreeKernel.Multinorm.Depth
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import all OddDegreeKernel.Multinorm.Depth
import all TauCeti.Algebra.Algebra.NatCast
import all TauCeti.Algebra.CharP.LocalRing
import all TauCeti.Algebra.Group.Pi.Finset
import all TauCeti.Algebra.Group.Subgroup.FiniteFiltration
import all TauCeti.Algebra.Group.Subgroup.ZPowers
import all TauCeti.Algebra.GroupWithZero.Range
import all TauCeti.Algebra.Order.Floor.Div
import all TauCeti.Algebra.Ring.Action.End
import all TauCeti.Algebra.Ring.Subgroup
import all TauCeti.Data.Finset.Pi
import all TauCeti.Data.Int.WithZero
import all TauCeti.FieldTheory.Galois.FixedField
import all TauCeti.FieldTheory.Galois.IsGaloisGroup
import all TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import all TauCeti.LinearAlgebra.Matrix.Block
import all TauCeti.LinearAlgebra.Pi
import all TauCeti.LinearAlgebra.Trace.Pi
import all TauCeti.Logic.Equiv.Pi
import all TauCeti.NumberTheory.LegendreSymbol.Frobenius
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import all TauCeti.NumberTheory.LocalField.NatCastValuation
import all TauCeti.NumberTheory.LocalField.NormalizedValuation
import all TauCeti.NumberTheory.LocalField.NormedField
import all TauCeti.NumberTheory.LocalField.RamificationIndex
import all TauCeti.NumberTheory.LocalField.Uniformizer
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Basic
import all TauCeti.NumberTheory.NumberField.AutomorphismAction
import all TauCeti.NumberTheory.NumberField.FixedField
import all TauCeti.NumberTheory.NumberField.Frobenius
import all TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import all TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import all TauCeti.NumberTheory.NumberField.IntegralSqrt
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import all TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import all TauCeti.NumberTheory.Padics.PadicValNat
import all TauCeti.NumberTheory.RamificationInertia.Galois
import all TauCeti.NumberTheory.RamificationInertia.SeparableDegree
import all TauCeti.RingTheory.AdicCompletion.Pi
import all TauCeti.RingTheory.AdjoinRoot.Basic
import all TauCeti.RingTheory.AdjoinRoot.Factors
import all TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import all TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import all TauCeti.RingTheory.DiscreteValuationRing.Basic
import all TauCeti.RingTheory.Frobenius
import all TauCeti.RingTheory.Henselian.Basic
import all TauCeti.RingTheory.Ideal.LiesOver
import all TauCeti.RingTheory.Ideal.Operations
import all TauCeti.RingTheory.Ideal.PrimesOver
import all TauCeti.RingTheory.Ideal.RamificationGroup
import all TauCeti.RingTheory.LocalRing.Localization
import all TauCeti.RingTheory.Norm.Units
import all TauCeti.RingTheory.NormTrace.Pi
import all TauCeti.RingTheory.Polynomial.Factors
import all TauCeti.RingTheory.Regular.Pair
import all TauCeti.RingTheory.Subring.Torsion
import all TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import all TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import all TauCeti.RingTheory.Unramified.AlgEquiv
import all TauCeti.RingTheory.Unramified.LocalRing
import all TauCeti.RingTheory.Valuation.Discrete.Order
import all TauCeti.RingTheory.Valuation.Orthogonality
import all TauCeti.RingTheory.Valuation.RingEquiv
import all TauCeti.RingTheory.Valuation.RootMonic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Basic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Extension
import all TauCeti.Topology.Algebra.Star.Completion
import all TauCeti.Topology.Algebra.UniformRing
import all TauCeti.Topology.Algebra.Valued.WithVal

/-! # Approximation, deepening and automorphisms -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.MN

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped Pointwise

noncomputable section

section One

variable {K : Type} [Field K] [NumberField K] {m k j : ℕ} {x y : K}

/-- Weak approximation. -/
theorem exists_approx (S : Finset (Pl K)) (a : Pl K → K) (γ : Pl K → ℤᵐ⁰)
    (hγ : ∀ v ∈ S, γ v ≠ 0) : ∃ x : K, x ≠ 0 ∧ ∀ v ∈ S, vl v (x - a v) < γ v := by
  obtain ⟨x, hx, -⟩ :=
    TauCeti.GlobalNumberFields.exists_fieldUnit_valuation_sub_lt_and_signHom_eq a γ hγ 1
  exact ⟨x, x.ne_zero, hx⟩

/-- An element with prescribed valuations. -/
theorem exists_vl_eq (S : Finset (Pl K)) (a : Pl K → K) (ha : ∀ v ∈ S, a v ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ ∀ v ∈ S, vl v x = vl v (a v) := by
  obtain ⟨x, hx0, hx⟩ := exists_approx S a (fun v ↦ vl v (a v)) fun v hv ↦ vl_ne_zero v (ha v hv)
  refine ⟨x, hx0, fun v hv ↦ ?_⟩
  rw [← add_sub_cancel (a v) x]
  exact Valuation.map_add_eq_of_lt_left _ (hx v hv)

theorem natCast_pow_ne_zero (hm : m ≠ 0) (k : ℕ) : (m : K) ^ k ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 hm)

theorem pow_vl_ne_zero (hm : m ≠ 0) (v : Pl K) (k : ℕ) : vl v (m : K) ^ k ≠ 0 :=
  pow_ne_zero _ (vl_natCast_ne_zero v hm)

/-- Every element has bounded denominator. -/
theorem exists_sm_mul (hm : m ≠ 0) (x : K) : ∃ j : ℕ, Sm m 0 ((m : K) ^ j * x) := by
  by_cases hx : x = 0
  · exact ⟨0, by simpa [hx] using sm_zero (K := K) m 0⟩
  obtain ⟨j, hj⟩ := exists_depth (K := K) hm (fun v ↦ vl v x⁻¹) fun v _ ↦
    vl_ne_zero v (inv_ne_zero hx)
  refine ⟨j, fun v hv ↦ ?_⟩
  have := hj v hv
  rw [map_inv₀] at this
  rw [map_mul, map_pow, pow_zero]
  calc vl v (m : K) ^ j * vl v x ≤ (vl v x)⁻¹ * vl v x := mul_le_mul' this le_rfl
    _ = 1 := inv_mul_cancel₀ (vl_ne_zero v hx)

theorem Sm.mul_bd (hm : m ≠ 0) (hx : Sm m (k + j) x) (hy : Sm m 0 ((m : K) ^ j * y)) :
    Sm m k (x * y) := by
  rw [sm_iff_div hm] at hx ⊢
  convert hx.mul hy using 1
  have := natCast_pow_ne_zero (K := K) hm j
  have := natCast_pow_ne_zero (K := K) hm k
  rw [pow_add]; field_simp

theorem bd_mono (h : Sm m 0 ((m : K) ^ j * x)) (hjk : j ≤ k) : Sm m 0 ((m : K) ^ k * x) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [pow_add, mul_right_comm]; exact h.mul ((sm_natCast m).pow i)

theorem exists_sm_mul_all {ι : Type} [Fintype ι] (hm : m ≠ 0) (f : ι → K) :
    ∃ j : ℕ, ∀ i, Sm m 0 ((m : K) ^ j * f i) := by
  obtain ⟨j, hj⟩ := exists_bound Finset.univ (fun i j ↦ Sm m 0 ((m : K) ^ j * f i))
    (fun i a b h h' ↦ bd_mono h' h) fun i _ ↦ exists_sm_mul hm (f i)
  exact ⟨j, fun i ↦ hj i (Finset.mem_univ i)⟩

/-- A fixed nonzero element is bounded below above `m`. -/
theorem exists_lower (hm : m ≠ 0) (hx : x ≠ 0) :
    ∃ l : ℕ, ∀ v : Pl K, Abv m v → vl v (m : K) ^ l ≤ vl v x :=
  exists_depth hm (fun v ↦ vl v x) fun v _ ↦ vl_ne_zero v hx

theorem nr_ne_zero (h : Nr m k x) (hk : k ≠ 0) (hne : ∃ v : Pl K, Abv m v) : x ≠ 0 := by
  obtain ⟨v, hv⟩ := hne
  rintro rfl
  simpa using h.unit hk hv

theorem nr_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Nr m k (f i)) :
    Nr m k (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Nr m k) (fun _ _ ↦ Nr.mul) nr_one h

theorem sm_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Sm m 0 (f i)) :
    Sm m 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Sm m 0) (fun _ _ ↦ Sm.mul) sm_one h

/-- Second order expansion of `(1 + x) ^ n`. -/
theorem exists_expand (hx : Sm m 0 x) (n : ℕ) :
    ∃ r : K, Sm m 0 r ∧ (1 + x) ^ n = 1 + n * x + x * x * r := by
  induction n with
  | zero => exact ⟨0, sm_zero _ _, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, e⟩ := ih
    refine ⟨n + r * (1 + x), (sm_natCast n).add (hr.mul (sm_one.add hx)), ?_⟩
    rw [pow_succ, e]; push_cast; ring

/-- One Newton step for `f`-th roots. -/
theorem newton_step (hm : m ≠ 0) {f b : ℕ} (hf : f ≠ 0)
    (hb : Sm m 0 ((m : K) ^ b * (1 / (f : K))))
    {e : K} (he : Sm m (b + (k + 1 + b + b)) e) :
    Nr m (k + 1) (1 + -(e * (1 / (f : K)))) ∧
      Sm m (b + (k + 2 + b + b)) ((1 + e) * (1 + -(e * (1 / (f : K)))) ^ f - 1) := by
  have h1 : Sm m (k + 1 + b) (e * (1 / (f : K))) :=
    (he.mono (by omega)).mul_bd hm hb
  have h2 : Sm m (k + 1) (e * (1 / (f : K)) * (1 / (f : K))) := h1.mul_bd hm hb
  have hf' : (f : K) ≠ 0 := Nat.cast_ne_zero.2 hf
  have hxs : Sm m (k + 1) (-(e * (1 / (f : K)))) := (h1.mono (by omega)).neg
  have hx0 : Sm m 0 (-(e * (1 / (f : K)))) := hxs.mono (Nat.zero_le _)
  have he0 : Sm m 0 e := he.mono (Nat.zero_le _)
  refine ⟨by rw [Nr, add_sub_cancel_left]; exact hxs, ?_⟩
  obtain ⟨r, hr, er⟩ := exists_expand hx0 f
  have hfx : (f : K) * -(e * (1 / (f : K))) = -e := by field_simp
  have : (1 + e) * (1 + -(e * (1 / (f : K)))) ^ f - 1 =
      e * (-e + e * (1 / (f : K)) * (1 / (f : K)) * (r * (1 + e))) := by
    rw [er, hfx]; ring
  rw [this]
  have h3 : Sm m (k + 1) (-e + e * (1 / (f : K)) * (1 / (f : K)) * (r * (1 + e))) :=
    (he.mono (by omega)).neg.add (h2.mul_right (hr.mul (sm_one.add he0)))
  exact (he.mul h3).mono (by omega)

/-- Deepening modulo `f`-th powers. -/
theorem exists_deepen (hm : m ≠ 0) {f : ℕ} (hf : f ≠ 0) :
    ∃ b : ℕ, ∀ (k : ℕ) (d : K), Nr m (b + k) d → ∀ n : ℕ,
      ∃ q : K, Nr m k q ∧ Nr m n (d * q ^ f) := by
  obtain ⟨b, hb⟩ := exists_sm_mul hm (1 / (f : K))
  refine ⟨3 * b + 1, fun k d hd n ↦ ?_⟩
  have key : ∀ n : ℕ, ∃ q : K, Nr m k q ∧ Nr m (b + (k + n + 1 + b + b)) (d * q ^ f) := by
    intro n
    induction n with
    | zero => exact ⟨1, nr_one, by simpa using hd.mono (by omega)⟩
    | succ n ih =>
      obtain ⟨q, hq, h⟩ := ih
      obtain ⟨h1, h2⟩ := newton_step hm hf hb (k := k + n) (e := d * q ^ f - 1) h
      refine ⟨q * (1 + -((d * q ^ f - 1) * (1 / (f : K)))), hq.mul (h1.mono (by omega)), ?_⟩
      rw [Nr]
      convert h2.mono (show b + (k + (n + 1) + 1 + b + b) ≤ b + (k + n + 2 + b + b) by omega)
        using 1
      rw [mul_pow]; ring
  obtain ⟨q, hq, h⟩ := key n
  exact ⟨q, hq, h.mono (by omega)⟩

end One

/-! ### Automorphisms and depth -/

section Aut

variable {B E : Type} [Field B] [NumberField B] [Field E] [NumberField E] [Algebra B E]

theorem exists_smul_pl (σ : E ≃ₐ[B] E) (w : Pl E) : ∃ w' : Pl E, w'.asIdeal = σ • w.asIdeal := by
  let e := MulSemiringAction.toRingEquiv (E ≃ₐ[B] E) (𝓞 E) σ⁻¹
  refine ⟨HeightOneSpectrum.comap (e : 𝓞 E →+* 𝓞 E) e.surjective w, ?_⟩
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; rfl

/-- The place `w'` with `|σ x|_w = |x|_{w'}`. -/
theorem exists_pull (σ : E ≃ₐ[B] E) (w : Pl E) : ∃ w' : Pl E, ∀ x, vl w (σ x) = vl w' x := by
  obtain ⟨w', hw'⟩ := exists_smul_pl σ⁻¹ w
  refine ⟨w', fun x ↦ ?_⟩
  have := valuation_apply_eq_of_asIdeal_eq_smul σ⁻¹ hw' (σ x)
  rw [show σ⁻¹ (σ x) = x from σ.symm_apply_apply x] at this
  exact this.symm

theorem Sm.aut {m k : ℕ} (σ : E ≃ₐ[B] E) {x : E} (h : Sm m k x) : Sm m k (σ x) := fun w hw ↦ by
  obtain ⟨w', key⟩ := exists_pull σ w
  have hm' : vl w (m : E) = vl w' (m : E) := by simpa using key (m : E)
  rw [key, hm']
  exact h w' (by rw [Abv, ← hm']; exact hw)

theorem Nr.aut {m k : ℕ} (σ : E ≃ₐ[B] E) {x : E} (h : Nr m k x) : Nr m k (σ x) := by
  rw [Nr, ← map_one σ, ← map_sub]; exact Sm.aut σ h

theorem Nr.norm_gal [IsGalois B E] {m k : ℕ} {x : E} (h : Nr m k x) :
    Nr m k (Algebra.norm B x) := by
  rw [← nr_algebraMap_iff (L := E), Algebra.norm_eq_prod_automorphisms]
  exact nr_prod _ _ fun σ _ ↦ h.aut σ

end Aut

/-! ### Norms as products of conjugates -/

section Norm

variable {L K E : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Field E]
  [NumberField E] [Algebra L K] [Algebra K E] [Algebra L E] [IsScalarTower L K E] [IsGalois L E]

/-- The norm of `K/L`, read in a Galois extension `E/L`, is a product of conjugates. -/
theorem exists_norm_eq_prod :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → E ≃ₐ[L] E), ∀ x : K,
      algebraMap L E (Algebra.norm L x) = ∏ i, g i (algebraMap K E x) := by
  classical
  let A := AlgebraicClosure E
  have hsp : ∀ x : K, ((minpoly L x).map (algebraMap L E)).Splits := fun x ↦ by
    rw [← minpoly.algebraMap_eq (algebraMap K E).injective x]
    exact Normal.splits inferInstance _
  let e := Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (F := L) (K := K) A E hsp
  refine ⟨K →ₐ[L] A, inferInstance, fun τ ↦ AlgEquiv.ofBijective ((e.symm τ).liftNormal E)
    (Algebra.IsAlgebraic.algHom_bijective _), fun x ↦ ?_⟩
  apply (algebraMap E A).injective
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings L A x, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [AlgEquiv.ofBijective_apply, AlgHom.liftNormal_commutes]
  change τ x = e (e.symm τ) x
  rw [e.apply_symm_apply]

theorem Nr.norm (E : Type) [Field E] [NumberField E] [Algebra K E] [Algebra L E]
    [IsScalarTower L K E] [IsGalois L E] {m k : ℕ} {x : K} (h : Nr m k x) : Nr m k (Algebra.norm L x) := by
  obtain ⟨ι, _, g, hg⟩ := exists_norm_eq_prod (L := L) (K := K) (E := E)
  rw [← nr_algebraMap_iff (L := E), hg]
  exact nr_prod _ _ fun i _ ↦ ((nr_algebraMap_iff (L := E)).2 h).aut (g i)

theorem Sm.norm (E : Type) [Field E] [NumberField E] [Algebra K E] [Algebra L E]
    [IsScalarTower L K E] [IsGalois L E] {m : ℕ} {x : K} (h : Sm m 0 x) : Sm m 0 (Algebra.norm L x) := by
  obtain ⟨ι, _, g, hg⟩ := exists_norm_eq_prod (L := L) (K := K) (E := E)
  rw [← sm_algebraMap_iff (L := E), hg]
  exact sm_prod _ _ fun i _ ↦ ((sm_algebraMap_iff (L := E)).2 h).aut (g i)

end Norm

end
end Inputs.MN
