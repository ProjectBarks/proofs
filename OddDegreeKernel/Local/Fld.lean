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

public import OddDegreeKernel.Local.Sub
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.NumberTheory.LocalField.Teichmuller
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import all OddDegreeKernel.Local.Sub
import all TauCeti.Algebra.Algebra.Equiv
import all TauCeti.Algebra.Algebra.NatCast
import all TauCeti.Algebra.CharP.LocalRing
import all TauCeti.Algebra.Group.Hom.Instances
import all TauCeti.Algebra.Group.Hom.Lift
import all TauCeti.Algebra.Group.Subgroup.FiniteFiltration
import all TauCeti.Algebra.GroupWithZero.Units.Basic
import all TauCeti.Algebra.Order.Floor.Div
import all TauCeti.Algebra.Order.Group.ConvexSubgroup
import all TauCeti.Algebra.Order.Group.Subgroup
import all TauCeti.Algebra.Ring.Action.End
import all TauCeti.Data.Int.WithZero
import all TauCeti.Data.Nat.Factorization.MulDvd
import all TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import all TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import all TauCeti.GroupTheory.OrderOfElement.Basic
import all TauCeti.LinearAlgebra.Trace.Exact
import all TauCeti.LinearAlgebra.Trace.Prod
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.Different.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.Frobenius
import all TauCeti.NumberTheory.LocalField.GaloisAction
import all TauCeti.NumberTheory.LocalField.Henselian
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import all TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import all TauCeti.NumberTheory.LocalField.NatCastValuation
import all TauCeti.NumberTheory.LocalField.Norm.Basic
import all TauCeti.NumberTheory.LocalField.NormalizedValuation
import all TauCeti.NumberTheory.LocalField.NormedField
import all TauCeti.NumberTheory.LocalField.RamificationGroup
import all TauCeti.NumberTheory.LocalField.RamificationIndex
import all TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import all TauCeti.NumberTheory.LocalField.Teichmuller
import all TauCeti.NumberTheory.LocalField.Uniformizer
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Map
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import all TauCeti.NumberTheory.LocalField.UnitsDecomposition
import all TauCeti.NumberTheory.LocalField.Unramified.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Criterion
import all TauCeti.NumberTheory.LocalField.Unramified.Existence
import all TauCeti.NumberTheory.NumberField.AutomorphismAction
import all TauCeti.NumberTheory.Padics.PadicValNat
import all TauCeti.NumberTheory.RamificationInertia.Galois
import all TauCeti.RingTheory.AdicCompletion.Pi
import all TauCeti.RingTheory.AdicCompletion.Pow
import all TauCeti.RingTheory.DedekindDomain.Different
import all TauCeti.RingTheory.DedekindDomain.Different.Basic
import all TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import all TauCeti.RingTheory.DedekindDomain.PrimesAbove
import all TauCeti.RingTheory.DiscreteValuationRing.Basic
import all TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
import all TauCeti.RingTheory.Henselian.Basic
import all TauCeti.RingTheory.Henselian.Teichmuller
import all TauCeti.RingTheory.Ideal.Inertia
import all TauCeti.RingTheory.Ideal.Operations
import all TauCeti.RingTheory.Ideal.PrimesOver
import all TauCeti.RingTheory.Ideal.RamificationGroup
import all TauCeti.RingTheory.LocalRing.Localization
import all TauCeti.RingTheory.LocalRing.Pointwise
import all TauCeti.RingTheory.LocalRing.RamificationGroup
import all TauCeti.RingTheory.Norm.Quotient
import all TauCeti.RingTheory.Norm.Units
import all TauCeti.RingTheory.NormTrace.BaseChange
import all TauCeti.RingTheory.PowerBasis
import all TauCeti.RingTheory.Regular.Pair
import all TauCeti.RingTheory.RootsOfUnity.Adjoin
import all TauCeti.RingTheory.RootsOfUnity.Basic
import all TauCeti.RingTheory.RootsOfUnity.Finite
import all TauCeti.RingTheory.RootsOfUnity.Henselian
import all TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import all TauCeti.RingTheory.RootsOfUnity.LocalRing
import all TauCeti.RingTheory.Subring.Torsion
import all TauCeti.RingTheory.TensorProduct.Finite
import all TauCeti.RingTheory.Trace.QuotientPow
import all TauCeti.RingTheory.Unramified.AlgEquiv
import all TauCeti.RingTheory.Unramified.LocalRing
import all TauCeti.RingTheory.Valuation.AbsoluteValue
import all TauCeti.RingTheory.Valuation.CharacteristicGroup
import all TauCeti.RingTheory.Valuation.Continuous.Basic
import all TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import all TauCeti.RingTheory.Valuation.Discrete.Order
import all TauCeti.RingTheory.Valuation.Orthogonality
import all TauCeti.RingTheory.Valuation.RootMonic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Action
import all TauCeti.RingTheory.Valuation.ValuativeRel.Basic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Extension
import all TauCeti.RingTheory.Valuation.ValueGroupTransport
import all TauCeti.Topology.Algebra.Group.Shear
import all TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!  # Facts on finite extensions of a local field, phrased through norms -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Loc

open TauCeti Polynomial Module ValuativeRel IsLocalRing IntermediateField

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- `a` is integral. -/
def Intg (a : F) : Prop := valuation F a ≤ 1

/-- `a` lies in the maximal ideal. -/
def Small (a : F) : Prop := valuation F a < 1

variable (F) in
/-- The order `q ^ d - 1` of the multiplicative group of the residue field of degree `d`. -/
def mu (d : ℕ) : ℕ := Nat.card 𝓀[F] ^ d - 1

theorem mu_ne {d : ℕ} (hd : d ≠ 0) : mu F d ≠ 0 :=
  Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hd Finite.one_lt_card)

variable (F) in
/-- The unramified extension of degree `d`. -/
abbrev Unr (d : ℕ) : IntermediateField F (AlgebraicClosure F) :=
  unramifiedExtension F (AlgebraicClosure F) d

section Inner

variable {M : Type} [Field M] [Algebra F M] [FiniteDimensional F M] [ValuativeRel M]
  [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension F M]

theorem intg_iff (y : M) : Intg (Algebra.norm F y) ↔ valuation M y ≤ 1 := by
  have fwd : ∀ y : M, valuation M y ≤ 1 → valuation F (Algebra.norm F y) ≤ 1 := fun y h ↦
    (Valuation.mem_integer_iff _ _).1 (norm_mem_integer ((Valuation.mem_integer_iff _ _).2 h))
  refine ⟨fun h ↦ ?_, fwd y⟩
  by_contra hy
  rw [not_le] at hy
  have h0 : y ≠ 0 := by rintro rfl; simp at hy
  have h1 := fwd y⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hy.le)
  rw [Algebra.norm_inv, map_inv₀] at h1
  have hn : valuation F (Algebra.norm F y) ≠ 0 := by simpa using h0
  have := (valuation_norm_eq_one_iff (K := F)).1
    (le_antisymm h ((inv_le_one₀ (zero_lt_iff.2 hn)).1 h1))
  exact hy.ne' this

theorem small_iff (y : M) : Small (Algebra.norm F y) ↔ valuation M y < 1 := by
  rw [Small, lt_iff_le_and_ne, lt_iff_le_and_ne, ne_eq, ne_eq, valuation_norm_eq_one_iff]
  exact and_congr_left' (intg_iff y)

theorem res_eq_zero_iff (a : 𝒪[M]) : residue 𝒪[M] a = 0 ↔ valuation M (a : M) < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]

theorem exists_teich' (y : M) (hy : valuation M y = 1) :
    ∃ ξ : M, ξ ^ mu F (finrank F M) = 1 ∧ valuation M (y - ξ) < 1 := by
  let a : 𝒪[M] := ⟨y, (Valuation.mem_integer_iff _ _).2 hy.le⟩
  have ha : residue 𝒪[M] a ≠ 0 := by rw [Ne, res_eq_zero_iff]; exact hy.not_lt
  let b := teichmullerLift M (residue 𝒪[M] a)
  have hb : (b : M) ≠ 0 := fun h ↦ ha (by
    have : b = 0 := Subtype.ext h
    rw [← residue_teichmullerLift M (residue 𝒪[M] a)]; change residue _ b = 0; simp [this])
  have hq : (b : M) ^ Nat.card 𝓀[M] = b := by
    exact_mod_cast congrArg Subtype.val (teichmullerLift_pow_natCard M (residue 𝒪[M] a))
  have h1 : (b : M) ^ (Nat.card 𝓀[M] - 1) = 1 :=
    mul_right_cancel₀ hb (by rw [pow_sub_one_mul Nat.card_pos.ne', hq, one_mul])
  obtain ⟨k, hk⟩ : Nat.card 𝓀[M] - 1 ∣ mu F (finrank F M) := by
    rw [mu, natCard_residueField F M]
    exact Nat.pow_sub_one_dvd_pow_sub_one _ (Dvd.intro_left _ (ramificationIndex_mul_inertiaDegree F M))
  refine ⟨b, by rw [hk, pow_mul, h1, one_pow], ?_⟩
  exact (res_eq_zero_iff (a - b)).1 (by simp [b])

theorem eq_one' {w : M} (hw : w ^ mu F (finrank F M) = 1) (h : valuation M (w - 1) < 1) :
    w = 1 := by
  by_contra hne
  have hd : finrank F M ≠ 0 := finrank_pos.ne'
  have hm := mu_ne (F := F) hd
  have hw1 : valuation M w ≤ 1 :=
    (pow_le_one_iff_of_nonneg zero_le hm).1 (by rw [← map_pow, hw, map_one])
  let a : 𝒪[M] := ⟨w, (Valuation.mem_integer_iff _ _).2 hw1⟩
  have ha : residue 𝒪[M] a = 1 := by
    rw [← sub_eq_zero, ← map_one (residue 𝒪[M]), ← map_sub, res_eq_zero_iff]; exact h
  have hs : ∑ i ∈ Finset.range (mu F (finrank F M)), a ^ i = 0 := Subtype.ext (by
    have := mul_geom_sum w (mu F (finrank F M))
    rw [hw, sub_self] at this
    simpa [a] using (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))
  have hu : IsUnit ((mu F (finrank F M) : ℕ) : 𝒪[M]) := by
    simpa [mu] using (isUnit_natCast_natCard_pow_sub_one F hd).map (algebraMap 𝒪[F] 𝒪[M])
  have := (residue_ne_zero_iff_isUnit _).2 hu
  apply this
  simpa [ha] using congrArg (residue 𝒪[M]) hs

end Inner

/-- The facts on a finite extension that the proof of local `SK₁` uses. -/
structure FldFacts (F M : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field M] [Algebra F M] : Prop where
  add : ∀ a b : M, Intg (Algebra.norm F a) → Intg (Algebra.norm F b) →
    Intg (Algebra.norm F (a + b))
  add' : ∀ a b : M, Small (Algebra.norm F a) → Small (Algebra.norm F b) →
    Small (Algebra.norm F (a + b))
  teich : ∀ y : M, valuation F (Algebra.norm F y) = 1 →
    ∃ ξ : M, ξ ^ mu F (finrank F M) = 1 ∧ Small (Algebra.norm F (y - ξ))
  uniq : ∀ w : M, w ^ mu F (finrank F M) = 1 → Small (Algebra.norm F (w - 1)) → w = 1

variable (F) in
theorem fldFacts (M : Type) [Field M] [Algebra F M] [FiniteDimensional F M] : FldFacts F M := by
  let _ := algebraicExtensionValuativeRel F M
  let _ := algebraicExtensionNormedFieldTopology F M
  have := finiteExtension_isNonarchimedeanLocalField F M
  have := algebraicExtension_valuativeExtension F M
  refine ⟨fun a b ha hb ↦ ?_, fun a b ha hb ↦ ?_, fun y hy ↦ ?_, fun w hw h ↦ ?_⟩
  · rw [intg_iff] at *; exact (valuation M).map_add_le ha hb
  · rw [small_iff] at *; exact (valuation M).map_add_lt ha hb
  · simpa only [small_iff] using exists_teich' (F := F) y (valuation_norm_eq_one_iff.1 hy)
  · exact eq_one' hw ((small_iff _).1 h)

/-! ## The unramified extension -/

variable {d : ℕ} (hd : d ≠ 0)
include hd

theorem exists_prim : ∃ ζ : Unr F d, IsPrimitiveRoot ζ (mu F d) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_natCard_pow_sub_one (K := F) (AlgebraicClosure F) hd
  exact ⟨⟨ζ, (unramifiedExtension_eq_adjoin_simple hd hζ).ge (mem_adjoin_simple_self F ζ)⟩,
    hζ.of_map_of_injective (f := (Unr F d).val) (Unr F d).val.injective⟩

/-- Every `m`-th root of unity has a conjugate in the unramified extension. -/
theorem exists_unr_root {M : Type} [Field M] [Algebra F M] [FiniteDimensional F M] {ξ : M}
    (hξ : ξ ^ mu F d = 1) : ∃ w : Unr F d, minpoly F w = minpoly F ξ := by
  let i : M →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hi : i ξ ∈ Unr F d := by
    rw [Unr, unramifiedExtension_eq_adjoin_setOf_pow_eq_one hd]
    exact subset_adjoin _ _ (show i ξ ^ mu F d = 1 by rw [← map_pow, hξ, map_one])
  refine ⟨⟨i ξ, hi⟩, ?_⟩
  rw [← minpoly.algHom_eq (Unr F d).val (Unr F d).val.injective,
    ← minpoly.algHom_eq i i.injective ξ]
  rfl

/-- A primitive `m`-th root of unity generates the unramified extension. -/
theorem natDegree_prim {ζ : Unr F d} (hζ : IsPrimitiveRoot ζ (mu F d)) :
    (minpoly F ζ).natDegree = d := by
  rw [← adjoin.finrank (IsIntegral.of_finite F ζ), ← unramifiedExtension_eq_adjoin_simple hd hζ]
  exact finrank_unramifiedExtension_of_isPrimitiveRoot hd hζ

/-- Hilbert 90 in the unramified extension. -/
theorem exists_div {x : Unr F d} (hx : Algebra.norm F x = 1) :
    ∃ (σ : Unr F d ≃ₐ[F] Unr F d) (y : (Unr F d)ˣ), (y : Unr F d) / σ y = x := by
  let _ := algebraicExtensionValuativeRel F (Unr F d)
  let _ := algebraicExtensionNormedFieldTopology F (Unr F d)
  have := finiteExtension_isNonarchimedeanLocalField F (Unr F d)
  have := algebraicExtension_valuativeExtension F (Unr F d)
  have : IsUnramified F (Unr F d) := isUnramified_unramifiedExtension
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Unr F d ≃ₐ[F] Unr F d)
  exact ⟨σ, groupCohomology.exists_div_of_norm_eq_one hσ hx⟩

end

end LayerPart.Loc
