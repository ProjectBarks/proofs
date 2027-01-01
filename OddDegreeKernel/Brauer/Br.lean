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

public import OddDegreeKernel.Brauer.Coc
public import TauCeti.Algebra.CrossedProduct.Restriction
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import all OddDegreeKernel.Brauer.Coc
import all TauCeti.Algebra.AddCircle
import all TauCeti.Algebra.Algebra.NatCast
import all TauCeti.Algebra.BigOperators.Group.List
import all TauCeti.Algebra.Category.Grp.FilteredColimits
import all TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import all TauCeti.Algebra.Category.ModuleCat.Topology.RestrictScalars
import all TauCeti.Algebra.CharP.LocalRing
import all TauCeti.Algebra.CrossedProduct.Restriction
import all TauCeti.Algebra.Exact.Hom
import all TauCeti.Algebra.Group.Hom.Instances
import all TauCeti.Algebra.Group.Hom.Lift
import all TauCeti.Algebra.Group.NormalizerQuotient.Basic
import all TauCeti.Algebra.Group.Pi.Finset
import all TauCeti.Algebra.Group.Subgroup.Finite
import all TauCeti.Algebra.Group.Subgroup.FiniteFiltration
import all TauCeti.Algebra.Group.Subgroup.Map
import all TauCeti.Algebra.Group.Subgroup.Pointwise
import all TauCeti.Algebra.Group.Subgroup.ZPowers
import all TauCeti.Algebra.Group.Units.Basic
import all TauCeti.Algebra.GroupAction.AlgHom
import all TauCeti.Algebra.GroupAction.Equiv
import all TauCeti.Algebra.GroupAction.OrbitRelQuotient
import all TauCeti.Algebra.GroupAction.QuotientAddGroup
import all TauCeti.Algebra.GroupAction.TypeTags
import all TauCeti.Algebra.GroupWithZero.Range
import all TauCeti.Algebra.Homology.HomologicalComplex.Basic
import all TauCeti.Algebra.Homology.ShortComplex.Biproduct
import all TauCeti.Algebra.Homology.ShortComplex.FunctorEquivalence
import all TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import all TauCeti.Algebra.Homology.ShortComplex.ShortExact
import all TauCeti.Algebra.Module.Equiv.Basic
import all TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import all TauCeti.Algebra.Module.Torsion.Basic
import all TauCeti.Algebra.Module.ZMod.Extend
import all TauCeti.Algebra.MonoidAlgebra.MapDomain
import all TauCeti.Algebra.MonoidAlgebra.TensorProduct
import all TauCeti.Algebra.Order.Floor.Div
import all TauCeti.Algebra.Ring.Action.End
import all TauCeti.Algebra.Ring.Subgroup
import all TauCeti.CategoryTheory.Action.Restriction
import all TauCeti.CategoryTheory.Exact.KernelCokernelPair
import all TauCeti.CategoryTheory.Limits.Shapes.Equalizers
import all TauCeti.CategoryTheory.Limits.Shapes.Kernels
import all TauCeti.CategoryTheory.Linear.FullyFaithful
import all TauCeti.CategoryTheory.Skeletal
import all TauCeti.Data.Finset.Pi
import all TauCeti.Data.Finsupp.MapDomain
import all TauCeti.Data.Int.WithZero
import all TauCeti.Data.Nat.Factorization.MulDvd
import all TauCeti.Data.Setoid.Basic
import all TauCeti.Data.ZMod.IntUnitsPower
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.Galois.FixedField
import all TauCeti.FieldTheory.Galois.IsGaloisGroup
import all TauCeti.FieldTheory.Galois.Quotient
import all TauCeti.FieldTheory.Galois.Restriction
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import all TauCeti.FieldTheory.GaloisCohomology.Inflation
import all TauCeti.FieldTheory.GaloisCohomology.Units.CoeffMap
import all TauCeti.FieldTheory.IntermediateField.Algebraic
import all TauCeti.FieldTheory.IntermediateField.Lift
import all TauCeti.FieldTheory.IsSepClosed
import all TauCeti.FieldTheory.KrullTopology
import all TauCeti.GroupTheory.Coset.Basic
import all TauCeti.GroupTheory.GroupAction.FixedPoints
import all TauCeti.GroupTheory.GroupAction.Free
import all TauCeti.GroupTheory.GroupAction.Norm
import all TauCeti.GroupTheory.GroupAction.PiTransport
import all TauCeti.GroupTheory.Index.Basic
import all TauCeti.GroupTheory.Index.Exact
import all TauCeti.GroupTheory.Index.Indicator
import all TauCeti.GroupTheory.Index.Two
import all TauCeti.GroupTheory.OrderOfElement.Basic
import all TauCeti.GroupTheory.QuotientGroup.Basic
import all TauCeti.GroupTheory.QuotientGroup.KerEquiv
import all TauCeti.GroupTheory.QuotientGroup.Map
import all TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import all TauCeti.GroupTheory.TransversalWord
import all TauCeti.LinearAlgebra.End.Basic
import all TauCeti.LinearAlgebra.End.Centralizer
import all TauCeti.LinearAlgebra.Matrix.Block
import all TauCeti.LinearAlgebra.Pi
import all TauCeti.LinearAlgebra.TensorProduct.Basic
import all TauCeti.LinearAlgebra.TensorProduct.Basis
import all TauCeti.LinearAlgebra.TensorProduct.Separation
import all TauCeti.LinearAlgebra.Trace.Basic
import all TauCeti.LinearAlgebra.Trace.Pi
import all TauCeti.Logic.Equiv.Pi
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Restriction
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
import all TauCeti.RepresentationTheory.AsModule
import all TauCeti.RepresentationTheory.Character.Basic
import all TauCeti.RepresentationTheory.CharacterTable.ClassFunction
import all TauCeti.RepresentationTheory.Coinduced
import all TauCeti.RepresentationTheory.Continuous.Invariants
import all TauCeti.RepresentationTheory.Continuous.Restriction
import all TauCeti.RepresentationTheory.Continuous.Subrepresentation
import all TauCeti.RepresentationTheory.Continuous.TopRep.EqToHom
import all TauCeti.RepresentationTheory.Continuous.TopRep.RestrictScalars
import all TauCeti.RepresentationTheory.FDRep.Basic
import all TauCeti.RepresentationTheory.Finsupp
import all TauCeti.RepresentationTheory.FreeOfBasis
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CarryCocycle
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CochainComparison
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CocycleComparison
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ComparisonDegreeTwo
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Colimit
import all TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import all TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Descent
import all TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Explicit
import all TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Homogeneous
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Invariants
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Topology
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Coinduced
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import all TauCeti.RepresentationTheory.Induction.DimensionShift
import all TauCeti.RepresentationTheory.Induction.Permutation
import all TauCeti.RepresentationTheory.Induction.Projection
import all TauCeti.RepresentationTheory.Induction.Restriction
import all TauCeti.RepresentationTheory.Induction.Transitivity
import all TauCeti.RepresentationTheory.Induction.TrivialSubgroup
import all TauCeti.RepresentationTheory.Intertwining
import all TauCeti.RepresentationTheory.Invariants
import all TauCeti.RepresentationTheory.Irreducible
import all TauCeti.RepresentationTheory.OfMulAction
import all TauCeti.RepresentationTheory.Quotient
import all TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import all TauCeti.RepresentationTheory.Rep.OfMulAction
import all TauCeti.RepresentationTheory.Rep.Subrepresentation
import all TauCeti.RepresentationTheory.Rep.TensorShortExact
import all TauCeti.RepresentationTheory.Simple.Basic
import all TauCeti.RepresentationTheory.Subrepresentation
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
import all TauCeti.RingTheory.DedekindDomain.PrimesAbove
import all TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import all TauCeti.RingTheory.DiscreteValuationRing.Basic
import all TauCeti.RingTheory.Frobenius
import all TauCeti.RingTheory.Henselian.Basic
import all TauCeti.RingTheory.Ideal.LiesOver
import all TauCeti.RingTheory.Ideal.Operations
import all TauCeti.RingTheory.Ideal.PrimesOver
import all TauCeti.RingTheory.Ideal.RamificationGroup
import all TauCeti.RingTheory.KrullSchmidt.Indecomposable
import all TauCeti.RingTheory.LocalRing.Basic
import all TauCeti.RingTheory.LocalRing.Localization
import all TauCeti.RingTheory.Norm.Units
import all TauCeti.RingTheory.NormTrace.Pi
import all TauCeti.RingTheory.Polynomial.Factors
import all TauCeti.RingTheory.Regular.Pair
import all TauCeti.RingTheory.RootsOfUnity.Action
import all TauCeti.RingTheory.RootsOfUnity.Basic
import all TauCeti.RingTheory.RootsOfUnity.ZMod
import all TauCeti.RingTheory.Semisimple.DoubleCentralizer
import all TauCeti.RingTheory.Semisimple.Schur
import all TauCeti.RingTheory.SimpleModule.Basic
import all TauCeti.RingTheory.Subring.Torsion
import all TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import all TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import all TauCeti.RingTheory.Unramified.AlgEquiv
import all TauCeti.RingTheory.Unramified.LocalRing
import all TauCeti.RingTheory.Valuation.AbsoluteValue
import all TauCeti.RingTheory.Valuation.Discrete.Order
import all TauCeti.RingTheory.Valuation.Orthogonality
import all TauCeti.RingTheory.Valuation.RingEquiv
import all TauCeti.RingTheory.Valuation.RootMonic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Basic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Extension
import all TauCeti.Topology.Algebra.ConstMulAction
import all TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import all TauCeti.Topology.Algebra.Group.Basic
import all TauCeti.Topology.Algebra.Group.ClosedSubgroup
import all TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import all TauCeti.Topology.Algebra.Group.LocallyConstant
import all TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import all TauCeti.Topology.Algebra.Group.Profinite.Section
import all TauCeti.Topology.Algebra.Group.Quotient.Basic
import all TauCeti.Topology.Algebra.Group.Quotient.Section
import all TauCeti.Topology.Algebra.Group.TransversalWord
import all TauCeti.Topology.Algebra.Group.Units
import all TauCeti.Topology.Algebra.GroupAction.Discrete
import all TauCeti.Topology.Algebra.GroupAction.FixedPoints
import all TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete
import all TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import all TauCeti.Topology.Algebra.Module.Quotient
import all TauCeti.Topology.Algebra.Star.Completion
import all TauCeti.Topology.Algebra.UniformRing
import all TauCeti.Topology.Algebra.Valued.WithVal
import all TauCeti.Topology.CompactOpen
import all TauCeti.Topology.Compactness.Compact
import all TauCeti.Topology.ContinuousMap.LocallyConstant
import all TauCeti.Topology.Discrete
import all TauCeti.Topology.LocallyConstant.Compact
import all TauCeti.Topology.Separation.InvFunOn

/-!  # Brauer classes of cocycles and their base change -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.EM

open TauCeti TauCeti.ClassFieldTheory groupCohomology NumberField IsDedekindDomain
open scoped AdicCompletionExtension

noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

/-- The Brauer class of a cocycle. -/
def br (c : TwoCocycle K E) : Br K := relBrInfl K E IsSepClosed.lift c.cohomologyClass

theorem br_eq_zero_iff (c : TwoCocycle K E) : br c = 0 ↔ (1 : TwoCocycle K E).Cohomologous c := by
  rw [br, map_eq_zero_iff _ (relBrInfl_injective K E _), cls_eq_zero_iff]

theorem br_pow (c : TwoCocycle K E) {m : ℕ} (h : (1 : TwoCocycle K E).Cohomologous (c ^ m)) :
    m • br c = 0 := by
  rw [br, ← map_nsmul, ← cls_pow, (cls_eq_zero_iff _).2 h, map_zero]

section BC

variable (F M : Type) [Field F] [Algebra K F] [Field M] [Algebra F M] [FiniteDimensional F M]
  [IsGalois F M] [Algebra K M] [IsScalarTower K F M] [Algebra E M] [IsScalarTower K E M]

variable (K E) in
/-- Restriction of automorphisms. -/
def res : (M ≃ₐ[F] M) →* (E ≃ₐ[K] E) :=
  (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K)

theorem res_comm (σ : M ≃ₐ[F] M) (x : E) :
    algebraMap E M (res K E F M σ x) = σ (algebraMap E M x) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) E x

/-- The base change of a cocycle. -/
def bc (c : TwoCocycle K E) : TwoCocycle F M :=
  c.comap (res K E F M) (algebraMap E M) (res_comm F M)

theorem bc_apply (c : TwoCocycle K E) (σ τ : M ≃ₐ[F] M) :
    ((bc F M c).toFun σ τ : M) = algebraMap E M (c.toFun (res K E F M σ) (res K E F M τ)) := (rfl)

theorem baseChange_br (c : TwoCocycle K E) :
    brBaseChange K F (br c) = relBrInfl F M IsSepClosed.lift (bc F M c).cohomologyClass := by
  rw [br, brBaseChange_relBrInfl K F E M _ IsSepClosed.lift, TwoCocycle.cohomologyClass_def,
    TwoCocycle.cohomologyClass_def, H2π_comp_map_apply]
  congr 2

theorem baseChange_br_eq_zero_iff (c : TwoCocycle K E) :
    brBaseChange K F (br c) = 0 ↔ (1 : TwoCocycle F M).Cohomologous (bc F M c) := by
  rw [baseChange_br F M, map_eq_zero_iff _ (relBrInfl_injective F M _), cls_eq_zero_iff]

include M in
theorem baseChange_br_of_dies (c : TwoCocycle K E) (h : Dies c F) :
    brBaseChange K F (br c) = 0 := by
  obtain ⟨b, hb, h⟩ := h M (IsScalarTower.toAlgHom K E M) (res K E F M) (res_comm F M)
  exact (baseChange_br_eq_zero_iff F M c).2 (triv_of _ b hb h)

end BC

theorem restrict_triv (L : Type) [Field L] [Algebra K L] [Algebra L E] [IsScalarTower K L E]
    (c : TwoCocycle K E) (h : brBaseChange K L (br c) = 0) :
    (1 : TwoCocycle L E).Cohomologous (c.restrict L) := by
  have := FiniteDimensional.right K L E
  have := IsGalois.tower_top_of_isGalois K L E
  have hr : ∀ σ, res K E L E σ = σ.restrictScalars K := fun σ ↦
    AlgEquiv.ext fun x ↦ res_comm L E σ x
  have : bc L E c = c.restrict L := TwoCocycle.ext (funext₂ fun σ τ ↦ Units.ext (by
    rw [bc_apply, hr, hr]; rfl))
  exact this ▸ (baseChange_br_eq_zero_iff L E c).1 h

theorem baseChange_br_loc [NumberField K] [NumberField E] (c : TwoCocycle K E)
    (v : HeightOneSpectrum (𝓞 K)) (h : Dies c (v.adicCompletion K)) :
    brBaseChange K (v.adicCompletion K) (br c) = 0 := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 E) v
  exact baseChange_br_of_dies _ (w.adicCompletion E) c h

end

end LayerPart.EM
