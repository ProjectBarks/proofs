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

public import OddDegreeKernel.Kummer.KumGroup
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
public import TauCeti.NumberTheory.NumberField.Kummer.Ramification
public import TauCeti.GroupTheory.Abelianization.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import all TauCeti.Algebra.AddCircle
import all TauCeti.Algebra.Algebra.Equiv
import all TauCeti.Algebra.Algebra.NatCast
import all TauCeti.Algebra.BigOperators.Finset.Range
import all TauCeti.Algebra.BigOperators.Group.List
import all TauCeti.Algebra.Category.Grp.FilteredColimits
import all TauCeti.Algebra.Category.ModuleCat.Quotient
import all TauCeti.Algebra.Category.ModuleCat.RatAddCircle
import all TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import all TauCeti.Algebra.Category.ModuleCat.Topology.Iso
import all TauCeti.Algebra.Category.ModuleCat.Topology.RestrictScalars
import all TauCeti.Algebra.Category.ModuleCat.Topology.Zero
import all TauCeti.Algebra.CharP.Lemmas
import all TauCeti.Algebra.CharP.LocalRing
import all TauCeti.Algebra.CharZero.Idempotent
import all TauCeti.Algebra.Exact.Hom
import all TauCeti.Algebra.Group.Conj
import all TauCeti.Algebra.Group.Hom.Instances
import all TauCeti.Algebra.Group.Hom.Lift
import all TauCeti.Algebra.Group.NormalizerQuotient.Basic
import all TauCeti.Algebra.Group.Pi.Finset
import all TauCeti.Algebra.Group.PowMonoidHom
import all TauCeti.Algebra.Group.PowerClassGroup.Basic
import all TauCeti.Algebra.Group.Subgroup.Finite
import all TauCeti.Algebra.Group.Subgroup.FiniteFiltration
import all TauCeti.Algebra.Group.Subgroup.Ker
import all TauCeti.Algebra.Group.Subgroup.Map
import all TauCeti.Algebra.Group.Subgroup.ModularLaw
import all TauCeti.Algebra.Group.Subgroup.Pointwise
import all TauCeti.Algebra.Group.Subgroup.ZPowers
import all TauCeti.Algebra.Group.Units.Basic
import all TauCeti.Algebra.GroupAction.AlgHom
import all TauCeti.Algebra.GroupAction.Equiv
import all TauCeti.Algebra.GroupAction.OrbitRelQuotient
import all TauCeti.Algebra.GroupAction.QuotientAddGroup
import all TauCeti.Algebra.GroupAction.TypeTags
import all TauCeti.Algebra.GroupWithZero.Range
import all TauCeti.Algebra.GroupWithZero.Units.Basic
import all TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
import all TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
import all TauCeti.Algebra.Homology.Ext.ProjectiveResolution
import all TauCeti.Algebra.Homology.HomologicalComplex.Basic
import all TauCeti.Algebra.Homology.HomologySequenceLemmas
import all TauCeti.Algebra.Homology.Linear
import all TauCeti.Algebra.Homology.LinearYoneda
import all TauCeti.Algebra.Homology.ModuleCat.Basic
import all TauCeti.Algebra.Homology.Opposite
import all TauCeti.Algebra.Homology.ShortComplex.Biproduct
import all TauCeti.Algebra.Homology.ShortComplex.FunctorEquivalence
import all TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import all TauCeti.Algebra.Homology.ShortComplex.ShortExact
import all TauCeti.Algebra.Module.CharacterModule
import all TauCeti.Algebra.Module.Equiv.Basic
import all TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import all TauCeti.Algebra.Module.Torsion.Basic
import all TauCeti.Algebra.Module.ZMod.Extend
import all TauCeti.Algebra.MonoidAlgebra.Augmentation
import all TauCeti.Algebra.MonoidAlgebra.Basis
import all TauCeti.Algebra.MonoidAlgebra.MapDomain
import all TauCeti.Algebra.MonoidAlgebra.TensorProduct
import all TauCeti.Algebra.Order.Floor.Div
import all TauCeti.Algebra.Order.Group.ConvexSubgroup
import all TauCeti.Algebra.Order.Group.Subgroup
import all TauCeti.Algebra.Order.Ring.Units
import all TauCeti.Algebra.Polynomial.XPow.SubC
import all TauCeti.Algebra.Ring.Action.End
import all TauCeti.Algebra.Ring.Idempotent.Basic
import all TauCeti.Algebra.Ring.Idempotent.Units
import all TauCeti.Algebra.Ring.NegOnePow
import all TauCeti.Algebra.Ring.Subgroup
import all TauCeti.Analysis.Normed.Field.WithAbs
import all TauCeti.Analysis.Normed.Ring.Units
import all TauCeti.Analysis.Normed.Ring.WithAbs
import all TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import all TauCeti.CategoryTheory.Action.Restriction
import all TauCeti.CategoryTheory.Exact.KernelCokernelPair
import all TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import all TauCeti.CategoryTheory.Limits.Shapes.Equalizers
import all TauCeti.CategoryTheory.Limits.Shapes.Kernels
import all TauCeti.CategoryTheory.Linear.FullyFaithful
import all TauCeti.CategoryTheory.Linear.Yoneda
import all TauCeti.CategoryTheory.Monoidal.Braided.Basic
import all TauCeti.CategoryTheory.Skeletal
import all TauCeti.Data.Finset.Pi
import all TauCeti.Data.Finsupp.MapDomain
import all TauCeti.Data.Int.WithZero
import all TauCeti.Data.Nat.Carry
import all TauCeti.Data.Nat.ExactDivisor
import all TauCeti.Data.Nat.Factorization.MulDvd
import all TauCeti.Data.Nat.GCD
import all TauCeti.Data.Nat.Prime.Basic
import all TauCeti.Data.Setoid.Basic
import all TauCeti.Data.ZMod.Divisibility
import all TauCeti.Data.ZMod.ExactDivisor
import all TauCeti.Data.ZMod.FinEquiv
import all TauCeti.Data.ZMod.IntUnitsPower
import all TauCeti.Data.ZMod.Units
import all TauCeti.FieldTheory.Galois.Abelian.Basic
import all TauCeti.FieldTheory.Galois.Abelian.Maximal
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.DecompositionRestrict
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import all TauCeti.FieldTheory.Galois.Complex
import all TauCeti.FieldTheory.Galois.FixedField
import all TauCeti.FieldTheory.Galois.IsGaloisGroup
import all TauCeti.FieldTheory.Galois.Quotient
import all TauCeti.FieldTheory.Galois.Restriction
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.GaloisCohomology.Congr
import all TauCeti.FieldTheory.GaloisCohomology.Cyclic
import all TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import all TauCeti.FieldTheory.GaloisCohomology.Inflation
import all TauCeti.FieldTheory.GaloisCohomology.Norm
import all TauCeti.FieldTheory.GaloisCohomology.Solvable
import all TauCeti.FieldTheory.GaloisCohomology.Units.CoeffMap
import all TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import all TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import all TauCeti.FieldTheory.IntermediateField.Algebraic
import all TauCeti.FieldTheory.IntermediateField.Lift
import all TauCeti.FieldTheory.IntermediateField.Map
import all TauCeti.FieldTheory.IsSepClosed
import all TauCeti.FieldTheory.KrullTopology
import all TauCeti.FieldTheory.Kummer.Character
import all TauCeti.FieldTheory.Kummer.Cyclic
import all TauCeti.FieldTheory.Kummer.Extension
import all TauCeti.FieldTheory.Minpoly
import all TauCeti.FieldTheory.Normal.Embeddings
import all TauCeti.GroupTheory.Abelianization.Basic
import all TauCeti.GroupTheory.Commutator
import all TauCeti.GroupTheory.Coset.Basic
import all TauCeti.GroupTheory.GroupAction.ConjAct
import all TauCeti.GroupTheory.GroupAction.FixedPoints
import all TauCeti.GroupTheory.GroupAction.Free
import all TauCeti.GroupTheory.GroupAction.Norm
import all TauCeti.GroupTheory.GroupAction.PiTransport
import all TauCeti.GroupTheory.GroupAction.Transitive
import all TauCeti.GroupTheory.Index.Basic
import all TauCeti.GroupTheory.Index.Exact
import all TauCeti.GroupTheory.Index.Indicator
import all TauCeti.GroupTheory.Index.Map
import all TauCeti.GroupTheory.Index.NSmul
import all TauCeti.GroupTheory.Index.PrimePart
import all TauCeti.GroupTheory.Index.Two
import all TauCeti.GroupTheory.OrderOfElement.Basic
import all TauCeti.GroupTheory.PGroup
import all TauCeti.GroupTheory.QuotientGroup.Basic
import all TauCeti.GroupTheory.QuotientGroup.Index
import all TauCeti.GroupTheory.QuotientGroup.KerEquiv
import all TauCeti.GroupTheory.QuotientGroup.Map
import all TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import all TauCeti.GroupTheory.QuotientGroup.ThirdIso
import all TauCeti.GroupTheory.Schreier
import all TauCeti.GroupTheory.Solvable
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import all TauCeti.GroupTheory.Torsion
import all TauCeti.GroupTheory.Transfer.Basic
import all TauCeti.GroupTheory.TransversalWord
import all TauCeti.LinearAlgebra.Basis.SumCoords
import all TauCeti.LinearAlgebra.Charpoly.Quotient
import all TauCeti.LinearAlgebra.End.Basic
import all TauCeti.LinearAlgebra.End.Centralizer
import all TauCeti.LinearAlgebra.End.LocallyNilpotent
import all TauCeti.LinearAlgebra.Graded.LinearMap
import all TauCeti.LinearAlgebra.LinearMap.Cardinality
import all TauCeti.LinearAlgebra.Matrix.Block
import all TauCeti.LinearAlgebra.Pi
import all TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import all TauCeti.LinearAlgebra.Submodule.DirectedUnion
import all TauCeti.LinearAlgebra.TensorProduct.Basic
import all TauCeti.LinearAlgebra.TensorProduct.Basis
import all TauCeti.LinearAlgebra.TensorProduct.Separation
import all TauCeti.LinearAlgebra.Trace.Basic
import all TauCeti.LinearAlgebra.Trace.Exact
import all TauCeti.LinearAlgebra.Trace.Pi
import all TauCeti.LinearAlgebra.Trace.Prod
import all TauCeti.Logic.Equiv.Pi
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Congr
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Formation
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.InfinitePlace
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.LayerInvariant
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.OpenSubgroup
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Restriction
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.UnitsLayer
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified
import all TauCeti.NumberTheory.ClassFieldTheory.ClassField
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.AbelianLayer
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.AbsoluteArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Character
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.ClassFormation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.CoefficientMap
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Conjugation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Corestriction
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.GaloisMaps
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.GroundNorm
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.InflationRestriction
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Equiv
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Hom
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Inflation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Map
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.NormLimitation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Refinement
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Restriction
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.ArtinLowDegree
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Conjugation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Corestriction
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Cup
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.DegreeZero
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.GenericCorestriction
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Inflation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Naturality
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Restriction
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Theorem
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.TrivialRestrictionTrans
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.TrivialLayer
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
import all TauCeti.NumberTheory.ClassFieldTheory.Local.Restriction
import all TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import all TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.NormSubgroup
import all TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
import all TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import all TauCeti.NumberTheory.LegendreSymbol.Frobenius
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import all TauCeti.NumberTheory.LocalField.Different.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.FractionalIdeal
import all TauCeti.NumberTheory.LocalField.Frobenius
import all TauCeti.NumberTheory.LocalField.GaloisAction
import all TauCeti.NumberTheory.LocalField.Henselian
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import all TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import all TauCeti.NumberTheory.LocalField.NatCastValuation
import all TauCeti.NumberTheory.LocalField.Norm.Basic
import all TauCeti.NumberTheory.LocalField.Norm.Open
import all TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import all TauCeti.NumberTheory.LocalField.NormalBasis
import all TauCeti.NumberTheory.LocalField.NormalizedValuation
import all TauCeti.NumberTheory.LocalField.NormedField
import all TauCeti.NumberTheory.LocalField.Padic
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import all TauCeti.NumberTheory.LocalField.RamificationGroup
import all TauCeti.NumberTheory.LocalField.RamificationIndex
import all TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import all TauCeti.NumberTheory.LocalField.Solvable
import all TauCeti.NumberTheory.LocalField.Teichmuller
import all TauCeti.NumberTheory.LocalField.Uniformizer
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import all TauCeti.NumberTheory.LocalField.UnitFiltration.GaloisAction
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import all TauCeti.NumberTheory.LocalField.UnitFiltration.HerbrandQuotient
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Lattice
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Map
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import all TauCeti.NumberTheory.LocalField.UnitFiltration.ProP
import all TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import all TauCeti.NumberTheory.LocalField.UnitFiltration.TateCohomology
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Unramified
import all TauCeti.NumberTheory.LocalField.UnitFiltration.ValuationSequence
import all TauCeti.NumberTheory.LocalField.UnitsDecomposition
import all TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import all TauCeti.NumberTheory.LocalField.Unramified.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Coordinate
import all TauCeti.NumberTheory.LocalField.Unramified.Criterion
import all TauCeti.NumberTheory.LocalField.Unramified.Existence
import all TauCeti.NumberTheory.LocalField.Unramified.Factorization
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Maximal
import all TauCeti.NumberTheory.LocalField.Unramified.ZHat
import all TauCeti.NumberTheory.NumberField.ArtinSymbol
import all TauCeti.NumberTheory.NumberField.AutomorphismAction
import all TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
import all TauCeti.NumberTheory.NumberField.FixedField
import all TauCeti.NumberTheory.NumberField.Frobenius
import all TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import all TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import all TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import all TauCeti.NumberTheory.NumberField.Frobenius.Tower
import all TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.DecompositionGroup
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Tower
import all TauCeti.NumberTheory.NumberField.IntegralSqrt
import all TauCeti.NumberTheory.NumberField.Kummer.LocalUnit
import all TauCeti.NumberTheory.NumberField.Kummer.Ramification
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import all TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import all TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import all TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import all TauCeti.NumberTheory.NumberField.UnramifiedTower
import all TauCeti.NumberTheory.Padics.InverseLimit
import all TauCeti.NumberTheory.Padics.PadicIntegers
import all TauCeti.NumberTheory.Padics.PadicValNat
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.NumberTheory.RamificationInertia.Galois
import all TauCeti.NumberTheory.RamificationInertia.SeparableDegree
import all TauCeti.NumberTheory.RamificationInertia.Splitting
import all TauCeti.NumberTheory.RamificationInertia.Tower
import all TauCeti.NumberTheory.Supernatural
import all TauCeti.RepresentationTheory.AsModule
import all TauCeti.RepresentationTheory.Augmentation.Basic
import all TauCeti.RepresentationTheory.Character.Basic
import all TauCeti.RepresentationTheory.CharacterTable.ClassFunction
import all TauCeti.RepresentationTheory.Coinduced
import all TauCeti.RepresentationTheory.Coinvariants
import all TauCeti.RepresentationTheory.Continuous.Coinduced
import all TauCeti.RepresentationTheory.Continuous.Invariants
import all TauCeti.RepresentationTheory.Continuous.Restriction
import all TauCeti.RepresentationTheory.Continuous.Subrepresentation
import all TauCeti.RepresentationTheory.Continuous.TopRep.EqToHom
import all TauCeti.RepresentationTheory.Continuous.TopRep.Res
import all TauCeti.RepresentationTheory.Continuous.TopRep.RestrictScalars
import all TauCeti.RepresentationTheory.Coset
import all TauCeti.RepresentationTheory.Cyclic.Norm
import all TauCeti.RepresentationTheory.FDRep.Basic
import all TauCeti.RepresentationTheory.FiniteIndex
import all TauCeti.RepresentationTheory.Finsupp
import all TauCeti.RepresentationTheory.FreeOfBasis
import all TauCeti.RepresentationTheory.Homological.Augmentation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CarryCocycle
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CochainComparison
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CocycleComparison
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Discrete
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Exact
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Functor
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Transitivity
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ComparisonDegreeTwo
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.DegreeOne
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.DegreeTwo
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transitivity
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.TrivialF2
import all TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import all TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.Basic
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
import all TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Invariants
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Map.DegreeTwo
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Canonical
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import all TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialF2
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Topology
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Coinduced
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Restriction
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Solvable
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Augmentation
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
import all TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import all TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Abelianization
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Delta
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Naturality
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Trans
import all TauCeti.RepresentationTheory.Homological.Resolution
import all TauCeti.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Character
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Coinduced
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.GroupCohomology
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.GroupHomology
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.LowDegree
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Corestriction.ConnectingMap
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Corestriction.Naturality
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Associativity
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.ChangeOfGroup
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Character
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.CharacterCarry
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Corestriction
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Cyclic
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.DegreeZero
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Functoriality
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedComm
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Product
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Restriction.AllDegrees
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Restriction.Basic
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateTheorem
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TrivialInt
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.ZeroLeft
import all TauCeti.RepresentationTheory.Homological.TateCohomology.DimensionShift
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Filtration
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Finite
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import all TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import all TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import all TauCeti.RepresentationTheory.Homological.TateCohomology.IsoCriterion
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Linear
import all TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.TateCohomology.NegativeCorestriction
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Abelianization
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Basic
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Boundary
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Delta
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Positive
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Trans
import all TauCeti.RepresentationTheory.Homological.TateCohomology.TrivialityCriterion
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
import all TauCeti.RepresentationTheory.QuotSMulTop
import all TauCeti.RepresentationTheory.Quotient
import all TauCeti.RepresentationTheory.RelativeNorm
import all TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import all TauCeti.RepresentationTheory.Rep.OfMulAction
import all TauCeti.RepresentationTheory.Rep.Subrepresentation
import all TauCeti.RepresentationTheory.Rep.TensorInvariant
import all TauCeti.RepresentationTheory.Rep.TensorShortExact
import all TauCeti.RepresentationTheory.Rep.Trivial
import all TauCeti.RepresentationTheory.RestrictScalars
import all TauCeti.RepresentationTheory.Simple.Basic
import all TauCeti.RepresentationTheory.Subrepresentation
import all TauCeti.RingTheory.AdicCompletion.Pi
import all TauCeti.RingTheory.AdicCompletion.Pow
import all TauCeti.RingTheory.AdjoinRoot.Basic
import all TauCeti.RingTheory.AdjoinRoot.Factors
import all TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all TauCeti.RingTheory.DedekindDomain.Different
import all TauCeti.RingTheory.DedekindDomain.Different.Basic
import all TauCeti.RingTheory.DedekindDomain.Different.Derivative
import all TauCeti.RingTheory.DedekindDomain.Factorization
import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import all TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import all TauCeti.RingTheory.DedekindDomain.PrimesAbove
import all TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import all TauCeti.RingTheory.DiscreteValuationRing.Basic
import all TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
import all TauCeti.RingTheory.Frobenius
import all TauCeti.RingTheory.Henselian.Basic
import all TauCeti.RingTheory.Henselian.Teichmuller
import all TauCeti.RingTheory.Ideal.Inertia
import all TauCeti.RingTheory.Ideal.LiesOver
import all TauCeti.RingTheory.Ideal.Operations
import all TauCeti.RingTheory.Ideal.PrimesOver
import all TauCeti.RingTheory.Ideal.RamificationGroup
import all TauCeti.RingTheory.KrullSchmidt.Indecomposable
import all TauCeti.RingTheory.LocalRing.Basic
import all TauCeti.RingTheory.LocalRing.Localization
import all TauCeti.RingTheory.LocalRing.Pointwise
import all TauCeti.RingTheory.LocalRing.RamificationGroup
import all TauCeti.RingTheory.Norm.CharpolyRev
import all TauCeti.RingTheory.Norm.Complex
import all TauCeti.RingTheory.Norm.Equiv
import all TauCeti.RingTheory.Norm.Henselian
import all TauCeti.RingTheory.Norm.Quotient
import all TauCeti.RingTheory.Norm.Units
import all TauCeti.RingTheory.NormTrace.BaseChange
import all TauCeti.RingTheory.NormTrace.Pi
import all TauCeti.RingTheory.Polynomial.Factors
import all TauCeti.RingTheory.PowerBasis
import all TauCeti.RingTheory.Regular.Pair
import all TauCeti.RingTheory.RootsOfUnity.Action
import all TauCeti.RingTheory.RootsOfUnity.Adjoin
import all TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import all TauCeti.RingTheory.RootsOfUnity.Basic
import all TauCeti.RingTheory.RootsOfUnity.Finite
import all TauCeti.RingTheory.RootsOfUnity.Henselian
import all TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import all TauCeti.RingTheory.RootsOfUnity.LocalRing
import all TauCeti.RingTheory.RootsOfUnity.ZMod
import all TauCeti.RingTheory.Semisimple.DoubleCentralizer
import all TauCeti.RingTheory.Semisimple.Schur
import all TauCeti.RingTheory.SimpleModule.Basic
import all TauCeti.RingTheory.Subring.Torsion
import all TauCeti.RingTheory.TensorProduct.Finite
import all TauCeti.RingTheory.Trace.QuotientPow
import all TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import all TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import all TauCeti.RingTheory.Unramified.AlgEquiv
import all TauCeti.RingTheory.Unramified.LocalRing
import all TauCeti.RingTheory.Valuation.AbsoluteValue
import all TauCeti.RingTheory.Valuation.CharacteristicGroup
import all TauCeti.RingTheory.Valuation.Continuous.Basic
import all TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import all TauCeti.RingTheory.Valuation.Discrete.Order
import all TauCeti.RingTheory.Valuation.Orthogonality
import all TauCeti.RingTheory.Valuation.RingEquiv
import all TauCeti.RingTheory.Valuation.RootMonic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Action
import all TauCeti.RingTheory.Valuation.ValuativeRel.Basic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Extension
import all TauCeti.RingTheory.Valuation.ValueGroupTransport
import all TauCeti.SetTheory.Cardinal.Finite
import all TauCeti.Topology.Algebra.ConstMulAction
import all TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import all TauCeti.Topology.Algebra.ContinuousMulEquiv
import all TauCeti.Topology.Algebra.Group.Basic
import all TauCeti.Topology.Algebra.Group.ClosedSubgroup
import all TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import all TauCeti.Topology.Algebra.Group.ContinuousAut.Characteristic
import all TauCeti.Topology.Algebra.Group.FiniteQuotients
import all TauCeti.Topology.Algebra.Group.GeneratingTuples
import all TauCeti.Topology.Algebra.Group.Generation
import all TauCeti.Topology.Algebra.Group.LocallyConstant
import all TauCeti.Topology.Algebra.Group.Neighborhood
import all TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import all TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import all TauCeti.Topology.Algebra.Group.OpenSubgroup.TopologicallyFinitelyGenerated
import all TauCeti.Topology.Algebra.Group.Profinite.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.Completion
import all TauCeti.Topology.Algebra.Group.Profinite.FiniteQuotients
import all TauCeti.Topology.Algebra.Group.Profinite.Generation
import all TauCeti.Topology.Algebra.Group.Profinite.Hopfian
import all TauCeti.Topology.Algebra.Group.Profinite.Index.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.Limit
import all TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
import all TauCeti.Topology.Algebra.Group.Profinite.Order
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.Order
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.Product
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup
import all TauCeti.Topology.Algebra.Group.Profinite.Rank
import all TauCeti.Topology.Algebra.Group.Profinite.Section
import all TauCeti.Topology.Algebra.Group.Profinite.Sylow.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.Sylow.Commutative
import all TauCeti.Topology.Algebra.Group.Profinite.Sylow.Containment
import all TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence
import all TauCeti.Topology.Algebra.Group.Profinite.Sylow.Functoriality
import all TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ZHat.Component
import all TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
import all TauCeti.Topology.Algebra.Group.Profinite.ZHat.PadicInt
import all TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow
import all TauCeti.Topology.Algebra.Group.Profinite.ZHat.Ring
import all TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod
import all TauCeti.Topology.Algebra.Group.Quotient.Basic
import all TauCeti.Topology.Algebra.Group.Quotient.Section
import all TauCeti.Topology.Algebra.Group.Shear
import all TauCeti.Topology.Algebra.Group.Subgroup
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
import all TauCeti.Topology.Algebra.Group.TransversalWord
import all TauCeti.Topology.Algebra.Group.Units
import all TauCeti.Topology.Algebra.GroupAction.Discrete
import all TauCeti.Topology.Algebra.GroupAction.FixedPoints
import all TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete
import all TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import all TauCeti.Topology.Algebra.GroupAction.TypeTags
import all TauCeti.Topology.Algebra.IsUniformGroup.Defs
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import all TauCeti.Topology.Algebra.Module.Quotient
import all TauCeti.Topology.Algebra.Monoid
import all TauCeti.Topology.Algebra.Ring.Ideal
import all TauCeti.Topology.Algebra.Star.Completion
import all TauCeti.Topology.Algebra.UniformRing
import all TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import all TauCeti.Topology.Algebra.Valued.WithVal
import all TauCeti.Topology.CompactOpen
import all TauCeti.Topology.Compactness.Compact
import all TauCeti.Topology.Compactness.InverseSystem
import all TauCeti.Topology.ContinuousMap.LocallyConstant
import all TauCeti.Topology.Discrete
import all TauCeti.Topology.LocallyConstant.Compact
import all TauCeti.Topology.Separation.InvFunOn

/-! Local norms from a Kummer extension of prime degree. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

open NumberField IsDedekindDomain TauCeti TauCeti.ClassFieldTheory
open scoped AdicCompletionExtension Pointwise

namespace CoverPart.Kum

noncomputable section

/-- Finite places. -/
abbrev Place (k : Type) [Field k] [NumberField k] : Type := HeightOneSpectrum (𝓞 k)

/-- The completion at a finite place. -/
abbrev Kv {k : Type} [Field k] [NumberField k] (v : Place k) : Type := v.adicCompletion k

variable {k : Type} [Field k] [NumberField k]

/-- The additive valuation. -/
def ordv (v : Place k) (x : k) : ℤ := -WithZero.log (v.valuation k x)

/-- `ord_v x ≥ n`. -/
def OrdGe (v : Place k) (n : ℤ) (x : k) : Prop := v.valuation k x ≤ WithZero.exp (-n)

/-- `x` is a `q`-th power in `k_v`. -/
def LocPow (q : ℕ) (v : Place k) (x : k) : Prop := ∃ y : Kv v, y ^ q = algebraMap k (Kv v) x

/-- The image of a global unit at a finite place. -/
def loc (v : Place k) : kˣ →* (Kv v)ˣ := Units.map (algebraMap k (Kv v)).toMonoidHom

theorem coe_loc (v : Place k) (x : kˣ) : (loc v x : Kv v) = algebraMap k (Kv v) x := rfl

theorem valued_alg (v : Place k) (x : k) :
    Valued.v (algebraMap k (Kv v) x) = v.valuation k x := by
  simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    _root_.Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

theorem valued_ne (v : Place k) (x : (Kv v)ˣ) : Valued.v (x : Kv v) ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr x.ne_zero

/-- The logarithm of the valuation. -/
def lg (v : Place k) : (Kv v)ˣ →* Multiplicative ℤ where
  toFun x := .ofAdd (WithZero.log (Valued.v (x : Kv v)))
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, map_mul, WithZero.log_mul (valued_ne v x) (valued_ne v y)]; rfl

theorem lg_apply (v : Place k) (x : (Kv v)ˣ) :
    (lg v x).toAdd = WithZero.log (Valued.v (x : Kv v)) := rfl

theorem lg_eq_zero_iff (v : Place k) (x : (Kv v)ˣ) :
    (lg v x).toAdd = 0 ↔ Valued.v (x : Kv v) = 1 := by
  rw [lg_apply]
  constructor
  · intro h; rw [← WithZero.exp_log (valued_ne v x), h]; rfl
  · intro h; rw [h]; rfl

theorem lg_loc (v : Place k) (x : kˣ) : (lg v (loc v x)).toAdd = -ordv v x := by
  rw [lg_apply, coe_loc, valued_alg, ordv, neg_neg]

theorem locPow_iff (q : ℕ) (hq : q ≠ 0) (v : Place k) (x : kˣ) :
    LocPow q v x ↔ loc v x ∈ (powMonoidHom q : (Kv v)ˣ →* (Kv v)ˣ).range := by
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hq] at hy
      exact (loc v x).ne_zero hy.symm
    exact ⟨Units.mk0 y hy0, Units.ext (by simpa [coe_loc] using hy)⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa [coe_loc] using congrArg Units.val hy⟩

theorem exists_unif (v : Place k) : ∃ π : (Kv v)ˣ, (lg v π).toAdd = 1 := by
  obtain ⟨x, hx⟩ := v.valuation_surjective k (WithZero.exp (1 : ℤ))
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; exact WithZero.exp_ne_zero hx.symm
  exact ⟨loc v (Units.mk0 x hx0), by rw [lg_apply, coe_loc, valued_alg]; simp [hx]⟩

variable {L : Type} [Field L] [NumberField L] [_root_.Algebra k L] [IsAbelianGalois k L]

/-- At a place where `q ∤ ord a`, the local norm group has index `q` and contains an
element of valuation prime to `q`. -/
theorem local_facts {q : ℕ} (hq : q.Prime) (hL : Module.finrank k L = q) {a : kˣ} {s : L}
    (hs : s ^ q = algebraMap k L a) (v : Place k) (hv : ¬ (q : ℤ) ∣ ordv v a) :
    (localArtinAt k L v).ker.index = q ∧ (∀ g, g ^ q ∈ (localArtinAt k L v).ker) ∧
      ∃ c ∈ (localArtinAt k L v).ker, ¬ (q : ℤ) ∣ (lg v c).toAdd := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 L) v
  set v := HeightOneSpectrum.under (𝓞 k) w
  have hker : (localArtinAt k L v).ker = normGroup (Kv v) (w.adicCompletion L) := by
    ext x; exact localArtinAt_eq_one_iff_mem_normGroup v w x
  have ha : ¬ (q : ℤ) ∣ (lg v (loc v a)).toAdd := by rwa [lg_loc, dvd_neg]
  set t := algebraMap L (w.adicCompletion L) s with ht
  have htq : t ^ q = algebraMap (Kv v) (w.adicCompletion L) (loc v a) := by
    rw [ht, ← map_pow, hs, coe_loc, v.algebraMap_adicCompletionExtension_algebraMap w]
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne_zero, eq_comm, map_eq_zero] at htq
    exact (loc v a).ne_zero htq
  have hd : Module.finrank (Kv v) (w.adicCompletion L) = q := by
    have hdvd : Module.finrank (Kv v) (w.adicCompletion L) ∣ q := by
      rw [← hL, ← IsGalois.card_aut_eq_finrank k L,
        ← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w]
      exact Subgroup.card_subgroup_dvd_card _
    refine ((Nat.dvd_prime hq).mp hdvd).resolve_left fun h1 => ha ?_
    obtain ⟨y, hy⟩ := (Module.Free.bijective_algebraMap_of_finrank_eq_one h1).2 t
    have hyq : y ^ q = loc v a :=
      (algebraMap (Kv v) (w.adicCompletion L)).injective (by rw [map_pow, hy, htq])
    rw [lg_apply, ← hyq, map_pow, WithZero.log_pow]
    simp
  rw [hker]
  refine ⟨by rw [index_normGroup_of_isMulCommutative, hd], fun g => ?_,
    TauCeti.Algebra.normUnits (Kv v) (Units.mk0 t ht0), normUnits_mem_normGroup _ _ _, ?_⟩
  · simpa [hd] using pow_finrank_mem_normGroup (L := w.adicCompletion L) g
  · have hpow : (Units.mk0 t ht0) ^ q =
        Units.map (algebraMap (Kv v) (w.adicCompletion L) : Kv v →* w.adicCompletion L)
          (loc v a) := Units.ext (by simpa using htq)
    have h := congrArg (fun z => (lg v (TauCeti.Algebra.normUnits (Kv v) z)).toAdd) hpow
    simp only [TauCeti.Algebra.normUnits_unitsMap_algebraMap, hd, map_pow, toAdd_pow,
      nsmul_eq_mul] at h
    rwa [mul_left_cancel₀ (by exact_mod_cast hq.ne_zero) h]

/-- A unit non-norm at a place where `q ∤ ord a`. -/
theorem exists_nonnorm {q : ℕ} (hq : q.Prime) (hL : Module.finrank k L = q) {a : kˣ} {s : L}
    (hs : s ^ q = algebraMap k L a) (v : Place k) (hv : ¬ (q : ℤ) ∣ ordv v a) :
    ∃ u : (Kv v)ˣ, (lg v u).toAdd = 0 ∧ localArtinAt k L v u ≠ 1 := by
  obtain ⟨hi, hN, c, hc, hcq⟩ := local_facts hq hL hs v hv
  obtain ⟨π, hπ⟩ := exists_unif v
  obtain ⟨x, hx⟩ : ∃ x, x ∉ (localArtinAt k L v).ker := by
    by_contra! h
    rw [(Subgroup.eq_top_iff' _).mpr h, Subgroup.index_top] at hi
    exact hq.one_lt.ne hi
  obtain ⟨u, hu0, hu⟩ := exists_unit_rep hq (lg v) hπ _ hN hc hcq x
  refine ⟨u, hu0, fun h => hx ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, h, one_mul, inv_eq_one] at hu
  exact hu

/-- At a tame place where `q ∤ ord a`, unit norms are `q`-th powers. -/
theorem pow_of_norm {q : ℕ} (hq : q.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ q)
    (hL : Module.finrank k L = q) {a : kˣ} {s : L}
    (hs : s ^ q = algebraMap k L a) (v : Place k) (htame : (q : 𝓞 k) ∉ v.asIdeal)
    (hv : ¬ (q : ℤ) ∣ ordv v a) {u : (Kv v)ˣ} (hu0 : (lg v u).toAdd = 0)
    (hu : localArtinAt k L v u = 1) :
    u ∈ (powMonoidHom q : (Kv v)ˣ →* (Kv v)ˣ).range := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨hi, hN, c, hc, hcq⟩ := local_facts hq hL hs v hv
  refine mem_pow_of_mem hq (lg v) _ hN hi ?_ hc hcq hu hu0
  have h := card_powerClasses_of_isUnit
    ((v.isUnit_natCast_integer_adicCompletion_iff (K := k) q).mpr htame)
  rwa [(hζ.map_of_injective (algebraMap k (Kv v)).injective).card_rootsOfUnity] at h

/-- At a tame place where `a` is a unit and no `q`-th power, norms have valuation divisible
by `q`. -/
theorem dvd_of_norm {q : ℕ} (hq : q.Prime) (hL : Module.finrank k L = q) {a : kˣ} {s : L}
    (hs : s ^ q = algebraMap k L a) (v : Place k) (htame : (q : 𝓞 k) ∉ v.asIdeal)
    (ha : v.valuation k a = 1) (hna : ¬ LocPow q v a) {c : (Kv v)ˣ}
    (hc : localArtinAt k L v c = 1) : (q : ℤ) ∣ (lg v c).toAdd := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have hadj : IntermediateField.adjoin k {s} = ⊤ := by
    have := IntermediateField.isSimpleOrder_of_finrank_prime k L (hL ▸ hq)
    refine (eq_bot_or_eq_top _).resolve_left fun h => hna ?_
    rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
    obtain ⟨y, rfl⟩ := h
    rw [← map_pow] at hs
    exact ⟨algebraMap k _ y, by rw [← map_pow, (algebraMap k L).injective hs]⟩
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 L) v
  set v := HeightOneSpectrum.under (𝓞 k) w
  have := TauCeti.NumberField.isUnramifiedIn_of_pow_eq_of_valuation_eq_one hadj hs htame ha
    w.asIdeal inferInstance inferInstance
  have hker : (localArtinAt k L v).ker = normGroup (Kv v) (w.adicCompletion L) := by
    ext x; exact localArtinAt_eq_one_iff_mem_normGroup v w x
  have htq : algebraMap L (w.adicCompletion L) s ^ q =
      algebraMap (Kv v) (w.adicCompletion L) (loc v a) := by
    rw [← map_pow, hs, coe_loc, v.algebraMap_adicCompletionExtension_algebraMap w]
  have hd : Module.finrank (Kv v) (w.adicCompletion L) = q := by
    have hdvd : Module.finrank (Kv v) (w.adicCompletion L) ∣ q := by
      rw [← hL, ← IsGalois.card_aut_eq_finrank k L,
        ← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w]
      exact Subgroup.card_subgroup_dvd_card _
    refine ((Nat.dvd_prime hq).mp hdvd).resolve_left fun h1 => hna ?_
    obtain ⟨y, hy⟩ := (Module.Free.bijective_algebraMap_of_finrank_eq_one h1).2
      (algebraMap L (w.adicCompletion L) s)
    exact ⟨y, (algebraMap (Kv v) (w.adicCompletion L)).injective (by rw [map_pow, hy, htq]; rfl)⟩
  obtain ⟨π, hπ⟩ := exists_unif v
  refine dvd_of_mem hq (lg v) hπ (localArtinAt k L v).ker (fun g => ?_) ?_ (fun u hu => ?_) hc
  · rw [hker]; simpa [hd] using pow_finrank_mem_normGroup (L := w.adicCompletion L) g
  · rw [hker, index_normGroup_of_isMulCommutative, hd]
  · refine localArtinAt_eq_one_of_normalizedValuation_eq_one v w ?_
    rw [normalizedValuation_eq_one_iff]
    exact ((ValuativeRel.isEquiv (ValuativeRel.valuation (Kv v))
      (Valued.v : Valuation (Kv v) (WithZero (Multiplicative ℤ)))).eq_one_iff_eq_one).mpr
      ((lg_eq_zero_iff v u).mp hu)

/-- Above a real place where `a < 0`, some element has nontrivial local Artin symbol. -/
theorem exists_nonnorm_real {a : k} {s : L} (hs : s ^ 2 = algebraMap k L a)
    (v : InfinitePlace k) (hv : v.IsReal) (ha : (v.embedding a).re < 0) :
    ∃ u : v.Completionˣ, infiniteLocalArtinAt k L v u ≠ 1 := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  have hram : w.IsRamified k := by
    refine InfinitePlace.isRamified_iff.mpr ⟨InfinitePlace.not_isReal_iff_isComplex.mp ?_, hv⟩
    intro hw
    rw [InfinitePlace.comap_embedding_of_isReal _ hv, RingHom.comp_apply, ← hs, map_pow,
      ← InfinitePlace.embedding_of_isReal_apply hw, ← Complex.ofReal_pow,
      Complex.ofReal_re] at ha
    exact ha.not_ge (sq_nonneg _)
  have hmem : Group.Abelianization.of (NumberField.complexConjugationAt k w hram) ∈
      (infiniteLocalArtinAt k L (w.comap (algebraMap k L))).range := by
    rw [range_infiniteLocalArtinAt _ w]
    exact ⟨_, NumberField.complexConjugationAt_mem_stabilizer k w hram, rfl⟩
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, fun h => NumberField.complexConjugationAt_ne_one k w hram ?_⟩
  exact Group.Abelianization.of_injective (by rw [← hu, h, map_one])

end

end CoverPart.Kum
