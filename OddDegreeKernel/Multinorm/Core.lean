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

public import OddDegreeKernel.Multinorm.Base
public import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Lattice
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import all OddDegreeKernel.Multinorm.Base
import all TauCeti.Algebra.AddCircle
import all TauCeti.Algebra.Algebra.Equiv
import all TauCeti.Algebra.Algebra.Subalgebra.Lattice
import all TauCeti.Algebra.Algebra.Tower
import all TauCeti.Algebra.BigOperators.Finprod
import all TauCeti.Algebra.BigOperators.Finset.Range
import all TauCeti.Algebra.BigOperators.Group.List
import all TauCeti.Algebra.BigOperators.RightInverse
import all TauCeti.Algebra.Category.FGModuleCat.Basic
import all TauCeti.Algebra.Category.Grp.FilteredColimits
import all TauCeti.Algebra.Category.ModuleCat.Quotient
import all TauCeti.Algebra.Category.ModuleCat.RatAddCircle
import all TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import all TauCeti.Algebra.Category.ModuleCat.Topology.Iso
import all TauCeti.Algebra.Category.ModuleCat.Topology.RestrictScalars
import all TauCeti.Algebra.Category.ModuleCat.Topology.Zero
import all TauCeti.Algebra.CharP.Lemmas
import all TauCeti.Algebra.CharZero.Idempotent
import all TauCeti.Algebra.Colimit.DirectLimit
import all TauCeti.Algebra.Exact.Hom
import all TauCeti.Algebra.Exact.Pi
import all TauCeti.Algebra.Group.Action.End
import all TauCeti.Algebra.Group.Conj
import all TauCeti.Algebra.Group.Hom.Instances
import all TauCeti.Algebra.Group.Hom.Lift
import all TauCeti.Algebra.Group.NormalizerQuotient.Basic
import all TauCeti.Algebra.Group.PowMonoidHom
import all TauCeti.Algebra.Group.PowerClassGroup.Basic
import all TauCeti.Algebra.Group.Subgroup.Finite
import all TauCeti.Algebra.Group.Subgroup.ModularLaw
import all TauCeti.Algebra.Group.Subgroup.Normalizer
import all TauCeti.Algebra.Group.Subgroup.Pointwise
import all TauCeti.Algebra.Group.Units.Basic
import all TauCeti.Algebra.GroupAction.Equiv
import all TauCeti.Algebra.GroupAction.OrbitRelQuotient
import all TauCeti.Algebra.GroupAction.QuotientAddGroup
import all TauCeti.Algebra.GroupAction.TypeTags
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
import all TauCeti.Algebra.Module.LocalizedModule.Lift
import all TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import all TauCeti.Algebra.Module.Torsion.Basic
import all TauCeti.Algebra.Module.ZLattice.BaseChange
import all TauCeti.Algebra.Module.ZMod.Extend
import all TauCeti.Algebra.Module.ZMod.Span.Basic
import all TauCeti.Algebra.MonoidAlgebra.Augmentation
import all TauCeti.Algebra.MonoidAlgebra.Basis
import all TauCeti.Algebra.MonoidAlgebra.MapDomain
import all TauCeti.Algebra.MonoidAlgebra.TensorProduct
import all TauCeti.Algebra.Order.Field.Basic
import all TauCeti.Algebra.Order.Group.ConvexSubgroup
import all TauCeti.Algebra.Order.Group.Subgroup
import all TauCeti.Algebra.Polynomial.XPow.SubC
import all TauCeti.Algebra.Ring.Idempotent.Basic
import all TauCeti.Algebra.Ring.Idempotent.Units
import all TauCeti.Algebra.Ring.NegOnePow
import all TauCeti.Algebra.Squarefree
import all TauCeti.Algebra.TensorProduct.BaseChange
import all TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.NthRoot
import all TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
import all TauCeti.Analysis.Normed.Field.WithAbs
import all TauCeti.Analysis.Normed.Ring.Units
import all TauCeti.Analysis.Real.PowerClasses
import all TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import all TauCeti.CategoryTheory.Action.Restriction
import all TauCeti.CategoryTheory.Exact.KernelCokernelPair
import all TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import all TauCeti.CategoryTheory.Limits.Shapes.Equalizers
import all TauCeti.CategoryTheory.Limits.Shapes.Kernels
import all TauCeti.CategoryTheory.Linear.Endomorphism
import all TauCeti.CategoryTheory.Linear.FullyFaithful
import all TauCeti.CategoryTheory.Linear.Yoneda
import all TauCeti.CategoryTheory.Monoidal.Braided.Basic
import all TauCeti.CategoryTheory.ObjectProperty
import all TauCeti.CategoryTheory.Skeletal
import all TauCeti.Data.DFinsupp.Basic
import all TauCeti.Data.Finsupp.MapDomain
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
import all TauCeti.Data.ZMod.OrderOf
import all TauCeti.Data.ZMod.Pow
import all TauCeti.Data.ZMod.TwoPowerCharacter
import all TauCeti.Data.ZMod.Units
import all TauCeti.FieldTheory.Finite.Card
import all TauCeti.FieldTheory.Finite.EulerCriterion
import all TauCeti.FieldTheory.Galois.Abelian.Basic
import all TauCeti.FieldTheory.Galois.Abelian.Maximal
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Orientation
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ProP
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import all TauCeti.FieldTheory.Galois.Complex
import all TauCeti.FieldTheory.Galois.GaloisClosure
import all TauCeti.FieldTheory.Galois.Quotient
import all TauCeti.FieldTheory.Galois.Restriction
import all TauCeti.FieldTheory.Galois.Trace
import all TauCeti.FieldTheory.GaloisCohomology.Archimedean
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.GaloisCohomology.Congr
import all TauCeti.FieldTheory.GaloisCohomology.Cyclic
import all TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import all TauCeti.FieldTheory.GaloisCohomology.Inflation
import all TauCeti.FieldTheory.GaloisCohomology.Norm
import all TauCeti.FieldTheory.GaloisCohomology.NormIndex
import all TauCeti.FieldTheory.GaloisCohomology.Solvable
import all TauCeti.FieldTheory.GaloisCohomology.Units.CoeffMap
import all TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import all TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import all TauCeti.FieldTheory.IntermediateField.Algebraic
import all TauCeti.FieldTheory.IntermediateField.Lift
import all TauCeti.FieldTheory.IntermediateField.Map
import all TauCeti.FieldTheory.IntermediateField.ScalarTower
import all TauCeti.FieldTheory.IsAlgClosed.PowerClasses
import all TauCeti.FieldTheory.IsSepClosed
import all TauCeti.FieldTheory.KrullTopology
import all TauCeti.FieldTheory.Kummer.Character
import all TauCeti.FieldTheory.Kummer.Cyclic
import all TauCeti.FieldTheory.Kummer.Degree
import all TauCeti.FieldTheory.Kummer.Extension
import all TauCeti.FieldTheory.Minpoly
import all TauCeti.GroupTheory.Abelianization.Basic
import all TauCeti.GroupTheory.Commutator
import all TauCeti.GroupTheory.Coset.Fiber
import all TauCeti.GroupTheory.DoubleCoset.Finite
import all TauCeti.GroupTheory.DoubleCoset.Orbits
import all TauCeti.GroupTheory.ExponentPrime
import all TauCeti.GroupTheory.Finiteness
import all TauCeti.GroupTheory.GroupAction.Burnside
import all TauCeti.GroupTheory.GroupAction.Closure
import all TauCeti.GroupTheory.GroupAction.ConjAct
import all TauCeti.GroupTheory.GroupAction.FixedPoints
import all TauCeti.GroupTheory.GroupAction.Free
import all TauCeti.GroupTheory.GroupAction.Norm
import all TauCeti.GroupTheory.GroupAction.PiTransport
import all TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import all TauCeti.GroupTheory.Index.Exact
import all TauCeti.GroupTheory.Index.Indicator
import all TauCeti.GroupTheory.Index.Map
import all TauCeti.GroupTheory.Index.NSmul
import all TauCeti.GroupTheory.Index.PrimePart
import all TauCeti.GroupTheory.Index.Two
import all TauCeti.GroupTheory.OrderOfElement.Basic
import all TauCeti.GroupTheory.OrderOfElement.NegOne
import all TauCeti.GroupTheory.PGroup
import all TauCeti.GroupTheory.QuotientGroup.Basic
import all TauCeti.GroupTheory.QuotientGroup.Index
import all TauCeti.GroupTheory.QuotientGroup.Map
import all TauCeti.GroupTheory.QuotientGroup.ThirdIso
import all TauCeti.GroupTheory.Schreier
import all TauCeti.GroupTheory.Solvable
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import all TauCeti.GroupTheory.Torsion
import all TauCeti.GroupTheory.Transfer.Basic
import all TauCeti.GroupTheory.TransversalWord
import all TauCeti.LinearAlgebra.Basis.SumCoords
import all TauCeti.LinearAlgebra.Charpoly.Quotient
import all TauCeti.LinearAlgebra.Dual.Divisibility
import all TauCeti.LinearAlgebra.End.Basic
import all TauCeti.LinearAlgebra.End.Centralizer
import all TauCeti.LinearAlgebra.End.LocallyNilpotent
import all TauCeti.LinearAlgebra.Graded.LinearMap
import all TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import all TauCeti.LinearAlgebra.LinearMap.Cardinality
import all TauCeti.LinearAlgebra.LinearMap.Comp
import all TauCeti.LinearAlgebra.Matrix.DetDescent
import all TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import all TauCeti.LinearAlgebra.Submodule.DirectedUnion
import all TauCeti.LinearAlgebra.TensorProduct.Basic
import all TauCeti.LinearAlgebra.TensorProduct.Basis
import all TauCeti.LinearAlgebra.TensorProduct.Hom
import all TauCeti.LinearAlgebra.TensorProduct.Quotient
import all TauCeti.LinearAlgebra.TensorProduct.Separation
import all TauCeti.LinearAlgebra.TensorProduct.Submodule
import all TauCeti.LinearAlgebra.TensorProduct.Tower
import all TauCeti.LinearAlgebra.Trace.Basic
import all TauCeti.LinearAlgebra.Trace.Exact
import all TauCeti.LinearAlgebra.Trace.Prod
import all TauCeti.Logic.Function.Basic
import all TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.CharacterCarry
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.CharacterFormula
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Congr
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Cyclic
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
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.CoprimeNorm
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Corestriction
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.DescendedInvariant
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.GaloisMaps
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.GroundNorm
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.InflationRestriction
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.InvariantKernel
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Equiv
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Hom
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Inflation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Lifting
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Map
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.NormLimitation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Reciprocity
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
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.LocalizationKernel
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Sequence
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import all TauCeti.NumberTheory.ClassFieldTheory.Global.CharacterCarry
import all TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Coefficients
import all TauCeti.NumberTheory.ClassFieldTheory.Global.CorestrictionLocalization
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.ArtinNorm
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Compositum
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Input
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.ProductFormula
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
import all TauCeti.NumberTheory.ClassFieldTheory.Global.ExponentNorms
import all TauCeti.NumberTheory.ClassFieldTheory.Global.FiniteSIdeles
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Formation
import all TauCeti.NumberTheory.ClassFieldTheory.Global.FrobeniusGeneration
import all TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FirstInequality
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.HerbrandQuotient
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Level
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Norm
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.RepNorm
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SecondInequality
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleLocalization
import all TauCeti.NumberTheory.ClassFieldTheory.Global.InfiniteIdeles
import all TauCeti.NumberTheory.ClassFieldTheory.Global.InvariantSum
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.AuxiliaryIdeles
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.AuxiliaryPlaces
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Ideles
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Index
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Norm
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LayerInvariant
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LiftIndependence
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LiftingObstruction
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
import all TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
import all TauCeti.NumberTheory.ClassFieldTheory.Global.PlacePermutation.Archimedean
import all TauCeti.NumberTheory.ClassFieldTheory.Global.PlacePermutation.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
import all TauCeti.NumberTheory.ClassFieldTheory.Global.PrescribedInvariant
import all TauCeti.NumberTheory.ClassFieldTheory.Global.PrimeDegreeDecomposition
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import all TauCeti.NumberTheory.ClassFieldTheory.Global.RelativeBrauerLocalization
import all TauCeti.NumberTheory.ClassFieldTheory.Global.SIdeles
import all TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology
import all TauCeti.NumberTheory.ClassFieldTheory.Global.SemilocalUnits
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Units
import all TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
import all TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormSubgroup
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import all TauCeti.NumberTheory.ClassFieldTheory.Local.Cyclotomic
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Norm
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ProductFormula
import all TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
import all TauCeti.NumberTheory.ClassFieldTheory.Local.Restriction
import all TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import all TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.NormSubgroup
import all TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
import all TauCeti.NumberTheory.Cyclotomic.AbsoluteGaloisGroup
import all TauCeti.NumberTheory.Cyclotomic.Adjoin
import all TauCeti.NumberTheory.Cyclotomic.Aut
import all TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import all TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
import all TauCeti.NumberTheory.Cyclotomic.Irreducible
import all TauCeti.NumberTheory.Cyclotomic.PrimePower
import all TauCeti.NumberTheory.Cyclotomic.Surjectivity
import all TauCeti.NumberTheory.DedekindDomain.RelNorm
import all TauCeti.NumberTheory.Height.NumberField
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import all TauCeti.NumberTheory.LocalField.Different.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.FractionalIdeal
import all TauCeti.NumberTheory.LocalField.Frobenius
import all TauCeti.NumberTheory.LocalField.GaloisAction
import all TauCeti.NumberTheory.LocalField.Henselian
import all TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import all TauCeti.NumberTheory.LocalField.Norm.Basic
import all TauCeti.NumberTheory.LocalField.Norm.Open
import all TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import all TauCeti.NumberTheory.LocalField.NormalBasis
import all TauCeti.NumberTheory.LocalField.Padic
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Units
import all TauCeti.NumberTheory.LocalField.RamificationGroup
import all TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import all TauCeti.NumberTheory.LocalField.Solvable
import all TauCeti.NumberTheory.LocalField.Teichmuller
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
import all TauCeti.NumberTheory.LocalField.Unramified.Coordinate
import all TauCeti.NumberTheory.LocalField.Unramified.Criterion
import all TauCeti.NumberTheory.LocalField.Unramified.Existence
import all TauCeti.NumberTheory.LocalField.Unramified.Factorization
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import all TauCeti.NumberTheory.LocalField.Unramified.Maximal
import all TauCeti.NumberTheory.LocalField.Unramified.ZHat
import all TauCeti.NumberTheory.NumberField.ArtinSymbol
import all TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
import all TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
import all TauCeti.NumberTheory.NumberField.Cyclotomic.CyclicSubextension
import all TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import all TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import all TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import all TauCeti.NumberTheory.NumberField.Cyclotomic.NormValuation
import all TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import all TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import all TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
import all TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import all TauCeti.NumberTheory.NumberField.Discriminant.Relative
import all TauCeti.NumberTheory.NumberField.FiniteGaloisIntermediateField
import all TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import all TauCeti.NumberTheory.NumberField.Frobenius.Kummer.LocalUnit
import all TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import all TauCeti.NumberTheory.NumberField.Frobenius.SplitBasis
import all TauCeti.NumberTheory.NumberField.Frobenius.Tower
import all TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
import all TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
import all TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import all TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import all TauCeti.NumberTheory.NumberField.Global.Adeles.InfiniteBaseChange
import all TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Continuity
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Galois
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
import all TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import all TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteSIdeles
import all TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import all TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import all TauCeti.NumberTheory.NumberField.Global.Ideles.InfiniteIdeles
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.LocalNorm
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Range
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Surjective
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.Subgroup
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Support
import all TauCeti.NumberTheory.NumberField.Global.Places.Basic
import all TauCeti.NumberTheory.NumberField.Global.Places.Connected
import all TauCeti.NumberTheory.NumberField.Global.Places.Height
import all TauCeti.NumberTheory.NumberField.Global.Places.PowerClasses
import all TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
import all TauCeti.NumberTheory.NumberField.Global.Places.UnitPowerClasses
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.CongruenceQuotient
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Lattice
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Residue
import all TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
import all TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.DecompositionGroup
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Tower
import all TauCeti.NumberTheory.NumberField.Kummer.LocalDegree
import all TauCeti.NumberTheory.NumberField.Kummer.LocalUnit
import all TauCeti.NumberTheory.NumberField.Kummer.Ramification
import all TauCeti.NumberTheory.NumberField.Kummer.SUnitRadical
import all TauCeti.NumberTheory.NumberField.Kummer.Unramified
import all TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Norm
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.FiniteAdele
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.InfiniteAdele
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.InfiniteGaloisAction
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.IntegralUnits
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.LocalNorm
import all TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import all TauCeti.NumberTheory.NumberField.PrimeIdeal
import all TauCeti.NumberTheory.NumberField.ResidueDegree
import all TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import all TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import all TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import all TauCeti.NumberTheory.NumberField.Units.LocalPowerClass
import all TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import all TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
import all TauCeti.NumberTheory.NumberField.UnramifiedTower
import all TauCeti.NumberTheory.Padics.HeightOneSpectrum
import all TauCeti.NumberTheory.Padics.InverseLimit
import all TauCeti.NumberTheory.Padics.PadicIntegers
import all TauCeti.NumberTheory.Padics.PrincipalUnits
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.NumberTheory.RamificationInertia.Inert
import all TauCeti.NumberTheory.RamificationInertia.Splitting
import all TauCeti.NumberTheory.RamificationInertia.Tower
import all TauCeti.NumberTheory.RamificationInertia.Unramified
import all TauCeti.NumberTheory.Supernatural
import all TauCeti.RepresentationTheory.AsModule
import all TauCeti.RepresentationTheory.Augmentation.Basic
import all TauCeti.RepresentationTheory.BaseChange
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
import all TauCeti.RepresentationTheory.GaloisDescent.Range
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
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.Pullback
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Pullback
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
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.PrimeIndex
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
import all TauCeti.RepresentationTheory.Homological.TateCohomology.DirectedUnion
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Filtration
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Finite
import all TauCeti.RepresentationTheory.Homological.TateCohomology.FiniteGeneration
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import all TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import all TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import all TauCeti.RepresentationTheory.Homological.TateCohomology.IsoCriterion
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Lattice
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Linear
import all TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.TateCohomology.NegativeCorestriction
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Augmentation
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Basic
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Pi
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Abelianization
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Basic
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Boundary
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Delta
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Positive
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Trans
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Shapiro
import all TauCeti.RepresentationTheory.Homological.TateCohomology.TrivialityCriterion
import all TauCeti.RepresentationTheory.Induction.Basic
import all TauCeti.RepresentationTheory.Induction.Character
import all TauCeti.RepresentationTheory.Induction.ClassFunction
import all TauCeti.RepresentationTheory.Induction.Conjugate
import all TauCeti.RepresentationTheory.Induction.DimensionShift
import all TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import all TauCeti.RepresentationTheory.Induction.Mackey.Basic
import all TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import all TauCeti.RepresentationTheory.Induction.Permutation
import all TauCeti.RepresentationTheory.Induction.Projection
import all TauCeti.RepresentationTheory.Induction.Restriction
import all TauCeti.RepresentationTheory.Induction.Transitivity
import all TauCeti.RepresentationTheory.Induction.TrivialSubgroup
import all TauCeti.RepresentationTheory.Intertwining
import all TauCeti.RepresentationTheory.Invariants
import all TauCeti.RepresentationTheory.Irreducible
import all TauCeti.RepresentationTheory.Lattice
import all TauCeti.RepresentationTheory.OfMulAction
import all TauCeti.RepresentationTheory.PermutationModule
import all TauCeti.RepresentationTheory.Pi.Basic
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
import all TauCeti.RingTheory.AdicCompletion.Finite
import all TauCeti.RingTheory.AdicCompletion.Pow
import all TauCeti.RingTheory.ClassGroup.Basic
import all TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegralClosure
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Power
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import all TauCeti.RingTheory.DedekindDomain.Different
import all TauCeti.RingTheory.DedekindDomain.Different.Basic
import all TauCeti.RingTheory.DedekindDomain.Different.Derivative
import all TauCeti.RingTheory.DedekindDomain.Discriminant.Basic
import all TauCeti.RingTheory.DedekindDomain.Discriminant.Ramification
import all TauCeti.RingTheory.DedekindDomain.Discriminant.Separable
import all TauCeti.RingTheory.DedekindDomain.Factorization
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Away
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Extension
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units
import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
import all TauCeti.RingTheory.DedekindDomain.Ideal.Congruence
import all TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import all TauCeti.RingTheory.DedekindDomain.Ideal.UnitsAway
import all TauCeti.RingTheory.DedekindDomain.RamificationLocus
import all TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import all TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
import all TauCeti.RingTheory.DedekindDomain.SInteger.Congruence
import all TauCeti.RingTheory.DedekindDomain.SInteger.Factorization
import all TauCeti.RingTheory.DedekindDomain.SInteger.Power
import all TauCeti.RingTheory.DedekindDomain.SInteger.Quotient
import all TauCeti.RingTheory.DedekindDomain.SInteger.Rank
import all TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
import all TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Radical
import all TauCeti.RingTheory.DedekindDomain.SInteger.Spectrum
import all TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import all TauCeti.RingTheory.DedekindDomain.SelmerGroup
import all TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
import all TauCeti.RingTheory.FractionalIdeal.Operations
import all TauCeti.RingTheory.Frobenius.PowerResidue
import all TauCeti.RingTheory.Henselian.Teichmuller
import all TauCeti.RingTheory.Ideal.CoprimeCoset
import all TauCeti.RingTheory.Ideal.GoingUp
import all TauCeti.RingTheory.Ideal.Inertia
import all TauCeti.RingTheory.Ideal.Norm.AbsNorm
import all TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import all TauCeti.RingTheory.KrullSchmidt.Indecomposable
import all TauCeti.RingTheory.LocalRing.Basic
import all TauCeti.RingTheory.LocalRing.Monogenic
import all TauCeti.RingTheory.LocalRing.Pointwise
import all TauCeti.RingTheory.LocalRing.RamificationGroup
import all TauCeti.RingTheory.LocalRing.RingHom
import all TauCeti.RingTheory.Localization.DenIdeal
import all TauCeti.RingTheory.Localization.FiniteDimensional
import all TauCeti.RingTheory.Norm.Archimedean
import all TauCeti.RingTheory.Norm.CharpolyRev
import all TauCeti.RingTheory.Norm.Complex
import all TauCeti.RingTheory.Norm.Congruence
import all TauCeti.RingTheory.Norm.Equiv
import all TauCeti.RingTheory.Norm.Henselian
import all TauCeti.RingTheory.Norm.Quotient
import all TauCeti.RingTheory.NormTrace.BaseChange
import all TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import all TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import all TauCeti.RingTheory.Polynomial.Distinguished
import all TauCeti.RingTheory.PowerBasis
import all TauCeti.RingTheory.RamificationInertia.Bijective
import all TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import all TauCeti.RingTheory.RamificationInertia.Unramified
import all TauCeti.RingTheory.RootsOfUnity.Action
import all TauCeti.RingTheory.RootsOfUnity.Adjoin
import all TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import all TauCeti.RingTheory.RootsOfUnity.Basic
import all TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import all TauCeti.RingTheory.RootsOfUnity.Finite
import all TauCeti.RingTheory.RootsOfUnity.Henselian
import all TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import all TauCeti.RingTheory.RootsOfUnity.LocalRing
import all TauCeti.RingTheory.RootsOfUnity.PowFiber
import all TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import all TauCeti.RingTheory.RootsOfUnity.ZMod
import all TauCeti.RingTheory.Semisimple.DoubleCentralizer
import all TauCeti.RingTheory.Semisimple.Schur
import all TauCeti.RingTheory.SimpleModule.Basic
import all TauCeti.RingTheory.TensorProduct.Finite
import all TauCeti.RingTheory.Trace.QuotientPow
import all TauCeti.RingTheory.Valuation.Center
import all TauCeti.RingTheory.Valuation.CharacteristicGroup
import all TauCeti.RingTheory.Valuation.Continuous.Basic
import all TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import all TauCeti.RingTheory.Valuation.Discrete.Normalize
import all TauCeti.RingTheory.Valuation.UnitGroup
import all TauCeti.RingTheory.Valuation.ValuativeRel.Action
import all TauCeti.RingTheory.Valuation.ValueGroupTransport
import all TauCeti.RingTheory.ZMod.UnitsTwoPow
import all TauCeti.SetTheory.Cardinal.Finite
import all TauCeti.Topology.Algebra.Algebra.Norm
import all TauCeti.Topology.Algebra.ConstMulAction
import all TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import all TauCeti.Topology.Algebra.ContinuousMulEquiv
import all TauCeti.Topology.Algebra.Group.Basic
import all TauCeti.Topology.Algebra.Group.ClosedSubgroup
import all TauCeti.Topology.Algebra.Group.Connected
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
import all TauCeti.Topology.Algebra.Module.ModuleTopology
import all TauCeti.Topology.Algebra.Module.Quotient
import all TauCeti.Topology.Algebra.Monoid
import all TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng
import all TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace
import all TauCeti.Topology.Algebra.RestrictedProduct.Units
import all TauCeti.Topology.Algebra.Ring.Ideal
import all TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import all TauCeti.Topology.CompactOpen
import all TauCeti.Topology.Compactness.Compact
import all TauCeti.Topology.Compactness.InverseSystem
import all TauCeti.Topology.ConnectedComponents
import all TauCeti.Topology.ContinuousMap.LocallyConstant
import all TauCeti.Topology.Discrete
import all TauCeti.Topology.Homotopy.Path
import all TauCeti.Topology.LocallyConstant.Compact
import all TauCeti.Topology.PathComponent
import all TauCeti.Topology.Separation.InvFunOn
import all TauCeti.Topology.UnitInterval

/-! # The binorm principle for a cyclic extension of odd prime degree and a Galois extension, with control above `m`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false
-- Removes the `ext` attribute of `TauCeti.AlgebraicGeometry.WeilDivisor.ext`.
attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped TensorProduct AdicCompletionExtension

namespace Inputs.MN

noncomputable section

/-- Ideles. -/
abbrev Idl (K : Type) [Field K] [NumberField K] : Type := IdeleGroup (𝓞 K) K

/-- Idele classes. -/
abbrev Cls (K : Type) [Field K] [NumberField K] : Type := IdeleClassGroup (𝓞 K) K

section One

variable {K : Type} [Field K] [NumberField K]

/-- The principal idele. -/
abbrev pr : Kˣ →* Idl K := IdeleGroup.unitEmbedding (𝓞 K) K

/-- The local component of a global unit. -/
abbrev lc (v : Pl K) (x : Kˣ) : (v.adicCompletion K)ˣ :=
  Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x

theorem valued_alg (v : Pl K) (x : K) : Valued.v (algebraMap K (v.adicCompletion K) x) = vl v x :=
  valuedAdicCompletion_eq_valuation' v x

theorem coord_pr (v : Pl K) (x : Kˣ) : v.ideleFiniteCoord (pr x) = lc v x :=
  ideleFiniteCoord_unitEmbedding v x

theorem valued_lc (v : Pl K) (x : Kˣ) : Valued.v (lc v x : v.adicCompletion K) = vl v x :=
  valued_alg v x

theorem valued_lc_sub_one (v : Pl K) (x : Kˣ) :
    Valued.v ((lc v x : v.adicCompletion K) - 1) = vl v ((x : K) - 1) := by
  rw [← coord_pr]; exact valued_ideleFiniteCoord_unitEmbedding_sub_one v x

/-- Restriction of an idele to a finite set of finite places. -/
theorem exists_restrict (x : Idl K) (S : Finset (Pl K)) [DecidableEq (Pl K)] :
    ∃ y z : Idl K, z * y = x ∧
      (∀ v, v.ideleFiniteCoord y = if v ∈ S then v.ideleFiniteCoord x else 1) ∧
      (∀ v, v.ideleFiniteCoord z = if v ∈ S then 1 else v.ideleFiniteCoord x) ∧
      ∀ w : InfinitePlace K, w.ideleInfiniteCoord y = 1 := by
  classical
  obtain ⟨y, z, h, h1, h2, h3, -⟩ := NumberField.IdeleGroup.exists_mul_eq_coord_ite x S ∅
  exact ⟨y, z, h, h1, h2, fun w ↦ by simpa using h3 w⟩

/-- A modulus supported above `m` that is at least as deep as `m ^ k`. -/
theorem exists_modulus {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    ∃ 𝔪 : Modulus K, 𝔪.infinitePart = ∅ ∧ (∀ v : Pl K, v.asIdeal ∣ 𝔪.finitePart → Abv m v) ∧
      ∀ v : Pl K, Abv m v → v.asIdeal ∣ 𝔪.finitePart ∧
        exp (-(𝔪.exponent v : ℤ)) ≤ vl v (m : K) ^ k := by
  classical
  obtain ⟨j, hj⟩ := exists_bound (abvSet K m) (fun v j ↦ exp (-(j : ℤ)) ≤ vl v (m : K) ^ k)
    (fun v a b hab h ↦ le_trans (exp_le_exp.2 (by omega)) h)
    fun v _ ↦ exists_exp_neg_le (pow_ne_zero _ (vl_natCast_ne_zero v hm))
  let 𝔪 : Modulus K :=
    { finitePart := ∏ v ∈ abvSet K m, v.asIdeal ^ (j + 1)
      finitePart_ne_bot := by
        rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
        exact fun v _ ↦ pow_ne_zero _ (by simpa using v.ne_bot)
      infinitePart := ∅ }
  refine ⟨𝔪, rfl, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨w, hw, hvw⟩ := (Prime.dvd_finsetProd_iff v.prime _).1 hv
    have := v.prime.dvd_of_dvd_pow hvw
    have heq : v = w := HeightOneSpectrum.ext
      ((w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd this)).symm)
    exact heq ▸ (mem_abvSet hm).1 hw
  · have hv' := (mem_abvSet hm).2 hv
    have hd : v.asIdeal ^ (j + 1) ∣ 𝔪.finitePart := Finset.dvd_prod_of_mem _ hv'
    have he := (Modulus.pow_dvd_finitePart_iff_le_exponent 𝔪 v).1 hd
    exact ⟨(dvd_pow_self _ (Nat.succ_ne_zero j)).trans hd,
      le_trans (exp_le_exp.2 (by omega)) (hj v hv')⟩

/-- Sufficiently deep units are `n`-th powers above `m`. -/
theorem exists_pow_of_nr {m n : ℕ} (hm : m ≠ 0) (hn0 : n ≠ 0) :
    ∃ k : ℕ, ∀ c : Kˣ, Nr m k (c : K) → ∀ v : Pl K, Abv m v →
      lc v c ∈ (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range := by
  obtain ⟨k, hk⟩ := exists_bound (abvSet K m) (fun v k ↦ ∀ c : Kˣ, Nr m k (c : K) →
      lc v c ∈ (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range)
    (fun v a b hab h c hc ↦ h c (hc.mono hab)) fun v hv ↦ by
      have hv' := (mem_abvSet hm).1 hv
      let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      have hn : (n : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.2 hn0
      set e := natCastValuation (v.adicCompletion K) n hn with he
      have hle := unitFiltration_le_range_powMonoidHom hn (i := e + 1) fun p hp hpK hpn ↦
        natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn (Nat.lt_succ_self _) hp hpK hpn
      obtain ⟨k, hk⟩ := exists_pow_le hv' (b := exp (-((e + 1 + e : ℕ) : ℤ))) exp_ne_zero
      refine ⟨k + 1, fun c hc ↦ hle ((mem_unitFiltration_adicCompletion_iff v).2 ⟨?_, ?_⟩)⟩
      · rw [valued_lc]; exact hc.unit (by omega) hv'
      · rw [valued_lc_sub_one]; exact ((hc.mono (Nat.le_succ k)) v hv').trans hk
  exact ⟨k, fun c hc v hv ↦ hk v ((mem_abvSet hm).2 hv) c hc⟩

end One

section Two

variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- Local norms at `v`. -/
abbrev LN (v : Pl F) : Subgroup (v.adicCompletion F)ˣ :=
  (Algebra.normUnits (v.adicCompletion F) (S := v.adicCompletion F ⊗[F] L)).range

/-- `L/F` is unramified at some place above `v`. -/
def Unr (v : Pl F) : Prop :=
  ∃ w : {w : Pl L // w.asIdeal.LiesOver v.asIdeal}, Algebra.IsUnramifiedAt (𝓞 F) w.1.asIdeal

/-- `L` embeds in `F_v`. -/
def Spl (v : Pl F) : Prop := Nonempty (L →ₐ[F] v.adicCompletion F)

/-- The idele norm. -/
abbrev iN : Idl L →* Idl F := (ideleNormMap F L).toMonoidHom

/-- The idele class norm. -/
abbrev cN : Cls L →* Cls F := (ideleClassNormMap F L).toMonoidHom

variable {F L}

theorem pow_mem_LN (v : Pl F) (a : (v.adicCompletion F)ˣ) :
    a ^ Module.finrank F L ∈ LN F L v :=
  Algebra.range_powMonoidHom_le_range_normUnits_baseChange F L _ ⟨a, rfl⟩

/-- Deep units are local norms above `m`. -/
theorem exists_mem_LN {m : ℕ} (hm : m ≠ 0) :
    ∃ k : ℕ, ∀ c : Fˣ, Nr m k (c : F) → ∀ v : Pl F, Abv m v → lc v c ∈ LN F L v := by
  obtain ⟨k, hk⟩ := exists_pow_of_nr (K := F) hm (Module.finrank_pos (R := F) (M := L)).ne'
  refine ⟨k, fun c hc v hv ↦ ?_⟩
  obtain ⟨a, ha⟩ := hk c hc v hv
  rw [← ha]; exact pow_mem_LN v a

theorem mem_LN_of_unr {v : Pl F} (h : Unr F L v) {a : (v.adicCompletion F)ˣ}
    (ha : Valued.v (a : v.adicCompletion F) = 1) : a ∈ LN F L v := by
  obtain ⟨u, hu, -⟩ := exists_unit_preimages_of_isUnramifiedAt F L v a ha h
  exact (mem_range_normUnits_adicCompletion_iff F L v a).2 ⟨u, hu⟩

theorem mem_LN_of_spl {v : Pl F} (h : Spl F L v) (a : (v.adicCompletion F)ˣ) : a ∈ LN F L v := by
  obtain ⟨φ⟩ := h
  obtain ⟨w, hw, φ', -⟩ := exists_algHom_adicCompletion_eq L v φ
  refine mem_range_normUnits_adicCompletion_of_finrank_eq_one F L v ⟨⟨w, hw⟩, ?_⟩ a
  have hb : Function.Bijective φ' := ⟨φ'.toRingHom.injective, fun y ↦ ⟨algebraMap _ _ y, φ'.commutes y⟩⟩
  rw [(AlgEquiv.ofBijective φ' hb).toLinearEquiv.finrank_eq, Module.finrank_self]

theorem mem_range_iN (hL : Odd (Module.finrank F L)) {x : Idl F}
    (h : ∀ v : Pl F, v.ideleFiniteCoord x ∈ LN F L v) : x ∈ (iN F L).range := by
  refine (mem_range_ideleNormMap_iff F L x).2 ⟨h, fun w ↦ ?_⟩
  set a := w.ideleInfiniteCoord x
  have hp := Algebra.range_powMonoidHom_le_range_normUnits_baseChange F L w.Completion
  have h2 : a ^ 2 ∈ (Algebra.normUnits w.Completion (S := w.Completion ⊗[F] L)).range :=
    hp (InfinitePlace.Completion.mem_range_powMonoidHom Module.finrank_pos.ne' _ fun hw ↦ by
      rw [Units.val_pow_eq_pow_val, map_pow]
      exact (sq_nonneg _).lt_of_ne (pow_ne_zero _ ((map_ne_zero _).2 a.ne_zero)).symm)
  obtain ⟨r, hr⟩ := hL
  have h3 := hp ⟨a, rfl⟩
  rw [powMonoidHom_apply, hr, pow_succ, pow_mul] at h3
  exact (Subgroup.mul_mem_cancel_left _ (pow_mem h2 r)).1 h3

theorem mem_range_iN_of_one {x : Idl F}
    (h : ∀ v : Pl F, v.ideleFiniteCoord x ∈ LN F L v)
    (hi : ∀ w : InfinitePlace F, w.ideleInfiniteCoord x = 1) : x ∈ (iN F L).range :=
  (mem_range_ideleNormMap_iff F L x).2 ⟨h, fun w ↦ by rw [hi]; exact one_mem _⟩

theorem finite_not_unr : {v : Pl F | ¬ Unr F L v}.Finite := by
  refine (Filter.eventually_cofinite.1 (eventually_isUnramifiedAt_liesOver F L)).subset
    fun v hv h ↦ hv ?_
  obtain ⟨w, hw⟩ := exists_above L v
  exact ⟨⟨w, hw⟩, h _⟩

theorem isCyclic_of_prime [IsGalois F L] (hL : (Module.finrank F L).Prime) :
    IsCyclic (L ≃ₐ[F] L) :=
  have : Fact (Module.finrank F L).Prime := ⟨hL⟩
  isCyclic_of_prime_card (p := Module.finrank F L) (IsGalois.card_aut_eq_finrank F L)

theorem isAbelianGalois_of_isCyclic [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] :
    IsAbelianGalois F L :=
  { is_comm := ⟨fun x y ↦ (IsCyclic.commGroup (α := L ≃ₐ[F] L)).mul_comm x y⟩ }

theorem hasse [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] (hL : Odd (Module.finrank F L)) {c : Fˣ}
    (h : ∀ v : Pl F, lc v c ∈ LN F L v) : ∃ a : Lˣ, Algebra.normUnits F a = c :=
  (cyclicHasseNorm F L c).2 (mem_range_iN hL fun v ↦ by rw [coord_pr]; exact h v)

theorem index_cN [IsAbelianGalois F L] : (cN F L).range.index = Module.finrank F L :=
  card_ideleClassNormQuotient F L

theorem coord_iN_eq_one {v : Pl F} {x : Idl L}
    (h : ∀ w : Pl L, w.asIdeal.LiesOver v.asIdeal → w.ideleFiniteCoord x = 1) :
    v.ideleFiniteCoord (iN F L x) = 1 := by
  change v.ideleFiniteCoord (ideleNormMap F L x) = 1
  rw [ideleFiniteCoord_ideleNormMap]
  exact finprod_eq_one_of_forall_eq_one fun w ↦ by rw [h w.1 w.2, map_one]

theorem coord_iN_congr {v : Pl F} {x y : Idl L}
    (h : ∀ w : Pl L, w.asIdeal.LiesOver v.asIdeal → w.ideleFiniteCoord x = w.ideleFiniteCoord y) :
    v.ideleFiniteCoord (iN F L x) = v.ideleFiniteCoord (iN F L y) := by
  change v.ideleFiniteCoord (ideleNormMap F L x) = v.ideleFiniteCoord (ideleNormMap F L y)
  rw [ideleFiniteCoord_ideleNormMap, ideleFiniteCoord_ideleNormMap]
  exact finprod_congr fun w ↦ by rw [h w.1 w.2]

theorem iN_pr (a : Lˣ) : iN F L (pr a) = pr (Algebra.normUnits F a) :=
  ideleNormMap_unitEmbedding F L a

theorem exists_of_cN {x : Idl F} (h : (x : Cls F) ∈ (cN F L).range) :
    ∃ (b : Fˣ) (j : Idl L), x = pr b * iN F L j := by
  obtain ⟨c, hc⟩ := h
  induction c using QuotientGroup.induction_on with
  | H j =>
    change ideleClassNormMap F L j = _ at hc
    rw [ideleClassNormMap_mk] at hc
    obtain ⟨b, hb⟩ := QuotientGroup.eq_iff_div_mem.1 hc.symm
    exact ⟨b, j, by rw [show pr b = _ from hb]; exact (div_mul_cancel _ _).symm⟩

/-- Correcting by a global element so that the idele norm is close to `1` above `m`. -/
theorem exists_corr {m : ℕ} (hm : m ≠ 0) (k : ℕ) (j : Idl L) :
    ∃ e : Lˣ, ∀ v : Pl F, Abv m v →
      Valued.v ((v.ideleFiniteCoord (iN F L (pr e * j))⁻¹ : v.adicCompletion F) - 1) ≤
        vl v (m : F) ^ k := by
  classical
  obtain ⟨𝔪, -, -, h𝔪⟩ := exists_modulus (K := F) hm k
  obtain ⟨𝔫, h𝔫⟩ := exists_ideleCongruenceSubgroup_le_of_isOpen
    ((ideleCongruenceSubgroup 𝔪).comap (iN F L))
    ((isOpen_ideleCongruenceSubgroup 𝔪).preimage (continuous_ideleNormMap F L))
  obtain ⟨𝔫', -, -, h𝔫'⟩ := exists_modulus (K := L) hm 1
  obtain ⟨e, he⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup (𝔫.lcm 𝔫') (j)
  obtain ⟨y, -, -, hy, -, hyi⟩ := exists_restrict (pr e * j) (abvSet L m)
  have hy2 : y ∈ ideleCongruenceSubgroup 𝔫 := by
    refine ⟨fun v _ ↦ ?_, fun v hv ↦ ?_, fun w _ ↦ ?_⟩
    · rw [hy]; split_ifs with h
      · exact ideleCongrOneSubgroup.valued_ideleFiniteCoord_eq_one he
          ((h𝔫' v ((mem_abvSet hm).1 h)).1.trans (Modulus.dvd_iff.1 (Modulus.dvd_lcm_right 𝔫 𝔫')).1)
      · simp
    · rw [hy]; split_ifs with h
      · exact (ideleCongrOneSubgroup_antitone (Modulus.dvd_lcm_left 𝔫 𝔫') he).1 v hv
      · simp
    · rw [hyi]; simp
  have hy3 : (iN F L y)⁻¹ ∈ ideleCongruenceSubgroup 𝔪 := inv_mem (h𝔫 hy2)
  refine ⟨e, fun v hv ↦ ?_⟩
  rw [map_inv, ← coord_iN_congr (x := y) fun w hw ↦ ?_]
  rw [← map_inv]
  · exact (ideleCongruenceSubgroup.valued_ideleFiniteCoord_sub_one_le hy3).trans (h𝔪 v hv).2
  · rw [hy, if_pos ((mem_abvSet hm).2 ((abv_liesOver v w).2 hv))]

end Two

/-! ### The group-theoretic core -/

theorem core_group {G H : Type*} [Group G] [Group H] (f : H →* G) (A : Subgroup G)
    (B : Subgroup H) (hB : B.index.Prime) (hBA : B.map f ≤ A) (hne : ¬ f.range ≤ A) {x : H}
    (hx : f x ∈ A) : x ∈ B := by
  have hle : B ≤ A.comap f := Subgroup.map_le_iff_le_comap.1 hBA
  rcases (Nat.dvd_prime hB).1 (Subgroup.index_dvd_of_le hle) with h | h
  · refine absurd ?_ hne
    rintro _ ⟨y, rfl⟩
    exact (Subgroup.index_eq_one.1 h ▸ Subgroup.mem_top y : y ∈ A.comap f)
  · have : (A.comap f).FiniteIndex := ⟨h ▸ hB.ne_zero⟩
    rwa [Subgroup.eq_of_index_dvd_index hle (h ▸ dvd_rfl)]

/-! ### The binorm theorem -/

section Main

variable {F K M E : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [Field M] [NumberField M] [Algebra F M] [Field E] [NumberField E] [Algebra F E]
  [Algebra K E] [Algebra M E] [IsScalarTower F K E] [IsScalarTower F M E]

variable (K) in
/-- The places outside `m` where `c` need not be a local norm from `K`. -/
def bad (m : ℕ) (c : Fˣ) : Finset (Pl F) :=
  open Classical in ((finite_not_unr (F := F) (L := K)).union
    (finite_not_unit c.ne_zero)).toFinset.filter fun v ↦ ¬ Abv m v

theorem mem_bad {m : ℕ} {c : Fˣ} {v : Pl F} :
    v ∈ bad K m c ↔ ¬ Abv m v ∧ ¬ (Unr F K v ∧ vl v (c : F) = 1) := by
  simp only [bad, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq]
  tauto

theorem cN_comp (x : Cls E) : cN F M (cN M E x) = cN F E x :=
  DFunLike.congr_fun (ideleClassNormMap_comp F M E) x

theorem cN_comp' (x : Cls E) : cN F K (cN K E x) = cN F E x :=
  DFunLike.congr_fun (ideleClassNormMap_comp F K E) x

/-- **Binorm principle.** -/
theorem binorm [IsAbelianGalois F K] [IsGalois F M] [IsAbelianGalois M E] {m k : ℕ}
    (hm : m ≠ 0) (hK : (Module.finrank F K).Prime) (hodd : Odd (Module.finrank F K))
    (hE : (Module.finrank M E).Prime) (hne : IsEmpty (K →ₐ[F] M))
    {c : Fˣ} (hc : ∀ v : Pl F, Abv m v → lc v c ∈ LN F K v)
    (hg : ∀ v ∈ bad K m c, Spl F M v) :
    ∃ (a : Kˣ) (b : Mˣ), Algebra.normUnits F a * Algebra.normUnits F b = c ∧ Nr m k (b : M) := by
  classical
  have := isCyclic_of_prime hK
  let T : Finset (Pl F) := bad K m c
  have hgood : ∀ v, ¬ Abv m v → v ∉ T → Unr F K v ∧ vl v (c : F) = 1 := fun v hv hvT ↦ by
    by_contra h; exact hvT (mem_bad.2 ⟨hv, h⟩)
  obtain ⟨y, z, hyz, hy, hz, hyi⟩ := exists_restrict (pr c) T
  have hzK : z ∈ (iN F K).range := mem_range_iN hodd fun v ↦ by
    rw [hz]; split_ifs with hvT
    · exact one_mem _
    rw [coord_pr]
    by_cases hv : Abv m v
    · exact hc v hv
    · exact mem_LN_of_unr (hgood v hv hvT).1 (by rw [valued_lc]; exact (hgood v hv hvT).2)
  obtain ⟨i0, hi0⟩ : y ∈ (iN F M).range := mem_range_iN_of_one (fun v ↦ by
    rw [hy]; split_ifs with hvT
    · exact mem_LN_of_spl (hg v hvT) _
    · exact one_mem _) hyi
  let TM : Finset (Pl M) := (primesAbove_finite (𝓞 F) (𝓞 M) T.finite_toSet).toFinset
  have hTM : ∀ w : Pl M, w ∈ TM ↔ w.under (𝓞 F) ∈ T := fun w ↦ by
    simp [TM, mem_primesAbove_iff]
  obtain ⟨i, -, -, hi, -, -⟩ := exists_restrict i0 TM
  have hi1 : ∀ v : Pl F, v ∉ T → ∀ w : Pl M, w.asIdeal.LiesOver v.asIdeal →
      w.ideleFiniteCoord i = 1 := fun v hv w hw ↦ by
    rw [hi, if_neg (by rwa [hTM, under_eq_iff_liesOver.2 hw])]
  have hiy : ∀ v : Pl F, v.ideleFiniteCoord (iN F M i) = v.ideleFiniteCoord y := fun v ↦ by
    by_cases hv : v ∈ T
    · rw [← hi0]
      exact coord_iN_congr fun w hw ↦ by
        rw [hi, if_pos (by rwa [hTM, under_eq_iff_liesOver.2 hw])]
    · rw [coord_iN_eq_one (hi1 v hv), hy, if_neg hv]
  have hcls : ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] (x : Idl F),
      x ∈ (iN F L).range → (x : Cls F) ∈ (cN F L).range := by
    rintro L _ _ _ _ ⟨x, rfl⟩
    exact ⟨x, ideleClassNormMap_mk x⟩
  have hdiff : ((iN F M i / y : Idl F) : Cls F) ∈ (cN F K).range :=
    hcls K _ (mem_range_iN hodd fun v ↦ by rw [map_div, hiy, div_self']; exact one_mem _)
  have hyK : (y : Cls F) ∈ (cN F K).range := by
    have h1 : ((pr c : Idl F) : Cls F) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨c, rfl⟩
    rw [← hyz, QuotientGroup.mk_mul, mul_eq_one_iff_eq_inv'] at h1
    rw [h1]; exact inv_mem (hcls K z hzK)
  have hiK : cN F M (i : Cls M) ∈ (cN F K).range := by
    change ideleClassNormMap F M (i : Cls M) ∈ _
    rw [ideleClassNormMap_mk]
    have := mul_mem hdiff hyK
    rwa [← QuotientGroup.mk_mul, div_mul_cancel] at this
  have hiE : (i : Cls M) ∈ (cN M E).range := by
    refine core_group (cN F M) (cN F K).range (cN M E).range (by rw [index_cN]; exact hE) ?_
      (fun h ↦ hne.false ((range_ideleClassNormMap_le_iff_nonempty_algHom M K).1 h).some) hiK
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    exact ⟨_, (cN_comp' e).trans (cN_comp e).symm⟩
  obtain ⟨b, j, hbj⟩ := exists_of_cN hiE
  obtain ⟨e, he⟩ := exists_corr (F := M) hm k j
  obtain ⟨b', hb'⟩ : ∃ b', b' = b / Algebra.normUnits M e := ⟨_, rfl⟩
  have hb'i : pr b' = i / iN M E (pr e * j) := by
    rw [hb', map_div, ← iN_pr, hbj, map_mul, mul_comm (iN M E (pr e)), div_mul_eq_div_div,
      mul_div_cancel_right]
  have hnr : Nr m k (b' : M) := fun w hw ↦ by
    have hwT : w.under (𝓞 F) ∉ T := fun h ↦ (mem_bad.1 h).1 ((abv_under w).2 hw)
    rw [← valued_lc_sub_one, ← coord_pr, hb'i, map_div, hi1 _ hwT w inferInstance, one_div]
    rw [← map_inv]; exact he w hw
  obtain ⟨a, ha⟩ := hasse hodd (c := c / Algebra.normUnits F b') fun v ↦ by
    have hcoord : lc v (c / Algebra.normUnits F b') =
        v.ideleFiniteCoord z * (v.ideleFiniteCoord (iN F M (iN M E (pr e * j)))) := by
      rw [← coord_pr, map_div, ← iN_pr, hb'i, map_div, map_div, map_div, hiy, ← hyz, map_mul,
        div_div_eq_mul_div, mul_div_assoc, mul_assoc, mul_div_cancel]
    rw [hcoord]
    refine mul_mem ?_ ?_
    · obtain ⟨z', rfl⟩ := hzK; exact mem_range_normUnits_ideleFiniteCoord_ideleNormMap F K z' v
    · have : iN F M (iN M E (pr e * j)) = iN F K (iN K E (pr e * j)) :=
        (DFunLike.congr_fun (ideleNormMap_comp F M E) _).trans
          (DFunLike.congr_fun (ideleNormMap_comp F K E) _).symm
      rw [this]; exact mem_range_normUnits_ideleFiniteCoord_ideleNormMap F K _ v
  exact ⟨a, b', by rw [ha, div_mul_cancel], hnr⟩

end Main

end

end Inputs.MN
