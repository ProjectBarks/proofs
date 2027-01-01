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

public import OddDegreeKernel.Brauer.Br
public import OddDegreeKernel.Brauer.Alg
public import TauCeti.NumberTheory.ClassFieldTheory.Global.InvariantSum
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import all OddDegreeKernel.Brauer.Br
import all OddDegreeKernel.Brauer.Alg
import all TauCeti.Algebra.Algebra.Equiv
import all TauCeti.Algebra.Algebra.Tower
import all TauCeti.Algebra.BigOperators.Finprod
import all TauCeti.Algebra.BigOperators.Finset.Range
import all TauCeti.Algebra.Category.FGModuleCat.Basic
import all TauCeti.Algebra.Category.ModuleCat.Quotient
import all TauCeti.Algebra.Category.ModuleCat.RatAddCircle
import all TauCeti.Algebra.Category.ModuleCat.Topology.Iso
import all TauCeti.Algebra.Category.ModuleCat.Topology.Zero
import all TauCeti.Algebra.CharP.Lemmas
import all TauCeti.Algebra.CharZero.Idempotent
import all TauCeti.Algebra.Colimit.DirectLimit
import all TauCeti.Algebra.Exact.Pi
import all TauCeti.Algebra.Group.Conj
import all TauCeti.Algebra.Group.ForwardDiff
import all TauCeti.Algebra.Group.PowMonoidHom
import all TauCeti.Algebra.Group.PowerClassGroup.Basic
import all TauCeti.Algebra.Group.Subgroup.ModularLaw
import all TauCeti.Algebra.Group.Subgroup.Normalizer
import all TauCeti.Algebra.GroupWithZero.Units.Basic
import all TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
import all TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
import all TauCeti.Algebra.Homology.Ext.ProjectiveResolution
import all TauCeti.Algebra.Homology.HomologySequenceLemmas
import all TauCeti.Algebra.Homology.Linear
import all TauCeti.Algebra.Homology.LinearYoneda
import all TauCeti.Algebra.Homology.ModuleCat.Basic
import all TauCeti.Algebra.Homology.Opposite
import all TauCeti.Algebra.Module.CharacterModule
import all TauCeti.Algebra.Module.LocalizedModule.Lift
import all TauCeti.Algebra.Module.ZLattice.BaseChange
import all TauCeti.Algebra.Module.ZMod.Span.Basic
import all TauCeti.Algebra.MonoidAlgebra.Augmentation
import all TauCeti.Algebra.Order.Field.Basic
import all TauCeti.Algebra.Order.Group.ConvexSubgroup
import all TauCeti.Algebra.Order.Group.Subgroup
import all TauCeti.Algebra.Order.Ring.Units
import all TauCeti.Algebra.Polynomial.XPow.SubC
import all TauCeti.Algebra.Ring.Idempotent.Basic
import all TauCeti.Algebra.Ring.Idempotent.Units
import all TauCeti.Algebra.Ring.NegOnePow
import all TauCeti.Algebra.Squarefree
import all TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.NthRoot
import all TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
import all TauCeti.Analysis.AbsoluteValue.Equivalence
import all TauCeti.Analysis.Normed.Field.WithAbs
import all TauCeti.Analysis.Normed.Ring.Basic
import all TauCeti.Analysis.Normed.Ring.Ultra
import all TauCeti.Analysis.Normed.Ring.Units
import all TauCeti.Analysis.Normed.Ring.WithAbs
import all TauCeti.Analysis.Real.PowerClasses
import all TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import all TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import all TauCeti.CategoryTheory.Linear.Yoneda
import all TauCeti.CategoryTheory.Monoidal.Braided.Basic
import all TauCeti.CategoryTheory.ObjectProperty
import all TauCeti.Data.DFinsupp.Basic
import all TauCeti.Data.Nat.Carry
import all TauCeti.Data.Nat.ExactDivisor
import all TauCeti.Data.Nat.GCD
import all TauCeti.Data.Nat.Prime.Basic
import all TauCeti.Data.ZMod.Divisibility
import all TauCeti.Data.ZMod.ExactDivisor
import all TauCeti.Data.ZMod.FinEquiv
import all TauCeti.Data.ZMod.OrderOf
import all TauCeti.Data.ZMod.Pow
import all TauCeti.Data.ZMod.TwoPowerCharacter
import all TauCeti.Data.ZMod.Units
import all TauCeti.FieldTheory.Finite.Card
import all TauCeti.FieldTheory.Finite.EulerCriterion
import all TauCeti.FieldTheory.Galois.Abelian.Basic
import all TauCeti.FieldTheory.Galois.Abelian.Maximal
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Orientation
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ProP
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import all TauCeti.FieldTheory.Galois.Complex
import all TauCeti.FieldTheory.Galois.GaloisClosure
import all TauCeti.FieldTheory.Galois.Trace
import all TauCeti.FieldTheory.GaloisCohomology.Archimedean
import all TauCeti.FieldTheory.GaloisCohomology.Congr
import all TauCeti.FieldTheory.GaloisCohomology.Cyclic
import all TauCeti.FieldTheory.GaloisCohomology.Norm
import all TauCeti.FieldTheory.GaloisCohomology.NormIndex
import all TauCeti.FieldTheory.GaloisCohomology.Solvable
import all TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import all TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import all TauCeti.FieldTheory.IntermediateField.Map
import all TauCeti.FieldTheory.IntermediateField.ScalarTower
import all TauCeti.FieldTheory.IsAlgClosed.PowerClasses
import all TauCeti.FieldTheory.Kummer.Character
import all TauCeti.FieldTheory.Kummer.Cyclic
import all TauCeti.FieldTheory.Kummer.Degree
import all TauCeti.FieldTheory.Kummer.Extension
import all TauCeti.FieldTheory.Minpoly
import all TauCeti.FieldTheory.Normal.Embeddings
import all TauCeti.GroupTheory.Abelianization.Basic
import all TauCeti.GroupTheory.Commutator
import all TauCeti.GroupTheory.Coset.Fiber
import all TauCeti.GroupTheory.ExponentPrime
import all TauCeti.GroupTheory.Finiteness
import all TauCeti.GroupTheory.GroupAction.Closure
import all TauCeti.GroupTheory.GroupAction.ConjAct
import all TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import all TauCeti.GroupTheory.GroupAction.Transitive
import all TauCeti.GroupTheory.Index.Map
import all TauCeti.GroupTheory.Index.NSmul
import all TauCeti.GroupTheory.Index.PrimePart
import all TauCeti.GroupTheory.OrderOfElement.NegOne
import all TauCeti.GroupTheory.PGroup
import all TauCeti.GroupTheory.QuotientGroup.Index
import all TauCeti.GroupTheory.QuotientGroup.ThirdIso
import all TauCeti.GroupTheory.Schreier
import all TauCeti.GroupTheory.Solvable
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import all TauCeti.GroupTheory.Torsion
import all TauCeti.GroupTheory.Transfer.Basic
import all TauCeti.LinearAlgebra.Basis.SumCoords
import all TauCeti.LinearAlgebra.Charpoly.Quotient
import all TauCeti.LinearAlgebra.Dual.Divisibility
import all TauCeti.LinearAlgebra.End.LocallyNilpotent
import all TauCeti.LinearAlgebra.Graded.LinearMap
import all TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import all TauCeti.LinearAlgebra.LinearMap.Cardinality
import all TauCeti.LinearAlgebra.LinearMap.Comp
import all TauCeti.LinearAlgebra.Matrix.DetDescent
import all TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import all TauCeti.LinearAlgebra.Submodule.DirectedUnion
import all TauCeti.LinearAlgebra.TensorProduct.Hom
import all TauCeti.LinearAlgebra.TensorProduct.Quotient
import all TauCeti.LinearAlgebra.TensorProduct.Submodule
import all TauCeti.LinearAlgebra.TensorProduct.Tower
import all TauCeti.LinearAlgebra.Trace.Exact
import all TauCeti.LinearAlgebra.Trace.Prod
import all TauCeti.Logic.Function.Basic
import all TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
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
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.GaloisMaps
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.GroundNorm
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.InflationRestriction
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Equiv
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Hom
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Inflation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Map
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.NormLimitation
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree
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
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import all TauCeti.NumberTheory.ClassFieldTheory.Global.CharacterCarry
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Coefficients
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.ArtinNorm
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Compositum
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.ProductFormula
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
import all TauCeti.NumberTheory.ClassFieldTheory.Global.ExponentNorms
import all TauCeti.NumberTheory.ClassFieldTheory.Global.FiniteSIdeles
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Formation
import all TauCeti.NumberTheory.ClassFieldTheory.Global.FrobeniusGeneration
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FirstInequality
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.HerbrandQuotient
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Level
import all TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Norm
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
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LiftingObstruction
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
import all TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
import all TauCeti.NumberTheory.ClassFieldTheory.Global.PlacePermutation.Archimedean
import all TauCeti.NumberTheory.ClassFieldTheory.Global.PlacePermutation.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
import all TauCeti.NumberTheory.ClassFieldTheory.Global.RelativeBrauerLocalization
import all TauCeti.NumberTheory.ClassFieldTheory.Global.SIdeles
import all TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology
import all TauCeti.NumberTheory.ClassFieldTheory.Global.SemilocalUnits
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Units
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
import all TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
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
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Range
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Surjective
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.Subgroup
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Support
import all TauCeti.NumberTheory.NumberField.Global.Places.Basic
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
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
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
import all TauCeti.NumberTheory.NumberField.SignApproximation
import all TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import all TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import all TauCeti.NumberTheory.NumberField.TotallyPositive
import all TauCeti.NumberTheory.NumberField.Units.LocalPowerClass
import all TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import all TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
import all TauCeti.NumberTheory.NumberField.Units.Signature.Basic
import all TauCeti.NumberTheory.NumberField.Units.Signature.Integer
import all TauCeti.NumberTheory.NumberField.Units.Signature.Surjective
import all TauCeti.NumberTheory.NumberField.UnramifiedTower
import all TauCeti.NumberTheory.Padics.AlgebraicClosure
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
import all TauCeti.RepresentationTheory.Augmentation.Basic
import all TauCeti.RepresentationTheory.BaseChange
import all TauCeti.RepresentationTheory.Coinvariants
import all TauCeti.RepresentationTheory.Continuous.Coinduced
import all TauCeti.RepresentationTheory.Continuous.TopRep.Res
import all TauCeti.RepresentationTheory.Coset
import all TauCeti.RepresentationTheory.Cyclic.Norm
import all TauCeti.RepresentationTheory.FiniteIndex
import all TauCeti.RepresentationTheory.GaloisDescent.Range
import all TauCeti.RepresentationTheory.Homological.Augmentation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Discrete
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Exact
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Functor
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Transitivity
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.DegreeOne
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.DegreeTwo
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transitivity
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.TrivialF2
import all TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import all TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Map.DegreeTwo
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Canonical
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import all TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialF2
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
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
import all TauCeti.RepresentationTheory.Lattice
import all TauCeti.RepresentationTheory.PermutationModule
import all TauCeti.RepresentationTheory.Pi.Basic
import all TauCeti.RepresentationTheory.QuotSMulTop
import all TauCeti.RepresentationTheory.RelativeNorm
import all TauCeti.RepresentationTheory.Rep.TensorInvariant
import all TauCeti.RepresentationTheory.Rep.Trivial
import all TauCeti.RepresentationTheory.RestrictScalars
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
import all TauCeti.RingTheory.Polynomial.Pochhammer
import all TauCeti.RingTheory.PowerBasis
import all TauCeti.RingTheory.RamificationInertia.Bijective
import all TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import all TauCeti.RingTheory.RamificationInertia.Unramified
import all TauCeti.RingTheory.RootsOfUnity.Adjoin
import all TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import all TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import all TauCeti.RingTheory.RootsOfUnity.Finite
import all TauCeti.RingTheory.RootsOfUnity.Henselian
import all TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import all TauCeti.RingTheory.RootsOfUnity.LocalRing
import all TauCeti.RingTheory.RootsOfUnity.PowFiber
import all TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import all TauCeti.RingTheory.TensorProduct.Finite
import all TauCeti.RingTheory.Trace.QuotientPow
import all TauCeti.RingTheory.Valuation.Approximation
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
import all TauCeti.Topology.Algebra.ContinuousMulEquiv
import all TauCeti.Topology.Algebra.Group.ContinuousAut.Characteristic
import all TauCeti.Topology.Algebra.Group.FiniteQuotients
import all TauCeti.Topology.Algebra.Group.GeneratingTuples
import all TauCeti.Topology.Algebra.Group.Generation
import all TauCeti.Topology.Algebra.Group.Neighborhood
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
import all TauCeti.Topology.Algebra.Group.Shear
import all TauCeti.Topology.Algebra.Group.Subgroup
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
import all TauCeti.Topology.Algebra.GroupAction.TypeTags
import all TauCeti.Topology.Algebra.IsUniformGroup.Defs
import all TauCeti.Topology.Algebra.Module.ModuleTopology
import all TauCeti.Topology.Algebra.Monoid
import all TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng
import all TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace
import all TauCeti.Topology.Algebra.RestrictedProduct.Units
import all TauCeti.Topology.Algebra.Ring.Ideal
import all TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import all TauCeti.Topology.Compactness.InverseSystem

/-!  # Local-global principle for Brauer classes of odd order -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false
-- Removes the `ext` attribute of `TauCeti.AlgebraicGeometry.WeilDivisor.ext`.
attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext

namespace LayerPart.EM

open TauCeti TauCeti.ClassFieldTheory NumberField IsDedekindDomain Polynomial TensorProduct
open scoped AdicCompletionExtension

noncomputable section

variable {n : ℕ} [NeZero n] {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

theorem inf_eq_zero (w : InfinitePlace K) (x : Br K) (hn : Odd n) (hx : n • x = 0) :
    brBaseChange K w.Completion x = 0 := by
  rw [← infiniteInvAt_eq_zero_iff]
  have h2 : (2 : ℤ) • infiniteInvAt K w x = 0 := infiniteInvAt_mem_torsionBy_two K w x
  have h3 : n • infiniteInvAt K w x = 0 := by rw [← map_nsmul, hx, map_zero]
  rw [two_zsmul] at h2
  obtain ⟨m, rfl⟩ := hn
  rwa [succ_nsmul, mul_nsmul, two_nsmul, h2, nsmul_zero, zero_add] at h3

theorem loc_eq_zero (x : Br K) (hn : Odd n) (hx : n • x = 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), brBaseChange K (v.adicCompletion K) x = 0) :
    brLocalization K x = 0 := by
  refine Prod.ext (DFinsupp.ext fun w ↦ ?_) (funext fun w ↦ ?_)
  · rw [brLocalization_fst_apply, h]; rfl
  · rw [brLocalization_snd_apply, inf_eq_zero w x hn hx]; rfl

/-- A field containing a root of an irreducible polynomial has degree divisible by its
degree. -/
theorem dvd_finrank {F M : Type} [Field F] [Field M] [Algebra F M] {f : F[X]} (hm : f.Monic)
    (h : Irreducible f) {θ : M} (hθ : aeval θ f = 0) : f.natDegree ∣ Module.finrank F M := by
  have := minpoly.degree_dvd (K := F) (x := θ) ⟨_, hm, hθ⟩
  rwa [← minpoly.eq_of_irreducible_of_monic h hθ hm] at this

/-- An `n`-torsion class dies everywhere locally over `L` if at each place of `K` it either
dies or `f` stays irreducible. -/
theorem loc_bc_eq_zero (x : Br K) (hn : Odd n) (hx : n • x = 0) {f : K[X]} (hm : f.Monic)
    (hd : f.natDegree = n) {θ : L} (hθ : aeval θ f = 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), brBaseChange K (v.adicCompletion K) x = 0 ∨
      Irreducible (f.map (algebraMap K (v.adicCompletion K)))) :
    brLocalization L (brBaseChange K L x) = 0 := by
  refine loc_eq_zero _ hn (by rw [← map_nsmul, hx, map_zero]) fun w ↦ ?_
  let v := w.under (𝓞 K)
  rw [brBaseChange_brBaseChange K L (w.adicCompletion L),
    ← brBaseChange_brBaseChange K (v.adicCompletion K) (w.adicCompletion L)]
  rcases h v with h | h
  · rw [h, map_zero]
  · have hdv := dvd_finrank (hm.map _) h (θ := algebraMap L (w.adicCompletion L) θ) (by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply, hθ, map_zero])
    rw [natDegree_map, hd] at hdv
    exact brBaseChange_eq_zero_of_dvd_finrank _ _ hdv _ (by rw [← map_nsmul, hx, map_zero])

variable {D E : Type} [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
  [FiniteDimensional K D] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

/-- `D` splits at every place where its class dies. -/
theorem split_of_loc_zero (hD : Module.finrank K D = n ^ 2) (Φ : E ⊗[K] D ≃ₐ[E] Mt n E)
    (v : HeightOneSpectrum (𝓞 K))
    (h : brBaseChange K (v.adicCompletion K) (br (cocycleOfSplitting Φ)) = 0) :
    TauCeti.Algebra.IsSplittingField K D (v.adicCompletion K) := by
  have : NumberField E := .of_module_finite K E
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 E) v
  exact split_of_bc hD Φ (IsScalarTower.toAlgHom K E (w.adicCompletion E))
    (res K E _ _) (res_comm _ _) _ (bc_apply _ _ _) ((baseChange_br_eq_zero_iff _ _ _).1 h)

theorem finite_not_split (hD : Module.finrank K D = n ^ 2) :
    {v : HeightOneSpectrum (𝓞 K) | IsEmpty (v.adicCompletion K ⊗[K] D ≃ₐ[v.adicCompletion K] Mt n (v.adicCompletion K))}.Finite := by
  obtain ⟨E, _, _, hE⟩ := TauCeti.Algebra.exists_finiteGalois_splittingField K D
  obtain ⟨Φ⟩ := nonempty_mat hD hE
  refine (hasFiniteSupport_finiteInvAt K (br (cocycleOfSplitting Φ))).subset fun v hv h0 ↦ ?_
  exact not_nonempty_iff.2 hv (nonempty_mat hD
    (split_of_loc_zero hD Φ v ((finiteInvAt_eq_zero_iff K v _).1 h0)))

theorem split_of_loc (hn : Odd n) (Φ : E ⊗[K] D ≃ₐ[E] Mt n E) (ι : L →ₐ[K] E) {f : K[X]}
    (hm : f.Monic) (hd : f.natDegree = n) {θ : L} (hθ : aeval θ f = 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), Dies (cocycleOfSplitting Φ) (v.adicCompletion K) ∨
      Irreducible (f.map (algebraMap K (v.adicCompletion K)))) :
    TauCeti.Algebra.IsSplittingField K D L := by
  have : NumberField E := .of_module_finite K E
  let _ : Algebra L E := ι.toRingHom.toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algHom ι
  refine split_of_triv Φ (restrict_triv L _ (brLocalization_injective L ?_))
  rw [map_zero]
  exact loc_bc_eq_zero _ hn (br_pow _ (pow_triv Φ)) hm hd hθ fun v ↦
    (h v).imp_left (baseChange_br_loc _ v)

theorem exists_root_of_loc (hn : Odd n) (hD : Module.finrank K D = n ^ 2) {f : K[X]}
    (hm : f.Monic) (hd : f.natDegree = n) (hirr : Irreducible f)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), Nonempty (D →ₐ[K] Mt n (v.adicCompletion K)) ∨
      Irreducible (f.map (algebraMap K (v.adicCompletion K)))) : ∃ x : D, aeval x f = 0 := by
  have : Fact (Irreducible f) := ⟨hirr⟩
  have hL : Module.finrank K (AdjoinRoot f) = n := by
    rw [(AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd]
  have : FiniteDimensional K (AdjoinRoot f) :=
    Module.finite_of_finrank_pos (hL ▸ Nat.pos_of_ne_zero (NeZero.ne n))
  have : NumberField (AdjoinRoot f) := .of_module_finite K _
  have hθ : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨E, _, _, hE, ⟨ι⟩⟩ := exists_galois K D (L := AdjoinRoot f)
  obtain ⟨Φ⟩ := nonempty_mat hD hE
  obtain ⟨ψ⟩ := nonempty_mat hD (split_of_loc hn Φ ι hm hd hθ fun v ↦
    (h v).imp_left fun ⟨ψ⟩ ↦ dies hD Φ ψ)
  exact exists_root hD hL (Ord.restrictHom ψ) hθ

end

end LayerPart.EM
