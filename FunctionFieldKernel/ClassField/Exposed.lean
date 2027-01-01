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

import all TauCeti.Algebra.Group.Pi.Finset
import all TauCeti.Algebra.Group.Subgroup.Finite
import all TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
import all TauCeti.AlgebraicGeometry.WeilDivisor.FixedDegree.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.PicZeroQuotient
import all TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
import all TauCeti.Data.Finsupp.DivMod
import all TauCeti.FieldTheory.AlgebraicClosure
import all TauCeti.FieldTheory.FunctionField.AffineModel.Extension
import all TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import all TauCeti.FieldTheory.FunctionField.AffineModel.Place
import all TauCeti.FieldTheory.FunctionField.AffineModel.Prime
import all TauCeti.FieldTheory.FunctionField.Basic
import all TauCeti.FieldTheory.FunctionField.ConstantField
import all TauCeti.FieldTheory.FunctionField.Different.Basic
import all TauCeti.FieldTheory.FunctionField.Different.Divisor
import all TauCeti.FieldTheory.FunctionField.Divisor.Basic
import all TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import all TauCeti.FieldTheory.FunctionField.Divisor.Principal
import all TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import all TauCeti.FieldTheory.FunctionField.GeometricDegree
import all TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Adic
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Completion.Adic
import all TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Completion.Congr
import all TauCeti.FieldTheory.FunctionField.Place.Completion.Extension
import all TauCeti.FieldTheory.FunctionField.Place.Equiv
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import all TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.AlmostEverywhere
import all TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Filtration
import all TauCeti.FieldTheory.FunctionField.Place.Map
import all TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import all TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import all TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import all TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import all TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import all TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.FixedField
import all TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import all TauCeti.FieldTheory.IntermediateField.Algebraic
import all TauCeti.FieldTheory.IntermediateField.FieldRange
import all TauCeti.FieldTheory.IntermediateField.Lift
import all TauCeti.FieldTheory.IntermediateField.ScalarTower
import all TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
import all TauCeti.FieldTheory.RatFunc.Automorphism
import all TauCeti.FieldTheory.RatFunc.Transcendental
import all TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import all TauCeti.GroupTheory.QuotientGroup.Basic
import all TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import all TauCeti.LinearAlgebra.Pi
import all TauCeti.RingTheory.AdicCompletion.Pi
import all TauCeti.RingTheory.AdjoinRoot.Factors
import all TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import all TauCeti.RingTheory.DedekindDomain.Different.Basic
import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import all TauCeti.RingTheory.DedekindDomain.IntegralClosure
import all TauCeti.RingTheory.Henselian.Basic
import all TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import all TauCeti.RingTheory.IntegralClosure.Map
import all TauCeti.RingTheory.IntegralClosure.MvPolynomial
import all TauCeti.RingTheory.IntegralClosure.PurelyInseparable
import all TauCeti.RingTheory.Japanese
import all TauCeti.RingTheory.Length
import all TauCeti.RingTheory.Localization.Away.Basic
import all TauCeti.RingTheory.Localization.Away.FractionRing
import all TauCeti.RingTheory.Localization.Integral
import all TauCeti.RingTheory.MvPolynomial.Basic
import all TauCeti.RingTheory.MvPolynomial.Expand
import all TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
import all TauCeti.RingTheory.Norm.Units
import all TauCeti.RingTheory.Polynomial.Factors
import all TauCeti.RingTheory.Polynomial.HeightOneSpectrum
import all TauCeti.RingTheory.RingHom.Basis
import all TauCeti.RingTheory.TensorProduct.Finite
import all TauCeti.RingTheory.Valuation.AbsoluteValue
import all TauCeti.RingTheory.Valuation.Approximation
import all TauCeti.RingTheory.Valuation.Center
import all TauCeti.RingTheory.Valuation.Discrete.Normalize
import all TauCeti.RingTheory.Valuation.Discrete.Order
import all TauCeti.RingTheory.Valuation.IsTrivialOn
import all TauCeti.RingTheory.Valuation.RamificationGroup
import all TauCeti.Topology.Algebra.Group.ClosedSubgroup
import all TauCeti.Topology.Algebra.Star.Completion
import all TauCeti.Topology.Algebra.UniformRing
import all TauCeti.Topology.Algebra.Valued.WithVal

/-! Access to the bodies of definitions of the TauCeti library that are not exposed. Modules that
import this one with `import all` can unfold them, as the proofs did before they were moved under
the module system. -/
