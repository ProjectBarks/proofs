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

public import OddDegreeKernel.Kummer.KumLocal
public import OddDegreeKernel.RayClass.Supp
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension
public import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import all OddDegreeKernel.Kummer.KumLocal
import all OddDegreeKernel.RayClass.Supp
import all TauCeti.Algebra.BigOperators.RightInverse
import all TauCeti.Algebra.Category.FGModuleCat.Basic
import all TauCeti.Algebra.Colimit.DirectLimit
import all TauCeti.Algebra.Exact.Pi
import all TauCeti.Algebra.Group.Action.End
import all TauCeti.Algebra.Group.Subgroup.Normalizer
import all TauCeti.Algebra.Module.LocalizedModule.Lift
import all TauCeti.Algebra.Module.ZLattice.BaseChange
import all TauCeti.Algebra.Module.ZMod.Span.Basic
import all TauCeti.Algebra.TensorProduct.BaseChange
import all TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Basic
import all TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.NthRoot
import all TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
import all TauCeti.Analysis.Real.PowerClasses
import all TauCeti.CategoryTheory.Linear.Endomorphism
import all TauCeti.CategoryTheory.ObjectProperty
import all TauCeti.Data.DFinsupp.Basic
import all TauCeti.Data.ZMod.OrderOf
import all TauCeti.Data.ZMod.Pow
import all TauCeti.Data.ZMod.TwoPowerCharacter
import all TauCeti.FieldTheory.Finite.Card
import all TauCeti.FieldTheory.Finite.EulerCriterion
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Orientation
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ProP
import all TauCeti.FieldTheory.Galois.GaloisClosure
import all TauCeti.FieldTheory.Galois.Trace
import all TauCeti.FieldTheory.GaloisCohomology.Archimedean
import all TauCeti.FieldTheory.GaloisCohomology.NormIndex
import all TauCeti.FieldTheory.IntermediateField.ScalarTower
import all TauCeti.FieldTheory.IsAlgClosed.PowerClasses
import all TauCeti.FieldTheory.Kummer.Degree
import all TauCeti.GroupTheory.Coset.Fiber
import all TauCeti.GroupTheory.DoubleCoset.Finite
import all TauCeti.GroupTheory.DoubleCoset.Orbits
import all TauCeti.GroupTheory.ExponentPrime
import all TauCeti.GroupTheory.GroupAction.Burnside
import all TauCeti.GroupTheory.GroupAction.Closure
import all TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import all TauCeti.GroupTheory.OrderOfElement.NegOne
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import all TauCeti.LinearAlgebra.Dual.Divisibility
import all TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import all TauCeti.LinearAlgebra.LinearMap.Comp
import all TauCeti.LinearAlgebra.Matrix.DetDescent
import all TauCeti.LinearAlgebra.TensorProduct.Hom
import all TauCeti.LinearAlgebra.TensorProduct.Quotient
import all TauCeti.LinearAlgebra.TensorProduct.Submodule
import all TauCeti.LinearAlgebra.TensorProduct.Tower
import all TauCeti.Logic.Function.Basic
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.CharacterCarry
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.CharacterFormula
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Cyclic
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.CoprimeNorm
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.DescendedInvariant
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.InvariantKernel
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Lifting
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree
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
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LiftIndependence
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LiftingObstruction
import all TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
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
import all TauCeti.NumberTheory.ClassFieldTheory.Local.Cyclotomic
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Norm
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ProductFormula
import all TauCeti.NumberTheory.Cyclotomic.AbsoluteGaloisGroup
import all TauCeti.NumberTheory.Cyclotomic.Adjoin
import all TauCeti.NumberTheory.Cyclotomic.Aut
import all TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
import all TauCeti.NumberTheory.Cyclotomic.Irreducible
import all TauCeti.NumberTheory.Cyclotomic.PrimePower
import all TauCeti.NumberTheory.Cyclotomic.Surjectivity
import all TauCeti.NumberTheory.DedekindDomain.RelNorm
import all TauCeti.NumberTheory.Height.NumberField
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Units
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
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
import all TauCeti.NumberTheory.NumberField.Frobenius.Kummer.LocalUnit
import all TauCeti.NumberTheory.NumberField.Frobenius.SplitBasis
import all TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
import all TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
import all TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import all TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import all TauCeti.NumberTheory.NumberField.Global.Adeles.InfiniteBaseChange
import all TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Continuity
import all TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Galois
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
import all TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteSIdeles
import all TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import all TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import all TauCeti.NumberTheory.NumberField.Global.Ideles.InfiniteIdeles
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Range
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Surjective
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Support
import all TauCeti.NumberTheory.NumberField.Global.Places.Height
import all TauCeti.NumberTheory.NumberField.Global.Places.PowerClasses
import all TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
import all TauCeti.NumberTheory.NumberField.Global.Places.UnitPowerClasses
import all TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import all TauCeti.NumberTheory.NumberField.Kummer.LocalDegree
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
import all TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import all TauCeti.NumberTheory.NumberField.Units.LocalPowerClass
import all TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import all TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
import all TauCeti.NumberTheory.Padics.PrincipalUnits
import all TauCeti.NumberTheory.RamificationInertia.Unramified
import all TauCeti.RepresentationTheory.BaseChange
import all TauCeti.RepresentationTheory.GaloisDescent.Range
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.Pullback
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Pullback
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.PrimeIndex
import all TauCeti.RepresentationTheory.Homological.TateCohomology.DirectedUnion
import all TauCeti.RepresentationTheory.Homological.TateCohomology.FiniteGeneration
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Lattice
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Augmentation
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Basic
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Pi
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Shapiro
import all TauCeti.RepresentationTheory.Induction.Basic
import all TauCeti.RepresentationTheory.Induction.Character
import all TauCeti.RepresentationTheory.Induction.ClassFunction
import all TauCeti.RepresentationTheory.Induction.Conjugate
import all TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import all TauCeti.RepresentationTheory.Induction.Mackey.Basic
import all TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import all TauCeti.RepresentationTheory.Lattice
import all TauCeti.RepresentationTheory.PermutationModule
import all TauCeti.RepresentationTheory.Pi.Basic
import all TauCeti.RingTheory.AdicCompletion.Finite
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegralClosure
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Power
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import all TauCeti.RingTheory.DedekindDomain.Discriminant.Basic
import all TauCeti.RingTheory.DedekindDomain.Discriminant.Ramification
import all TauCeti.RingTheory.DedekindDomain.Discriminant.Separable
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Extension
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import all TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import all TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
import all TauCeti.RingTheory.DedekindDomain.SInteger.Factorization
import all TauCeti.RingTheory.DedekindDomain.SInteger.Power
import all TauCeti.RingTheory.DedekindDomain.SInteger.Rank
import all TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
import all TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Radical
import all TauCeti.RingTheory.DedekindDomain.SInteger.Spectrum
import all TauCeti.RingTheory.Frobenius.PowerResidue
import all TauCeti.RingTheory.Ideal.GoingUp
import all TauCeti.RingTheory.LocalRing.Monogenic
import all TauCeti.RingTheory.Localization.FiniteDimensional
import all TauCeti.RingTheory.Norm.Archimedean
import all TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import all TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import all TauCeti.RingTheory.Polynomial.Distinguished
import all TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import all TauCeti.RingTheory.RamificationInertia.Unramified
import all TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import all TauCeti.RingTheory.RootsOfUnity.PowFiber
import all TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import all TauCeti.RingTheory.Valuation.UnitGroup
import all TauCeti.RingTheory.ZMod.UnitsTwoPow
import all TauCeti.Topology.Algebra.Algebra.Norm
import all TauCeti.Topology.Algebra.Module.ModuleTopology

/-! Global reciprocity for a Kummer extension of prime degree. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false
-- Removes the `ext` attribute of `TauCeti.AlgebraicGeometry.WeilDivisor.ext`.
attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext

open NumberField IsDedekindDomain TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

namespace CoverPart.Kum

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

end CoverPart.Kum
