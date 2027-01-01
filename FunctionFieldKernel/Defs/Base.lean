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

public import FunctionFieldKernel.Defs

/-!
# Global function fields

`FFld k` says that `k` is a global function field. `OInt k` is the integral closure
of `F[T]` in `k`; for `k = F(T)` it is `F[T]` itself, so that the definitions below agree
with those of the statement. `RatF k` says that `k` is `F(T)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

open IsDedekindDomain
open scoped WithZero

namespace KernelCore

noncomputable section

/-- Nonzero ideals of `F[T]` have finite quotients. -/
instance polyFiniteQuotients {F : Type} [Field F] [Finite F] :
    Ring.HasFiniteQuotients (Polynomial F) where
  finiteQuotient {I} hI := by
    obtain ⟨f, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    have hf : f ≠ 0 := by rintro rfl; exact hI (by simp)
    have : Module.Finite F (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
    exact (Module.finite_of_finite F : Finite (AdjoinRoot f))

/-- A global function field `k`, finite separable over `F(T)`, where `F` is a finite field
of odd characteristic with `|F| ≡ 1 mod 4`. `O` is the integral closure of `F[T]` in `k`. -/
class FFld (k : Type) [Field k] where
  /-- The constant field. -/
  Fq : Type
  [fqField : Field Fq]
  [fqFin : Finite Fq]
  odd : ringChar Fq ≠ 2
  mod4 : Nat.card Fq % 4 = 1
  [algFq : Algebra Fq k]
  [algP : Algebra (Polynomial Fq) k]
  [algR : Algebra (RatFunc Fq) k]
  [towF : IsScalarTower Fq (Polynomial Fq) k]
  [towP : IsScalarTower (Polynomial Fq) (RatFunc Fq) k]
  [finR : FiniteDimensional (RatFunc Fq) k]
  [sepR : Algebra.IsSeparable (RatFunc Fq) k]
  /-- The ring of integers. -/
  O : Type
  [ring : CommRing O]
  [dom : IsDomain O]
  [ded : IsDedekindDomain O]
  [fq : Ring.HasFiniteQuotients O]
  [inf : Infinite O]
  [algO : Algebra O k]
  [frac : IsFractionRing O k]
  [algPO : Algebra (Polynomial Fq) O]
  [towO : IsScalarTower (Polynomial Fq) O k]
  [clos : IsIntegralClosure O (Polynomial Fq) k]
  [finO : Module.Finite (Polynomial Fq) O]

attribute [instance_reducible] FFld.fqField FFld.algFq FFld.algP FFld.algR FFld.ring FFld.algO
  FFld.algPO

attribute [instance] FFld.fqField FFld.fqFin FFld.algFq FFld.algP FFld.algR FFld.towF FFld.towP
  FFld.finR FFld.sepR FFld.ring FFld.dom FFld.ded FFld.fq FFld.inf FFld.algO FFld.frac
  FFld.algPO FFld.towO FFld.clos FFld.finO

/-- The constant field of `k`. -/
abbrev Fq (k : Type) [Field k] [FFld k] : Type := FFld.Fq k

/-- The ring of integers of `k`. -/
abbrev OInt (k : Type) [Field k] [FFld k] : Type := FFld.O k

/-- The cardinality `q` of the constant field. -/
def qcard (k : Type) [Field k] [FFld k] : ℕ := Nat.card (Fq k)

section OkApi

variable {k : Type} [Field k] [FFld k]

/-- The image of an integer in `k`. -/
@[coe] abbrev OInt.val (x : OInt k) : k := algebraMap (OInt k) k x

instance OInt.coe : CoeHead (OInt k) k := ⟨OInt.val⟩

theorem OInt.coe_injective : Function.Injective (algebraMap (OInt k) k) :=
  IsFractionRing.injective _ _

theorem OInt.coe_eq_algebraMap (x : OInt k) : (x : k) = algebraMap (OInt k) k x := rfl

theorem OInt.coe_eq_zero_iff {x : OInt k} : algebraMap (OInt k) k x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ OInt.coe_injective

theorem OInt.coe_ne_zero_iff {x : OInt k} : algebraMap (OInt k) k x ≠ 0 ↔ x ≠ 0 :=
  map_ne_zero_iff _ OInt.coe_injective

theorem OInt.ext {x y : OInt k} (h : (x : k) = (y : k)) : x = y := OInt.coe_injective h

theorem OInt.eq_iff {x y : OInt k} : (x : k) = (y : k) ↔ x = y := OInt.coe_injective.eq_iff

theorem OInt.injective_poly : Function.Injective (algebraMap (Polynomial (Fq k)) (OInt k)) := by
  have h : Function.Injective (algebraMap (Polynomial (Fq k)) k) :=
    FunctionField.algebraMap_injective (Fq k) k
  rw [IsScalarTower.algebraMap_eq (Polynomial (Fq k)) (OInt k) k] at h
  exact Function.Injective.of_comp (f := algebraMap (OInt k) k) h

instance OInt.isIntegral : Algebra.IsIntegral (Polynomial (Fq k)) (OInt k) :=
  IsIntegralClosure.isIntegral_algebra (Polynomial (Fq k)) k

variable (k) in
theorem OInt.not_isField : ¬ IsField (OInt k) := fun h =>
  Polynomial.not_isField (Fq k)
    (((OInt.isIntegral (k := k)).isField_iff_isField OInt.injective_poly).2 h)

instance OInt.neZero {I : Ideal (OInt k)} [hI : I.IsMaximal] : NeZero I :=
  ⟨Ring.ne_bot_of_isMaximal_of_not_isField hI (OInt.not_isField k)⟩

/-- Scalars from `OInt k` act on every `k`-algebra. -/
instance (priority := 100) OInt.algOf {L : Type} [Semiring L] [Algebra k L] : Algebra (OInt k) L :=
  Algebra.compHom L (algebraMap (OInt k) k)

instance OInt.towOf {L : Type} [Semiring L] [Algebra k L] : IsScalarTower (OInt k) k L :=
  IsScalarTower.of_compHom (OInt k) k L

/-- `x` is an integer of `k`. -/
theorem OInt.exists_of_isIntegral {x : k} (h : IsIntegral (OInt k) x) :
    ∃ y : OInt k, (y : k) = x := IsIntegrallyClosed.isIntegral_iff.1 h

theorem five_le_of_mod4 {n : ℕ} (h1 : 1 < n) (h2 : n % 4 = 1) : 5 ≤ n := by omega

variable (k) in
theorem five_le_qcard : 5 ≤ qcard k := five_le_of_mod4 Finite.one_lt_card (FFld.mod4 (k := k))

variable (k) in
theorem two_ne_zero' : (2 : k) ≠ 0 := by
  have h : (2 : Fq k) ≠ 0 := Ring.two_ne_zero FFld.odd
  have := (map_ne_zero (algebraMap (Fq k) k)).2 h
  rwa [map_ofNat] at this

instance neZeroTwo : NeZero (2 : k) := ⟨two_ne_zero' k⟩

end OkApi

/-! ## The rational function field -/

open Classical in
/-- The valuation at `∞` of `F(T)`. -/
def vinfR (F : Type) [Field F] : Valuation (RatFunc F) ℤᵐ⁰ := RatFunc.inftyValuation F

/-- `k` is the rational function field `F(T)` and `OInt k` is `F[T]`. -/
class RatF (k : Type) [Field k] [FFld k] where
  /-- The identification `F[T] ≃ OInt k`. -/
  poly : Polynomial (Fq k) ≃+* OInt k
  poly_eq : ∀ f, poly f = algebraMap (Polynomial (Fq k)) (OInt k) f
  /-- The identification `F(T) ≃ k`. -/
  rat : RatFunc (Fq k) ≃+* k
  rat_eq : ∀ f, rat f = algebraMap (RatFunc (Fq k)) k f
  [pid : IsPrincipalIdealRing (OInt k)]
  /-- The valuation at `∞`. -/
  vinf : Valuation k ℤᵐ⁰
  vinf_eq : ∀ f, vinf (rat f) = vinfR (Fq k) f

attribute [instance] RatF.pid

section Rat

variable (k : Type) [Field k] [FFld k] [RatF k]

/-- The valuation at `∞`, with `ord_∞ = -deg`. -/
abbrev vinf : Valuation k ℤᵐ⁰ := RatF.vinf

/-- The completion `k_∞`. -/
abbrev Kinf : Type := (vinf k).Completion

/-- The embedding `k → k_∞`. -/
def toInf : k →+* Kinf k :=
  (UniformSpace.Completion.coeRingHom : WithVal (vinf k) →+* Kinf k).comp
    (WithVal.equiv (vinf k)).symm.toRingHom

variable {k}

instance neZeroTwoInf : NeZero (2 : Kinf k) :=
  ⟨by rw [← map_ofNat (toInf k) 2]; exact (map_ne_zero _).2 (two_ne_zero' k)⟩

/-- The polynomial attached to an integer. -/
def toPoly (x : OInt k) : Polynomial (Fq k) := (RatF.poly (k := k)).symm x

/-- The integer attached to a polynomial. -/
def ofPoly (f : Polynomial (Fq k)) : OInt k := RatF.poly f

/-- The degree of an integer. -/
def pdeg (x : OInt k) : ℕ := (toPoly x).natDegree

/-- `ord_∞ x` (`0` at `0`). -/
def ordInf (x : k) : ℤ := -WithZero.log (vinf k x)

end Rat

/-- The hypotheses on the constant field. -/
class GoodF (F : Type) [Field F] : Prop where
  odd : ringChar F ≠ 2
  mod4 : Nat.card F % 4 = 1

instance instFFldRat (F : Type) [Field F] [Finite F] [GoodF F] : FFld (RatFunc F) where
  Fq := F
  odd := GoodF.odd
  mod4 := GoodF.mod4
  O := Polynomial F

instance instRatF (F : Type) [Field F] [Finite F] [GoodF F] : RatF (RatFunc F) where
  poly := RingEquiv.refl _
  poly_eq _ := rfl
  rat := RingEquiv.refl _
  rat_eq _ := rfl
  pid := (inferInstance : IsPrincipalIdealRing (Polynomial F))
  vinf := FunctionFieldKernel.vinf F
  vinf_eq _ := rfl

/-! ## Places -/

/-- The finite places of `k`. -/
abbrev Place (k : Type) [Field k] [FFld k] : Type := HeightOneSpectrum (OInt k)

/-- The completion `k_v`. -/
abbrev Kv {k : Type} [Field k] [FFld k] (v : Place k) : Type := v.adicCompletion k

/-- The ring of integers `O_v` of `k_v`. -/
abbrev Ov {k : Type} [Field k] [FFld k] (v : Place k) : Type := v.adicCompletionIntegers k

instance neZeroTwoKv {k : Type} [Field k] [FFld k] (v : Place k) : NeZero (2 : Kv v) :=
  ⟨by rw [← map_ofNat (algebraMap k (Kv v)) 2]; exact (map_ne_zero _).2 (two_ne_zero' k)⟩

end

end KernelCore
