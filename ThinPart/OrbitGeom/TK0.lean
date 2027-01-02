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

public import ThinPart.OrbitGeom.TFrob
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Artin
public import TauCeti.RepresentationTheory.Induction.Artin.Modular
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.TensorInvariants
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Finrank
public import TauCeti.RepresentationTheory.FDRep.Basic

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open Representation LinearMap TensorProduct TauCeti CategoryTheory MonoidalCategory
open scoped MonoidAlgebra

variable {k G : Type} [Field k] [Group G] [Fintype G]
variable {V W : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- The Grothendieck ring of finite-dimensional representations. -/
abbrev K0 (k G : Type) [Field k] [Group G] [Finite G] : Type :=
  ExactK0 (finiteModulesExactStructure k[G])

/-- The class of a representation. -/
def cls (ρ : Representation k G V) : K0 k G := fdRepK0RingEquiv k G (ExactK0.of (FDRep.of ρ))

theorem cls_congr {ρ : Representation k G V} {σ : Representation k G W} (e : V ≃ₗ[k] W)
    (h : Eqv ρ σ e.toLinearMap) : cls ρ = cls σ :=
  congrArg (fdRepK0RingEquiv k G) (ExactK0.of_congr (e.toFDRepIso (X := FDRep.of ρ) (Y := FDRep.of σ) h))

theorem cls_tprod (ρ : Representation k G V) (σ : Representation k G W) :
    cls (ρ.tprod σ) = cls ρ * cls σ := by
  rw [cls, cls, cls, ← map_mul, ExactK0.of_mul_of]; rfl

theorem cls_perm (X : Type) [MulAction G X] [Finite X] :
    cls (ofMulAction k G X) = permK0 k G X := by
  rw [cls, fdRepK0RingEquiv_of, permK0_def]; rfl

theorem dim_cls (ρ : Representation k G V) : finrankK0 k k[G] (cls ρ) = finrank k V :=
  finrankK0_fdRepK0RingEquiv_of _

/-- The underlying linear map of a morphism. -/
def homL {X Y : FDRep k G} (f : X ⟶ Y) : X →ₗ[k] Y := f.hom.hom.hom

theorem eqv_homL {X Y : FDRep k G} (f : X ⟶ Y) : Eqv X.ρ Y.ρ (homL f) :=
  fun g x => LinearMap.congr_fun (FDRep.hom_hom_hom_comm f g) x

theorem ses_of {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    SES (homL S.f) (homL S.g) := by
  have h := hS.map_of_exact (forget₂ (FDRep k G) (Rep k G) ⋙ forget₂ _ (ModuleCat k))
  exact ⟨h.moduleCat_injective_f,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact,
    h.moduleCat_surjective_g⟩

/-- An additive integer invariant on the Grothendieck ring. -/
def liftK (f : FDRep k G → ℕ)
    (hf : ∀ S : ShortComplex (FDRep k G), SES (homL S.f) (homL S.g) → f S.X₂ = f S.X₁ + f S.X₃) :
    K0 k G →+ ℤ :=
  liftFDRepK0 (fun X => (f X : ℤ)) fun {_} hS => by exact_mod_cast hf _ (ses_of hS)

theorem liftK_cls (f : FDRep k G → ℕ) (hf) (ρ : Representation k G V) :
    liftK f hf (cls ρ) = f (FDRep.of ρ) := by
  rw [cls, fdRepK0RingEquiv_of]; exact liftFDRepK0_of _ _ _

/-- The permutation representation as functions. -/
def permE (X : Type) [Fintype X] : k[X] ≃ₗ[k] (X → k) :=
  (MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.linearEquivFunOnFinite k k X)

theorem cls_fn (X : Type) [MulAction G X] [Fintype X] (ρ : Representation k G V) :
    cls (fn X ρ) = permK0 k G X * cls ρ := by
  rw [← cls_perm, ← cls_tprod]
  refine (cls_congr ((TensorProduct.congr (permE X) (LinearEquiv.refl k V)).trans
    ((TensorProduct.comm k _ _).trans (piScalarRight k k V X))) fun g y => ?_).symm
  induction y with
  | tmul a b =>
    funext x
    exact (congrArg (· • ρ g b) (Representation.coeff_ofMulAction g a x)).trans (map_smul _ _ _).symm
  | add a b ha hb => simp only [map_add, ha, hb]

end

end OrbitGeom.Tor
