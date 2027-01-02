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

public import ThinPart.OrbitGeom.TSplit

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

open Representation LinearMap TensorProduct

variable {k G : Type} [Field k] [Group G] [Fintype G]
variable {V W F F₁ F₂ F₃ : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup F] [Module k F] [AddCommGroup F₁] [Module k F₁] [AddCommGroup F₂] [Module k F₂]
  [AddCommGroup F₃] [Module k F₃]

/-- Equivariance of a linear map. -/
def Eqv (ρ : Representation k G V) (σ : Representation k G W) (f : V →ₗ[k] W) : Prop :=
  ∀ g x, f (ρ g x) = σ g (f x)

/-- A short exact sequence of linear maps. -/
structure SES (f : F₁ →ₗ[k] F₂) (g : F₂ →ₗ[k] F₃) : Prop where
  inj : Function.Injective f
  ex : Function.Exact f g
  surj : Function.Surjective g

theorem SES.finrank_eq [FiniteDimensional k F₂] {f : F₁ →ₗ[k] F₂} {g : F₂ →ₗ[k] F₃}
    (h : SES f g) : finrank k F₂ = finrank k F₁ + finrank k F₃ := by
  rw [← finrank_range_add_finrank_ker g, range_eq_top.2 h.surj, finrank_top, h.ex.linearMap_ker_eq,
    finrank_range_of_inj h.inj, add_comm]

theorem SES.rTensor {f : F₁ →ₗ[k] F₂} {g : F₂ →ₗ[k] F₃} (h : SES f g) :
    SES (f.rTensor V) (g.rTensor V) :=
  ⟨Module.Flat.rTensor_preserves_injective_linearMap f h.inj, Module.Flat.rTensor_exact V h.ex,
    rTensor_surjective V h.surj⟩

theorem SES.lTensor {f : F₁ →ₗ[k] F₂} {g : F₂ →ₗ[k] F₃} (h : SES f g) :
    SES (f.lTensor V) (g.lTensor V) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap f h.inj, Module.Flat.lTensor_exact V h.ex,
    lTensor_surjective V h.surj⟩

/-- The rank of a natural idempotent is additive. -/
theorem SES.rank_add [FiniteDimensional k F₁] [FiniteDimensional k F₂] [FiniteDimensional k F₃]
    {f : F₁ →ₗ[k] F₂} {g : F₂ →ₗ[k] F₃} (h : SES f g) (a : End k F₁) (b : End k F₂) (c : End k F₃)
    (ha : ∀ x, a (a x) = a x) (hb : ∀ x, b (b x) = b x) (hc : ∀ x, c (c x) = c x)
    (hab : ∀ x, f (a x) = b (f x)) (hbc : ∀ x, g (b x) = c (g x)) :
    finrank k (range b) = finrank k (range a) + finrank k (range c) := by
  let f' : range a →ₗ[k] range b := (f ∘ₗ (range a).subtype).codRestrict _ (by
    rintro ⟨_, x, rfl⟩; exact ⟨f x, (hab x).symm⟩)
  let g' : range b →ₗ[k] range c := (g ∘ₗ (range b).subtype).codRestrict _ (by
    rintro ⟨_, x, rfl⟩; exact ⟨g x, (hbc x).symm⟩)
  refine SES.finrank_eq (f := f') (g := g') ⟨fun x y e => Subtype.ext (h.inj (congrArg Subtype.val e)),
    fun ⟨_, x, hx⟩ => ⟨fun e => ?_, ?_⟩, ?_⟩
  · subst hx
    obtain ⟨y, hy⟩ := (h.ex _).1 (congrArg Subtype.val e)
    refine ⟨⟨a y, y, rfl⟩, Subtype.ext ?_⟩
    change f (a y) = b x
    change f y = b x at hy
    rw [hab, hy, hb]
  · rintro ⟨y, hy⟩
    rw [← hy]; exact Subtype.ext (h.ex.apply_apply_eq_zero _)
  · rintro ⟨_, z, rfl⟩
    obtain ⟨y, rfl⟩ := h.surj z
    exact ⟨⟨b y, y, rfl⟩, Subtype.ext (hbc y)⟩

theorem Eqv.norm {ρ : Representation k G V} {σ : Representation k G W} {f : V →ₗ[k] W}
    (h : Eqv ρ σ f) (x : V) : f (ρ.norm x) = σ.norm (f x) := by
  simp only [norm_app, map_sum]; exact Finset.sum_congr rfl fun g _ => h g x

theorem Eqv.rTensor {ρ : Representation k G F₁} {σ : Representation k G F₂} {f : F₁ →ₗ[k] F₂}
    (h : Eqv ρ σ f) (τ : Representation k G V) : Eqv (ρ.tprod τ) (σ.tprod τ) (f.rTensor V) := by
  intro g x
  induction x with
  | tmul a b => simp [h g a]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem Eqv.lTensor {ρ : Representation k G F₁} {σ : Representation k G F₂} {f : F₁ →ₗ[k] F₂}
    (h : Eqv ρ σ f) (τ : Representation k G V) : Eqv (τ.tprod ρ) (τ.tprod σ) (f.lTensor V) := by
  intro g x
  induction x with
  | tmul a b => simp [h g b]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem lTensor_comm_tprod (ρ : Representation k G F) (τ : Representation k G V) {e : End k V}
    (he : Eqv τ τ e) : Eqv (ρ.tprod τ) (ρ.tprod τ) (e.lTensor F) :=
  Eqv.lTensor he ρ

/-- The operator on `F ⊗ V` projecting onto the invariants of `F ⊗ e V`, `e` the norm of `φ`. -/
def proj (ρ : Representation k G F) (τ : Representation k G V) (φ : End k V) : End k (F ⊗[k] V) :=
  ((linHom τ τ).norm φ).lTensor F * (ρ.tprod τ).norm * φ.lTensor F

theorem proj_app (ρ : Representation k G F) (τ : Representation k G V) (φ : End k V)
    (x : F ⊗[k] V) :
    proj ρ τ φ x = ((linHom τ τ).norm φ).lTensor F ((ρ.tprod τ).norm (φ.lTensor F x)) := rfl

theorem lTensor_lnorm (ρ : Representation k G F) (τ : Representation k G V) (φ : End k V)
    {x : F ⊗[k] V} (hx : x ∈ (ρ.tprod τ).invariants) :
    ((linHom τ τ).norm φ).lTensor F x = (ρ.tprod τ).norm (φ.lTensor F x) := by
  have key (g : G) (y : F ⊗[k] V) : ((linHom τ τ) g φ).lTensor F y =
      (ρ.tprod τ) g (φ.lTensor F ((ρ.tprod τ) g⁻¹ y)) := by
    induction y with
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hs (s : Finset G) : (∑ g ∈ s, (linHom τ τ) g φ).lTensor F x =
      ∑ g ∈ s, ((linHom τ τ) g φ).lTensor F x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert g s hg ih => rw [Finset.sum_insert hg, Finset.sum_insert hg, lTensor_add, LinearMap.add_apply, ih]
  rw [norm_app (ρ.tprod τ), norm_app (linHom τ τ), hs]
  exact Finset.sum_congr rfl fun g _ => by rw [key, hx g⁻¹]

variable {ρ : Representation k G F} {τ : Representation k G V} {φ : End k V}

theorem proj_mem (x : F ⊗[k] V) : proj ρ τ φ x ∈ range (ρ.tprod τ).norm :=
  ⟨_, ((lTensor_comm_tprod ρ τ (e := (linHom τ τ).norm φ) (lnorm_comm τ τ φ)).norm _).symm⟩

theorem proj_fix (hφ : (linHom τ τ).norm φ * (linHom τ τ).norm φ = (linHom τ τ).norm φ)
    {x : F ⊗[k] V} (hx : x ∈ (ρ.tprod τ).invariants) :
    proj ρ τ φ (((linHom τ τ).norm φ).lTensor F x) = ((linHom τ τ).norm φ).lTensor F x := by
  have hc : Eqv (ρ.tprod τ) (ρ.tprod τ) (((linHom τ τ).norm φ).lTensor F) :=
    lTensor_comm_tprod ρ τ (lnorm_comm τ τ φ)
  have hy : ((linHom τ τ).norm φ).lTensor F x ∈ (ρ.tprod τ).invariants := fun g => by
    rw [← hc, hx g]
  rw [proj_app, ← lTensor_lnorm ρ τ φ hy, ← lTensor_comp_apply, ← lTensor_comp_apply,
    ← End.mul_eq_comp, ← End.mul_eq_comp, hφ, hφ]

theorem proj_idem (hφ : (linHom τ τ).norm φ * (linHom τ τ).norm φ = (linHom τ τ).norm φ)
    (x : F ⊗[k] V) : proj ρ τ φ (proj ρ τ φ x) = proj ρ τ φ x :=
  proj_fix hφ (norm_mem_inv _ _)

theorem proj_nat {σ : Representation k G F₂} {f : F →ₗ[k] F₂} (h : Eqv ρ σ f) (x : F ⊗[k] V) :
    f.rTensor V (proj ρ τ φ x) = proj σ τ φ (f.rTensor V x) := by
  have c (e : End k V) (y : F ⊗[k] V) : f.rTensor V (e.lTensor F y) = e.lTensor F₂ (f.rTensor V y) := by
    rw [← comp_apply, rTensor_comp_lTensor, ← lTensor_comp_rTensor, comp_apply]
  rw [proj_app, proj_app, c, (h.rTensor τ).norm, c]

end

end OrbitGeom.Tor
