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

public import ThinPart.OrbitGeom.TProj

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
variable {V W F : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup F] [Module k F]

/-- Invariants under a subgroup. -/
def inv (ρ : Representation k G V) (H : Subgroup G) : Submodule k V :=
  invariants (ρ.comp H.subtype)

theorem mem_inv {ρ : Representation k G V} {H : Subgroup G} {x : V} :
    x ∈ inv ρ H ↔ ∀ g ∈ H, ρ g x = x := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.2⟩

/-- Functions on a `G`-set with values in a representation. -/
def fn (X : Type) [MulAction G X] (ρ : Representation k G V) : Representation k G (X → V) where
  toFun g := { toFun := fun f x => ρ g (f (g⁻¹ • x))
               map_add' := fun _ _ => by ext; simp
               map_smul' := fun _ _ => by ext; simp }
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_smul]

theorem fn_app {X : Type} [MulAction G X] (ρ : Representation k G V) (g : G) (f : X → V) (x : X) :
    fn X ρ g f x = ρ g (f (g⁻¹ • x)) := rfl

theorem Eqv.mem_inv {ρ : Representation k G V} {σ : Representation k G W} {f : V →ₗ[k] W}
    (h : Eqv ρ σ f) {H : Subgroup G} {x : V} (hx : x ∈ inv ρ H) : f x ∈ inv σ H :=
  fun g => (h g x).symm.trans (congrArg f (hx g))

theorem Eqv.finrank_map {ρ : Representation k G V} {σ : Representation k G W} (e : V ≃ₗ[k] W)
    (h : Eqv ρ σ e.toLinearMap) (H : Subgroup G) (a : End k V) (b : End k W)
    (hab : ∀ x, e (a x) = b (e x)) :
    finrank k ((inv ρ H).map a) = finrank k ((inv σ H).map b) := by
  have : (inv ρ H).map e.toLinearMap = inv σ H := by
    ext y
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact h.mem_inv hx, fun hy => ⟨e.symm y, fun g => ?_, by simp⟩⟩
    apply e.injective
    have := h g (e.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    rw [LinearEquiv.apply_symm_apply]; exact this.trans (hy g)
  rw [← this, ← Submodule.map_comp, show b ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ a from
    LinearMap.ext fun x => (hab x).symm, Submodule.map_comp, LinearEquiv.finrank_map_eq]

/-- Frobenius reciprocity for functions on `G ⧸ H`. -/
theorem finrank_fn_map (ρ : Representation k G V) (H : Subgroup G) (a : End k V)
    (ha : Eqv ρ ρ a) :
    finrank k (((fn (G ⧸ H) ρ).invariants).map (a.compLeft (G ⧸ H))) =
      finrank k ((inv ρ H).map a) := by
  let o : G ⧸ H := ((1 : G) : G ⧸ H)
  have ho (g : G) : g⁻¹ • o = o ↔ g ∈ H := by
    rw [← H.inv_mem_iff (x := g)]
    change ((g⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ _
    rw [eq_comm, QuotientGroup.eq]; simp
  have hval (f : G ⧸ H → V) (hf : f ∈ (fn (G ⧸ H) ρ).invariants) (g : G) : f (g • o) = ρ g (f o) := by
    have := congrFun (hf g) (g • o)
    rw [fn_app, inv_smul_smul] at this; exact this.symm
  have hsurj (q : G ⧸ H) : ∃ g : G, g • o = q := ⟨q.out, by simp [o]⟩
  let ev : ((fn (G ⧸ H) ρ).invariants).map (a.compLeft (G ⧸ H)) →ₗ[k] (inv ρ H).map a :=
    ((LinearMap.proj o : ((G ⧸ H) → V) →ₗ[k] V) ∘ₗ Submodule.subtype _).codRestrict _ (by
      rintro ⟨_, f, hf, rfl⟩
      refine ⟨f o, mem_inv.2 fun g hg => ?_, rfl⟩
      have := congrFun (hf g) o
      rwa [fn_app, (ho g).2 hg] at this)
  refine (LinearEquiv.ofBijective ev ⟨?_, ?_⟩).finrank_eq
  · rw [← ker_eq_bot, eq_bot_iff]
    rintro ⟨_, f, hf, rfl⟩ h0
    have h0 : a (f o) = 0 := congrArg Subtype.val h0
    refine Subtype.ext (funext fun q => ?_)
    obtain ⟨g, rfl⟩ := hsurj q
    change a (f (g • o)) = 0
    rw [hval f hf g, ha, h0, map_zero]
  · rintro ⟨_, v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_inv] at hv
    have key (g g' : G) (e : g • o = g' • o) : ρ g v = ρ g' v := by
      have : g'⁻¹ * g ∈ H := by
        rw [← ho, mul_inv_rev, inv_inv, mul_smul, ← e, inv_smul_smul]
      conv_rhs => rw [← hv _ this]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    let f : G ⧸ H → V := fun q => ρ q.out v
    have hf (g : G) : f (g • o) = ρ g v := key _ _ (by simp [o])
    have hfi : f ∈ (fn (G ⧸ H) ρ).invariants := fun g => funext fun q => by
      obtain ⟨g', rfl⟩ := hsurj q
      rw [fn_app, smul_smul, hf, hf, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    refine ⟨⟨_, f, hfi, rfl⟩, Subtype.ext ?_⟩
    change a (f o) = a v
    rw [← one_smul G o, hf, map_one, one_apply_eq_self]

def pl (X : Type) [Fintype X] : (X → F) ⊗[k] V ≃ₗ[k] (X → F ⊗[k] V) := piLeft k V fun _ : X => F

theorem piLeft_app {X : Type} [Fintype X] (y : (X → F) ⊗[k] V) (x : X) :
    pl X y x = (LinearMap.proj x : ((X → F) →ₗ[k] F)).rTensor V y := by
  induction y with
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

theorem range_proj {ρ : Representation k G F} {τ : Representation k G V} {φ : End k V}
    (hφ : (linHom τ τ).norm φ * (linHom τ τ).norm φ = (linHom τ τ).norm φ) :
    range (proj ρ τ φ) = (ρ.tprod τ).invariants.map (((linHom τ τ).norm φ).lTensor F) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, norm_mem_inv _ _, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, proj_fix hφ hx⟩

theorem finrank_proj_fn {ρ : Representation k G F} {τ : Representation k G V} {φ : End k V}
    (hφ : (linHom τ τ).norm φ * (linHom τ τ).norm φ = (linHom τ τ).norm φ) (H : Subgroup G) :
    finrank k (range (proj (fn (G ⧸ H) ρ) τ φ)) =
      finrank k ((inv (ρ.tprod τ) H).map (((linHom τ τ).norm φ).lTensor F)) := by
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  rw [range_proj hφ, ← finrank_fn_map (ρ.tprod τ) H _
    (lTensor_comm_tprod ρ τ (e := (linHom τ τ).norm φ) (lnorm_comm τ τ φ))]
  have h1 : ∀ {M : Type} [AddCommGroup M] [Module k M] (σ : Representation k G M),
      inv σ ⊤ = σ.invariants := fun σ => by ext; simp [mem_inv]
  rw [← h1, ← h1]
  refine Eqv.finrank_map (pl (G ⧸ H)) (fun g y => ?_) ⊤ _ _ fun y => ?_
  · funext q
    rw [LinearEquiv.coe_coe, piLeft_app, fn_app, piLeft_app]
    induction y with
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  · funext q
    rw [piLeft_app, compLeft_apply, Function.comp_apply, piLeft_app]
    rw [← comp_apply, rTensor_comp_lTensor, ← lTensor_comp_rTensor, comp_apply]

/-- Comparing the invariants of `F ⊗ V` with those of its summand `F ⊗ e V`. -/
theorem finrank_map_bounds [FiniteDimensional k F] [FiniteDimensional k V]
    (e : End k V) (S : Submodule k (F ⊗[k] V)) :
    finrank k (S.map (e.lTensor F)) ≤ finrank k S ∧
      finrank k S ≤ finrank k (S.map (e.lTensor F)) + finrank k F * finrank k (ker e) := by
  refine ⟨Submodule.finrank_map_le _ _, ?_⟩
  have h := finrank_range_add_finrank_ker ((e.lTensor F) ∘ₗ S.subtype)
  rw [range_comp, Submodule.range_subtype] at h
  have h2 : finrank k (ker ((e.lTensor F) ∘ₗ S.subtype)) ≤ finrank k (ker (e.lTensor F)) := by
    rw [← Submodule.finrank_map_subtype_eq, ker_comp, Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have h3 : finrank k (ker (e.lTensor F)) = finrank k F * finrank k (ker e) := by
    rw [(Module.Flat.lTensor_exact F (exact_subtype_ker_map e)).linearMap_ker_eq,
      finrank_range_of_inj (Module.Flat.lTensor_preserves_injective_linearMap _
        (ker e).injective_subtype), finrank_tensorProduct]
  omega

end

end OrbitGeom.Tor
