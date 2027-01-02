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

public import HomologyGrowth.ReductionTheory.Det

@[expose] public section

/-!
# Determinants of isometries stabilizing `L_S`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open NumberField HomologyGrowth Module Shared FormTheory
open scoped Matrix

noncomputable section

/-- An element of a ring acting on `V` and preserving a finitely generated `ℤ`-submodule
on which the action is faithful is integral. -/
theorem isIntegral_of_pres {A V : Type} [Ring A] [AddCommGroup V] (ρ : A →+* Module.End ℤ V)
    (N : Submodule ℤ V) [Module.Finite ℤ N]
    (hN : ∀ a : A, (∀ x ∈ N, ρ a x = 0) → a = 0) (a : A) (ha : ∀ x ∈ N, ρ a x ∈ N) :
    IsIntegral ℤ a := by
  let R : Subring A :=
    { carrier := {a | ∀ x ∈ N, ρ a x ∈ N}
      mul_mem' := fun {a b} ha hb x hx => by rw [map_mul]; exact ha _ (hb x hx)
      one_mem' := fun x hx => by rw [map_one]; exact hx
      add_mem' := fun {a b} ha hb x hx => by rw [map_add]; exact add_mem (ha x hx) (hb x hx)
      zero_mem' := fun x hx => by rw [map_zero]; exact zero_mem _
      neg_mem' := fun {a} ha x hx => by rw [map_neg]; exact neg_mem (ha x hx) }
  let f : R →+* Module.End ℤ N :=
    { toFun := fun a => (ρ a).restrict a.2
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp)
      map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_add' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp) }
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a h =>
    Subtype.ext (hN _ fun x hx => congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩))
  have : IsIntegral ℤ (⟨a, ha⟩ : R) :=
    (isIntegral_algHom_iff f.toIntAlgHom hf).1 (Algebra.IsIntegral.isIntegral _)
  exact map_isIntegral_int R.subtype this

variable {X : Sp}

/-- The action of the involution on the centre. -/
theorem exists_conj (X : Sp) : ∃ τ : X.E →+* X.E,
    ∀ e, X.ι.toFun (algebraMap X.E X.D e) = algebraMap X.E X.D (τ e) := by
  have hc : ∀ e : X.E, ∃ c : X.E, X.ι.toFun (algebraMap X.E X.D e) = algebraMap X.E X.D c := by
    intro e
    refine (Algebra.IsCentral.mem_center_iff X.E).1 (Subalgebra.mem_center_iff.2 fun y ↦ ?_)
    rw [← X.ι.involutive y, ← X.ι.map_mul, ← X.ι.map_mul, Algebra.commutes]
  choose c hc using hc
  have inj := (algebraMap X.E X.D).injective
  exact ⟨{ toFun := c
           map_one' := inj (by rw [← hc, map_one, FormTheory.inv_one])
           map_mul' := fun x y ↦ inj (by
             rw [mul_comm x y, ← hc, map_mul, map_mul, ← hc, ← hc, X.ι.map_mul])
           map_zero' := inj (by rw [← hc, map_zero, FormTheory.inv_zero])
           map_add' := fun x y ↦ inj (by rw [← hc, map_add, map_add, ← hc, ← hc, X.ι.map_add]) },
    hc⟩

theorem smulE_eq (a : X.E) (x : X.V) : a • x = rmul x (algebraMap X.E X.D a) :=
  funext fun i => by rw [Pi.smul_apply, rmul, Algebra.smul_def, Algebra.commutes]

variable [Module.Finite X.E X.D]

/-- The determinant of an isometry has norm one. -/
theorem detE_conj (ha : X.h.Aniso) {τ : X.E →+* X.E}
    (hτ : ∀ e, X.ι.toFun (algebraMap X.E X.D e) = algebraMap X.E X.D (τ e))
    {g : X.GLV} (hg : g ∈ X.h.isom) :
    detE (E := X.E) (g : Mat X.D X.m) * τ (detE (g : Mat X.D X.m)) = 1 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero X.E (one_ne_zero (α := X.D))
  refine det_mul_conj τ (LinearMap.mk₂'ₛₗ τ (RingHom.id _) (fun x y => l (X.h.h x y))
    (fun x x' y => by rw [X.h.add_left, map_add])
    (fun c x y => by rw [smulE_eq, form_smul_left, hτ, ← Algebra.smul_def, map_smul])
    (fun x y y' => by rw [X.h.add_right, map_add])
    (fun c x y => by
      rw [smulE_eq, X.h.smul_right, ← Algebra.commutes, ← Algebra.smul_def, map_smul]; rfl))
    (fun y hy => ha y ?_) _ fun x y => congrArg l (hg x y)
  by_contra h0
  have := hy (rmul y (X.ι.toFun (X.h.h y y)⁻¹))
  change l (X.h.h _ y) = 0 at this
  rw [form_smul_left, X.ι.involutive, inv_mul_cancel₀ h0] at this
  exact hl this

/-- Matrices preserving a lattice are integral. -/
theorem isIntegral_of_lat {L : X.Lat} (hL : X.IsLat L) (A : Mat X.D X.m)
    (hA : ∀ x ∈ L, A *ᵥ x ∈ L) : IsIntegral ℤ A := by
  let ρ : Mat X.D X.m →+* Module.End ℤ X.V :=
    { toFun := fun A => (toEndE (E := X.E) A).restrictScalars ℤ
      map_one' := LinearMap.ext fun x => Matrix.one_mulVec x
      map_mul' := fun A B => LinearMap.ext fun x => (Matrix.mulVec_mulVec x A B).symm
      map_zero' := LinearMap.ext fun x => Matrix.zero_mulVec x
      map_add' := fun A B => LinearMap.ext fun x => Matrix.add_mulVec A B x }
  have : Module.Finite ℤ (L.restrictScalars ℤ) := Module.Finite.iff_fg.2 hL.1.restrictScalars
  refine isIntegral_of_pres ρ (L.restrictScalars ℤ) (fun A h => ?_) A hA
  have : toEndE (E := X.F) A = 0 := LinearMap.ext_on hL.2 h
  rw [← ofEnd_toEnd A, show toEnd A = 0 from LinearMap.ext fun x => LinearMap.congr_fun this x]
  rfl

theorem inLoc_detE (hd : 1 ≤ X.d) (hD : finrank X.E X.D = X.d ^ 2)
    (φ : Splitting X.E X.D X.d X.m) {S : Finset (FinPlace X.F)} {L : X.Lat} (hL : X.IsLat L)
    {s : 𝓞 X.F} (hs : IsShift S s) (g : X.GLV) (hg : ∀ x ∈ L, InLS S L (X.act g x)) :
    InLoc (algebraMap X.F X.E (oi s)) (detE (g : Mat X.D X.m)) := by
  obtain ⟨k, hk⟩ := exists_shift_all hs hL.1 (linF g) hg
  set t : X.E := algebraMap X.F X.E (oi s) ^ k
  have hint : IsIntegral ℤ (t • (g : Mat X.D X.m)) := isIntegral_of_lat hL _ fun x hx => by
    have : (t • (g : Mat X.D X.m)) *ᵥ x = (toEndE (E := X.E) (t • (g : Mat X.D X.m))) x := rfl
    rw [this, map_smul, LinearMap.smul_apply]
    have := hk x hx
    rw [← algebraMap_smul X.E] at this
    rw [show t = algebraMap X.F X.E ((s ^ k : 𝓞 X.F) : X.F) by simp [t]]
    exact this


  refine ⟨k * finrank X.E X.V, ?_⟩
  have := (isIntegral_det' (map_isIntegral_int φ hint)).pow X.d
  rw [← detE_eq hd hD, isIntegral_algebraMap_iff, detE_apply, map_smul, LinearMap.det_smul] at this
  rw [pow_mul]
  exact this

end

end ReductionTheory
