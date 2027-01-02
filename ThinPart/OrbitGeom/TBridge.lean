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

public import ThinPart.OrbitGeom.TRed
public import ThinPart.OrbitGeom.TSplit

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open Representation TensorProduct

variable {G M X : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulAction G X] [Fintype X]

/-- Contraction on `Z ⊗ M`. -/
def ctrT (Z : AddSubgroup (X → ℤ)) (l : M →+ ℤ) : ten Z M →+ Z :=
  ((ctr l).comp (ten Z M).subtype).codRestrict Z fun f => f.2 l

/-- Pure tensor in `Z ⊗ M`. -/
def pureT {Z : AddSubgroup (X → ℤ)} (z : Z) (m : M) : ten Z M := ⟨pure z m, pure_mem z.2 m⟩

theorem expandT {κ : Type} [Fintype κ] (b : Basis κ ℤ M) {Z : AddSubgroup (X → ℤ)}
    (f : ten Z M) : f = ∑ j, pureT (ctrT Z (co b j) f) (b j) := by
  apply Subtype.ext
  rw [AddSubgroup.val_finsetSum]; exact expand b f.1

theorem ctrT_pure {Z : AddSubgroup (X → ℤ)} (l : M →+ ℤ) (z : Z) (m : M) :
    ctrT Z l (pureT z m) = l m • z :=
  Subtype.ext (funext fun x => by change l (z.1 x • m) = l m * z.1 x; simp [mul_comm])

section
variable (p : ℕ) [Fact p.Prime] {Z : AddSubgroup (X → ℤ)} {F : Type} [AddCommGroup F]
  [Module (ZMod p) F] (q : Z →+ F)

/-- The reduction map `Z ⊗ M → F ⊗ M/p`. -/
def redT : ten Z M →+ F ⊗[ZMod p] QM p (⊥ : AddSubgroup M) :=
  ∑ j, ((TensorProduct.mk (ZMod p) F _).flip (QM.mk p ⊥ (bas M j))).toAddMonoidHom.comp
    (q.comp (ctrT Z (co (bas M) j)))

theorem redT_app (f : ten Z M) :
    (redT p q) f = ∑ j, q (ctrT Z (co (bas M) j) f) ⊗ₜ[ZMod p] QM.mk p ⊥ (bas M j) := by
  simp [redT]

theorem redT_pure (z : Z) (m : M) : (redT p q) (pureT z m) = q z ⊗ₜ[ZMod p] QM.mk p ⊥ m := by
  rw [redT_app, expand_red (bas M) p (QM.mk p ⊥ m), tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ctrT Z (co (bas M) j) (pureT z m) = co (bas M) j m • z :=
    ctrT_pure _ _ _
  rw [this, map_zsmul, redF_mk, ← Int.cast_smul_eq_zsmul (ZMod p), smul_tmul]

theorem redT_surj (hq : Function.Surjective q) : Function.Surjective ((redT (M := M) p q)) := by
  intro y
  induction y with
  | tmul a v =>
    obtain ⟨z, rfl⟩ := hq a
    obtain ⟨m, rfl⟩ := QM.mk_surj v
    exact ⟨_, redT_pure p q z m⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x + y, map_add _ _ _⟩

/-- Contracting `F ⊗ M/p` against a functional. -/
def ctrR (l : M →+ ℤ) : F ⊗[ZMod p] QM p (⊥ : AddSubgroup M) →ₗ[ZMod p] F :=
  (TensorProduct.rid (ZMod p) F).toLinearMap ∘ₗ (redF p l).lTensor F

theorem ctrR_redT (l : M →+ ℤ) (f : ten Z M) : ctrR p l ((redT p q) f) = q (ctrT Z l f) := by
  rw [redT_app, map_sum]
  conv_rhs => rw [expandT (bas M) f, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ctrT Z l (pureT (ctrT Z (co (bas M) j) f) (bas M j)) =
      l (bas M j) • ctrT Z (co (bas M) j) f :=
    ctrT_pure _ _ _
  rw [this, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p)]
  simp [ctrR, redF_mk]

theorem redT_eq_zero {Z' : AddSubgroup (X → ℤ)} (hq : ∀ z : Z, q z = 0 ↔ (z : X → ℤ) ∈ Z')
    (f : ten Z M) : (redT p q) f = 0 ↔ (f : X → M) ∈ ten Z' M := by
  constructor
  · intro h l
    have := ctrR_redT p q l f
    rw [h, map_zero] at this
    exact (hq _).1 this.symm
  · intro h
    rw [redT_app]
    exact Finset.sum_eq_zero fun j _ => by rw [(hq _).2 (h (co (bas M) j)), zero_tmul]

variable (a : Act G M) (hZ : (pact G X ℤ).Stable Z) {ρ : Representation (ZMod p) G F}
  (hρ : ∀ g z, q ((pact G X ℤ).sub Z hZ g z) = ρ g (q z))
include hρ

theorem redT_eqv (g : G) (f : ten Z M) :
    (redT p q) ((a.diag X).sub _ (stable_ten a hZ) g f) = ρ.tprod (a.red p) g ((redT p q) f) := by
  rw [expandT (bas M) f, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [redT_pure, Representation.tprod_apply, map_tmul, ← hρ, Act.rep_mk, ← redT_pure]
  exact congrArg _ (Subtype.ext (funext fun x => map_zsmul (a g) _ _))

theorem redT_nrm (f : ten Z M) :
    (redT p q) (((a.diag X).sub _ (stable_ten a hZ)).nrm ⊤ f) =
      (ρ.tprod (a.red p)).norm ((redT p q) f) := by
  rw [Act.nrm_app, map_sum, norm_app]
  exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun g => redT_eqv p q a hZ hρ g f

end

/-- An additive subgroup as a subspace. -/
def toSub (p : ℕ) {W : Type} [AddCommGroup W] [Module (ZMod p) W] (S : AddSubgroup W) :
    Submodule (ZMod p) W := { S with smul_mem' := fun c _ h => zmod_smul_mem (K := S) h c }

end

end OrbitGeom.Tor
