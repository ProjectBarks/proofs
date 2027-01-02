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

public import ThinPart.OrbitGeom.TLat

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

variable {G M N : Type} [Group G] [Fintype G] [AddCommGroup M] [AddCommGroup N]

/-- The subgroup `n • M`. -/
def mulS (n : ℕ) (M : Type) [AddCommGroup M] : AddSubgroup M := (nsmulAddMonoidHom (α := M) n).range

theorem mem_mulS {n : ℕ} {x : M} : x ∈ mulS n M ↔ ∃ y, n • y = x := Iff.rfl

/-- `M / (S + p M)` as a vector space over `ZMod p`. -/
def QM (p : ℕ) (S : AddSubgroup M) : Type := M ⧸ (S ⊔ mulS p M)

namespace QM
variable (p : ℕ) (S : AddSubgroup M)

instance : AddCommGroup (QM p S) := inferInstanceAs (AddCommGroup (M ⧸ (S ⊔ mulS p M)))

def mk : M →+ QM p S := QuotientAddGroup.mk' (S ⊔ mulS p M)

variable {p S}
theorem mk_surj : Function.Surjective (mk p S) := QuotientAddGroup.mk'_surjective _

theorem mk_eq_zero {x : M} : mk p S x = 0 ↔ x ∈ S ⊔ mulS p M := QuotientAddGroup.eq_zero_iff x

theorem nsmul_zero' (x : QM p S) : p • x = 0 := by
  obtain ⟨y, rfl⟩ := mk_surj x
  rw [← map_nsmul, mk_eq_zero]; exact AddSubgroup.mem_sup_right ⟨y, rfl⟩

instance : Module (ZMod p) (QM p S) := AddCommGroup.zmodModule nsmul_zero'

theorem mk_eq_zero' (h : ∀ x : M, p • x ∈ S) {x : M} : mk p S x = 0 ↔ x ∈ S := by
  rw [mk_eq_zero, sup_eq_left.2 (by rintro _ ⟨y, rfl⟩; exact h y)]

variable {W : Type} [AddCommGroup W] [Module (ZMod p) W]

/-- Lift an additive map. -/
def lift (f : M →+ W) (hf : ∀ x ∈ S, f x = 0) : QM p S →ₗ[ZMod p] W :=
  AddMonoidHom.toZModLinearMap p (QuotientAddGroup.lift (S ⊔ mulS p M) f (sup_le hf (by
    rintro _ ⟨y, rfl⟩
    change f (p • y) = 0
    rw [map_nsmul]; exact ZModModule.char_nsmul_eq_zero p _)))

theorem lift_mk (f : M →+ W) (hf : ∀ x ∈ S, f x = 0) (x : M) : lift f hf (mk p S x) = f x := rfl

theorem ext {f g : QM p S →ₗ[ZMod p] W} (h : ∀ x, f (mk p S x) = g (mk p S x)) : f = g :=
  LinearMap.ext fun x => by obtain ⟨y, rfl⟩ := mk_surj x; exact h y

def map {T : AddSubgroup N} (f : M →+ N) (hf : ∀ x ∈ S, f x ∈ T) :
    QM p S →ₗ[ZMod p] QM p T :=
  lift ((mk p T).comp f) fun x hx => mk_eq_zero.2 (AddSubgroup.mem_sup_left (hf x hx))

theorem map_mk {T : AddSubgroup N} (f : M →+ N) (hf : ∀ x ∈ S, f x ∈ T) (x : M) :
    map (p := p) f hf (mk p S x) = mk p T (f x) := rfl

instance [Module.Finite ℤ M] [NeZero p] : Finite (QM p S) := by
  refine Finite.of_surjective ((ModN.liftEquiv (n := p) (G := M) (M := QM p S)).symm ⟨mk p S, fun y => by
    exact nsmul_zero' _⟩) fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surj x; exact ⟨ModN.mkQ p y, rfl⟩

instance [Module.Finite ℤ M] [NeZero p] : Module.Finite (ZMod p) (QM p S) := .of_finite

end QM

/-- The induced representation on `M / (S + pM)`. -/
def Act.rep (a : Act G M) (p : ℕ) (S : AddSubgroup M) (hS : a.Stable S) :
    Representation (ZMod p) G (QM p S) where
  toFun g := QM.map (a g) (hS g)
  map_one' := QM.ext fun x => congrArg (QM.mk p S) (a.one_app x)
  map_mul' g h := QM.ext fun x => congrArg (QM.mk p S) (a.mul_app g h x)

theorem Act.rep_mk (a : Act G M) (p : ℕ) (S : AddSubgroup M) (hS : a.Stable S) (g : G) (x : M) :
    a.rep p S hS g (QM.mk p S x) = QM.mk p S (a g x) := rfl

theorem Act.stable_bot (a : Act G M) : a.Stable ⊥ := fun g x hx => by
  rw [AddSubgroup.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- Reduction modulo `p`. -/
abbrev Act.red (a : Act G M) (p : ℕ) : Representation (ZMod p) G (QM p (⊥ : AddSubgroup M)) :=
  a.rep p ⊥ a.stable_bot

theorem mk_bot_eq_zero {p : ℕ} {x : M} : QM.mk p ⊥ x = 0 ↔ ∃ y, p • y = x := by
  rw [QM.mk_eq_zero, bot_sup_eq]; rfl

/-- A functional reduced modulo `p`. -/
def redF (p : ℕ) (l : M →+ ℤ) : QM p (⊥ : AddSubgroup M) →ₗ[ZMod p] ZMod p :=
  QM.lift ((Int.castAddHom (ZMod p)).comp l) fun x hx => by rw [AddSubgroup.mem_bot.1 hx, map_zero]

theorem redF_mk (p : ℕ) (l : M →+ ℤ) (x : M) : redF p l (QM.mk p ⊥ x) = l x := rfl

theorem expand_red {κ : Type} [Fintype κ] (b : Basis κ ℤ M) (p : ℕ)
    (v : QM p (⊥ : AddSubgroup M)) : v = ∑ j, redF p (co b j) v • QM.mk p ⊥ (b j) := by
  obtain ⟨x, rfl⟩ := QM.mk_surj v
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, redF_mk, Int.cast_smul_eq_zsmul]; rfl

theorem card_eq_pow {p : ℕ} [Fact p.Prime] (W : Type) [AddCommGroup W] [Module (ZMod p) W]
    [Module.Finite (ZMod p) W] : Nat.card W = p ^ finrank (ZMod p) W := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

end

end OrbitGeom.Tor
