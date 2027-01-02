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

public import Mathlib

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

/-- An action of `G` on an abelian group. -/
abbrev Act (G M : Type) [Group G] [AddCommGroup M] := G →* AddMonoid.End M

variable {G M N X : Type} [Group G] [Fintype G] [AddCommGroup M] [AddCommGroup N]
  [MulAction G X] [Fintype X]

/-- The permutation action on functions. -/
def pact (G X M : Type) [Group G] [MulAction G X] [AddCommGroup M] : Act G (X → M) where
  toFun g := { toFun := fun f x => f (g⁻¹ • x), map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_one' := by ext; simp; rfl
  map_mul' a b := by ext; simp [mul_smul]; rfl

theorem pact_app (g : G) (f : X → M) (x : X) : pact G X M g f x = f (g⁻¹ • x) := rfl

namespace Act
variable (a : Act G M)

theorem mul_app (g h : G) (x : M) : a (g * h) x = a g (a h x) := by rw [map_mul]; rfl
theorem one_app (x : M) : a 1 x = x := by rw [map_one]; rfl
theorem inv_app (g : G) (x : M) : a g⁻¹ (a g x) = x := by rw [← mul_app, inv_mul_cancel, one_app]
theorem app_inv (g : G) (x : M) : a g (a g⁻¹ x) = x := by rw [← mul_app, mul_inv_cancel, one_app]

/-- Fixed points of a subgroup. -/
def fix (H : Subgroup G) : AddSubgroup M where
  carrier := {x | ∀ g ∈ H, a g x = x}
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  zero_mem' g _ := map_zero _
  neg_mem' hx g hg := by rw [map_neg, hx g hg]

theorem mem_fix {H : Subgroup G} {x : M} : x ∈ a.fix H ↔ ∀ g ∈ H, a g x = x := Iff.rfl

/-- Fixed points. -/
abbrev inv : AddSubgroup M := a.fix ⊤

theorem mem_inv {x : M} : x ∈ a.inv ↔ ∀ g, a g x = x := by simp [mem_fix]

/-- The norm over a subgroup. -/
def nrm (H : Subgroup G) : M →+ M where
  toFun x := ∑ g : H, a g x
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem nrm_app (H : Subgroup G) (x : M) : a.nrm H x = ∑ g : H, a g x := rfl

theorem nrm_mem (H : Subgroup G) (x : M) : a.nrm H x ∈ a.fix H := fun g hg => by
  rw [nrm_app, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : H)) _ _ fun h => (a.mul_app _ _ _).symm

theorem nrm_of_mem {H : Subgroup G} {x : M} (hx : x ∈ a.fix H) : a.nrm H x = Nat.card H • x := by
  rw [nrm_app, Finset.sum_congr rfl fun (g : H) _ => hx g g.2, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- Stability of a subgroup. -/
def Stable (S : AddSubgroup M) : Prop := ∀ g, ∀ x ∈ S, a g x ∈ S

/-- Restriction to a stable subgroup. -/
def sub (S : AddSubgroup M) (hS : a.Stable S) : Act G S where
  toFun g := ((a g).comp S.subtype).codRestrict S fun x => hS g x x.2
  map_one' := by ext x; exact a.one_app x
  map_mul' g h := by ext x; exact a.mul_app g h x

theorem sub_app (S : AddSubgroup M) (hS : a.Stable S) (g : G) (x : S) :
    (a.sub S hS g x : M) = a g x := rfl

/-- The diagonal action on `X → M`. -/
def diag (X : Type) [MulAction G X] : Act G (X → M) where
  toFun g := { toFun := fun f x => a g (f (g⁻¹ • x))
               map_zero' := by ext; simp
               map_add' := fun _ _ => by ext; simp }
  map_one' := by ext; simp [one_app]; rfl
  map_mul' g h := by ext; simp [mul_smul, mul_app]; rfl

theorem diag_app (g : G) (f : X → M) (x : X) : a.diag X g f x = a g (f (g⁻¹ • x)) := rfl

end Act

/-- Contraction of `f : X → M` against a functional. -/
def ctr (l : M →+ ℤ) : (X → M) →+ (X → ℤ) := l.compLeft X

theorem ctr_app (l : M →+ ℤ) (f : X → M) (x : X) : ctr l f x = l (f x) := rfl

/-- The pure tensor. -/
def pure (z : X → ℤ) (m : M) : X → M := fun x => z x • m

/-- `Z ⊗ M` inside `X → M`. -/
def ten (Z : AddSubgroup (X → ℤ)) (M : Type) [AddCommGroup M] : AddSubgroup (X → M) where
  carrier := {f | ∀ l : M →+ ℤ, ctr l f ∈ Z}
  add_mem' hf hg l := by rw [map_add]; exact Z.add_mem (hf l) (hg l)
  zero_mem' l := by rw [map_zero]; exact Z.zero_mem
  neg_mem' hf l := by rw [map_neg]; exact Z.neg_mem (hf l)

theorem mem_ten {Z : AddSubgroup (X → ℤ)} {f : X → M} :
    f ∈ ten Z M ↔ ∀ l : M →+ ℤ, ctr l f ∈ Z := Iff.rfl

theorem ten_mono {Z Z' : AddSubgroup (X → ℤ)} (h : Z' ≤ Z) : ten Z' M ≤ ten Z M :=
  fun _ hf l => h (hf l)

theorem pure_mem {Z : AddSubgroup (X → ℤ)} {z : X → ℤ} (hz : z ∈ Z) (m : M) :
    pure z m ∈ ten Z M := fun l => by
  have : ctr l (pure z m) = l m • z := by ext x; simp [ctr_app, pure, mul_comm]
  rw [this]; exact Z.zsmul_mem hz _

/-- The map induced by `ι : M →+ N`. -/
def tmap (ι : M →+ N) : (X → M) →+ (X → N) := ι.compLeft X

theorem tmap_app (ι : M →+ N) (f : X → M) (x : X) : tmap ι f x = ι (f x) := rfl

theorem tmap_mem {Z : AddSubgroup (X → ℤ)} (ι : M →+ N) {f : X → M} (hf : f ∈ ten Z M) :
    tmap ι f ∈ ten Z N := fun l => hf (l.comp ι)

theorem stable_ten (a : Act G M) {Z : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z) :
    (a.diag X).Stable (ten Z M) := fun g f hf l => hZ g _ (hf (l.comp (a g)))

/-- A chosen basis. -/
def bas (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Basis (Fin (finrank ℤ M)) ℤ M := finBasis ℤ M

/-- The dual coordinate. -/
def co {κ : Type} (b : Basis κ ℤ M) (j : κ) : M →+ ℤ := (b.coord j).toAddMonoidHom

theorem expand {κ : Type} [Fintype κ] (b : Basis κ ℤ M) (f : X → M) :
    f = ∑ j, pure (ctr (co b j) f) (b j) := by
  ext x
  simp [pure, ctr_app, co]

theorem mem_ten_iff {κ : Type} [Fintype κ] (b : Basis κ ℤ M) {Z : AddSubgroup (X → ℤ)}
    {f : X → M} : f ∈ ten Z M ↔ ∀ j, ctr (co b j) f ∈ Z :=
  ⟨fun h j => h _, fun h => by
    rw [expand b f]; exact AddSubgroup.sum_mem _ fun j _ => pure_mem (h j) _⟩

/-- Induction principle for `Z ⊗ M`. -/
theorem ten_ind [Module.Free ℤ M] [Module.Finite ℤ M] {Z : AddSubgroup (X → ℤ)}
    (P : (X → M) → Prop) (h0 : P 0) (hp : ∀ z ∈ Z, ∀ m, P (pure z m))
    (ha : ∀ f g, P f → P g → P (f + g)) {f : X → M} (hf : f ∈ ten Z M) : P f := by
  rw [expand (bas M) f]
  exact Finset.sum_induction _ P ha h0 fun j _ => hp _ (hf _) _

end

end OrbitGeom.Tor
