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

public import FunctionFieldKernel.Inputs.WalkDef
public import FunctionFieldKernel.Trees.Reach

/-!
# The interface for finiteness of stabilizers and orbits on the trees

`Cob` states, for any system of splittings of `D` at the trees `Z.Tv`, that `Γ` acts on
the product of the trees with finite stabilizers and finitely many orbits.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

namespace Inputs

open KernelCore KernelCore.Trees

noncomputable section

/-- An element of `Γ` as a unit of `D`. -/
def gamU (Z : Setup) : Z.Gamma →* Z.Dˣ :=
  ({ toFun := fun g => (g : Z.G).val, map_one' := rfl, map_mul' := fun _ _ => rfl } :
    Z.Gamma →* Z.D).toHomUnits

@[simp] theorem coe_gamU (Z : Setup) (g : Z.Gamma) : (gamU Z g : Z.D) = (g : Z.G).val := rfl

/-- `Y` is a system of splittings of `D` at `∞` and at the places of `S`. -/
structure IsSys (Z : Setup) {F : Z.Tv → Type} [∀ i, Field (F i)] [∀ i, DVal (F i)]
    [∀ i, _root_.Algebra Z.k (F i)] (Y : Sys Z.k Z.D F) : Prop where
  nrd_eq : ∀ x, Y.nrd x = KernelCore.nrd x
  trd_eq : ∀ x, Y.trd x = KernelCore.trd x
  mem_OS : ∀ x, x ∈ Y.OS ↔ Z.InS x
  ord_eq : ∀ i c, ordF F i c = treeOrd Z i c
  q_eq : ∀ i, qres (F i) = treeQ Z i

/-- Finite stabilizers and finitely many orbits. -/
def CobOn (Z : Setup) {F : Z.Tv → Type} [∀ i, Field (F i)] [∀ i, DVal (F i)]
    [∀ i, _root_.Algebra Z.k (F i)] (Y : Sys Z.k Z.D F) : Prop :=
  (∀ x : Tr F, {g : Z.Gamma | Y.mv (gamU Z g) x = x}.Finite) ∧
    ∃ R : Finset (Tr F), ∀ x : Tr F, ∃ g : Z.Gamma, Y.mv (gamU Z g) x ∈ R

/-- The contract for finiteness of stabilizers and orbits. -/
def Contract.Cob : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z →
    ∀ (F : Z.Tv → Type) [∀ i, Field (F i)] [∀ i, DVal (F i)] [∀ i, _root_.Algebra Z.k (F i)]
      (Y : Sys Z.k Z.D F), IsSys Z Y → CobOn Z Y

/-- The walk model attached to a system of splittings, for the action `Y.mulAction (gamU Z)`. -/
def modelOf (Z : Setup) {F : Z.Tv → Type} [∀ i, Field (F i)] [∀ i, DVal (F i)]
    [∀ i, _root_.Algebra Z.k (F i)] (Y : Sys Z.k Z.D F) (hY : IsSys Z Y) (hC : CobOn Z Y) :
    @Crit.Model Z.Gamma (Tr F) _ (Y.mulAction (gamU Z)) :=
  letI := Y.mulAction (gamU Z)
  have hn : ∀ g : Z.Gamma, Y.nrd (gamU Z g) = 1 := fun g => (hY.nrd_eq _).trans (g : Z.G).norm_eq
  model Z.Gamma (fun g x y i => Sys.dst_mv Y (gamU Z g) x y i)
    (fun g x => Sys.same_mv Y (hn g) x)
    (fun x => ((hC.1 x).subset fun _ h => MulAction.mem_stabilizer_iff.1 h).to_subtype)
    (by
      obtain ⟨R, hR⟩ := hC.2
      refine Finite.of_surjective (fun r : R => (Quotient.mk _ r.1 :
        MulAction.orbitRel.Quotient Z.Gamma (Tr F))) fun q => ?_
      induction q using Quotient.inductionOn with | h x =>
      obtain ⟨g, hg⟩ := hR x
      exact ⟨⟨_, hg⟩, Quotient.sound ⟨g, rfl⟩⟩)

end

end Inputs
