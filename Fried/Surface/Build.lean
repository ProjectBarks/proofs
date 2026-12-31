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

public import Fried.Surface.Pair
public import Fried.Surface.Comb

/-! From a connected tiling to a gluing. -/

@[expose] public section


namespace Fried.Surface

open Equiv Function

lemma reflTransGen_of_sameCycle {Q : Type} [Finite Q] {f : Perm Q} {R : Q → Q → Prop}
    (hR : ∀ a, R a (f a)) {q r : Q} (h : f.SameCycle q r) : Relation.ReflTransGen R q r := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow]
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (ih ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩).tail (hR _)

/-- Forward reachability in a connected gluing. -/
lemma Gluing.reach {Q : Type} [Finite Q] {G : Gluing Q} (h : G.Connected) (q r : Q) :
    Relation.ReflTransGen (fun x y => G.right x = y ∨ G.up x = y) q r := by
  let R : Q → Q → Prop := fun x y => G.right x = y ∨ G.up x = y
  suffices Relation.ReflTransGen R q r ∧ Relation.ReflTransGen R r q from this.1
  induction h.2 q r with
  | rel x y hxy =>
    refine ⟨.single hxy, ?_⟩
    rcases hxy with rfl | rfl
    · exact reflTransGen_of_sameCycle (f := G.right) (fun a => Or.inl rfl) ⟨-1, by simp⟩
    · exact reflTransGen_of_sameCycle (f := G.up) (fun a => Or.inr rfl) ⟨-1, by simp⟩
  | refl => exact ⟨.refl, .refl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

/-- The shared gluing of a connected tiling. -/
def Tiling.glue {Q A B : Type} [Finite Q] (T : Tiling Q A B) (hr : Surjective T.row)
    (hc : Surjective T.col) (h : T.Connected) : Fried.Gluing A B Q :=
  ⟨inferInstance, T.row, T.col, T.right, T.up, T.row_iff, T.col_iff, hr, hc, h.1, Gluing.reach h⟩

end Fried.Surface
