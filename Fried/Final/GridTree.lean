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

public import Fried.Growth.Tree

/-! A gluing from two permutations, and forward walks in its Bass–Serre tree that may shift
both ways along the walls. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Final

open Function Fried.Growth

noncomputable section

section Build
variable {Q : Type} [Finite Q]

/-- Two cells lie on a common cylinder of `σ`. -/
def SameCyl (σ : Equiv.Perm (Fr Q)) (q r : Q) : Prop :=
  σ.SameCycle (q, false) (r, false) ∨ σ.SameCycle (q, false) (r, true)

variable {σ : Equiv.Perm (Fr Q)} (hσ : ∀ x, σ (halfTurn x) = halfTurn (σ.symm x))
include hσ

lemma sameCycle_turn [Finite Q] {x y : Fr Q} (h : σ.SameCycle x y) :
    σ.SameCycle (halfTurn x) (halfTurn y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow]; clear h
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    refine ih.trans (Equiv.Perm.sameCycle_apply_right.1 ?_)
    rw [hσ, Equiv.symm_apply_apply]

lemma sameCyl_iff [Finite Q] (x y : Fr Q) :
    (σ.SameCycle x y ∨ σ.SameCycle (halfTurn x) y) ↔ SameCyl σ x.1 y.1 := by
  obtain ⟨q, a⟩ := x; obtain ⟨r, b⟩ := y
  have h1 : σ.SameCycle (q, true) (r, true) ↔ σ.SameCycle (q, false) (r, false) :=
    ⟨sameCycle_turn hσ (x := (q, true)) (y := (r, true)),
      sameCycle_turn hσ (x := (q, false)) (y := (r, false))⟩
  have h2 : σ.SameCycle (q, true) (r, false) ↔ σ.SameCycle (q, false) (r, true) :=
    ⟨sameCycle_turn hσ (x := (q, true)) (y := (r, false)),
      sameCycle_turn hσ (x := (q, false)) (y := (r, true))⟩
  cases a <;> cases b <;> simp only [SameCyl, halfTurn, Bool.not_false, Bool.not_true, h1, h2] <;>
    exact or_comm

lemma sameCyl_trans {q r s : Q} (h1 : SameCyl σ q r) (h2 : SameCyl σ r s) : SameCyl σ q s := by
  have gen : ∀ a b c : Fr Q, (σ.SameCycle a b ∨ σ.SameCycle (halfTurn a) b) →
      (σ.SameCycle b c ∨ σ.SameCycle (halfTurn b) c) →
      (σ.SameCycle a c ∨ σ.SameCycle (halfTurn a) c) := by
    rintro a b c (h | h) (h' | h')
    · exact .inl (h.trans h')
    · exact .inr ((sameCycle_turn hσ h).trans h')
    · exact .inr (h.trans h')
    · exact .inl (by simpa using (sameCycle_turn hσ h).trans h')
  exact (sameCyl_iff hσ (q, false) (s, false)).1 (gen _ _ _ ((sameCyl_iff hσ (q, false) (r, false)).2 h1)
    ((sameCyl_iff hσ (r, false) (s, false)).2 h2))

lemma sameCyl_symm {q r : Q} (h : SameCyl σ q r) : SameCyl σ r q := by
  rcases h with h | h
  · exact .inl h.symm
  · exact .inr (sameCycle_turn hσ h.symm)

/-- The setoid of cylinders. -/
def cylSetoid : Setoid Q := ⟨SameCyl σ, fun _ => .inl .rfl, sameCyl_symm hσ, sameCyl_trans hσ⟩

end Build

/-- The gluing determined by two permutations of oriented cells; rows and columns are their
cylinders. -/
def mkGluing {Q : Type} [Finite Q] [Nonempty Q] (r u : Equiv.Perm (Fr Q))
    (hr : ∀ x, r (halfTurn x) = halfTurn (r.symm x))
    (hu : ∀ x, u (halfTurn x) = halfTurn (u.symm x))
    (hr' : ∀ x, r x ≠ halfTurn x) (hu' : ∀ x, u x ≠ halfTurn x)
    (hc : ∀ q q' : Q, Relation.EqvGen
      (fun a b => (r (a, false)).1 = b ∨ (r (a, true)).1 = b ∨
        (u (a, false)).1 = b ∨ (u (a, true)).1 = b) q q')
    (hb : ∀ x, halfTurn (u.symm (r.symm x)) ≠ x) :
    HalfGluing (Quotient (cylSetoid hr)) (Quotient (cylSetoid hu)) Q where
  finite := inferInstance
  row := Quotient.mk _
  col := Quotient.mk _
  right := r
  up := u
  right_turn := hr
  up_turn := hu
  right_ne := hr'
  up_ne := hu'
  sameCycle_right x y := (sameCyl_iff hr x y).trans ⟨fun h => Quotient.sound h, Quotient.exact⟩
  sameCycle_up x y := (sameCyl_iff hu x y).trans ⟨fun h => Quotient.sound h, Quotient.exact⟩
  row_surj := Quotient.mk_surjective
  col_surj := Quotient.mk_surjective
  nonempty := inferInstance
  connected := hc
  noBigon := hb

/-! ### Forward walks -/

section Walk
variable {A B Q : Type} {G : HalfGluing A B Q}

/-- One step left. -/
def leftF (G : HalfGluing A B Q) (x : Fr Q) (u : Fib G) : Fib G :=
  (u.1, step G (hr G (G.right.symm x)) u.2)

lemma not_back_left {x : Fr Q} {u : Fib G} (h : ¬ Back u.1.1 (u.2, x)) :
    ¬ Back (leftF G x u).1.1 ((leftF G x u).2, G.right.symm x) := by
  obtain ⟨⟨_ | ⟨o, st⟩, hg⟩, g⟩ := u
  · exact id
  · intro h'
    refine h (Eq.trans ?_ h')
    have := rt_sl (G := G) ((sl G).symm (g, x))
    rwa [Equiv.apply_symm_apply] at this

/-- `Adv G n x u y v`: from the corner `x` with label `u` one reaches the corner `y` with label
`v` by `n` upward steps and any number of sideways steps. -/
inductive Adv (G : HalfGluing A B Q) : ℕ → Fr Q → Fib G → Fr Q → Fib G → Prop
  | refl (x u) : Adv G 0 x u x u
  | up {n x u y v} : Adv G n (G.up x) (crossF x u) y v → Adv G (n + 1) x u y v
  | right {n x u y v} : Adv G n (G.right x) (mvF (false, x) u) y v → Adv G n x u y v
  | left {n x u y v} : Adv G n (G.right.symm x) (leftF G x u) y v → Adv G n x u y v

lemma Adv.trans {m n : ℕ} {x y z : Fr Q} {u v w : Fib G} (h : Adv G m x u y v)
    (h' : Adv G n y v z w) : Adv G (m + n) x u z w := by
  induction h with
  | refl => simpa using h'
  | up _ ih => rw [Nat.succ_add]; exact .up (ih h')
  | right _ ih => exact .right (ih h')
  | left _ ih => exact .left (ih h')

/-- Depth with unit weights. -/
abbrev dep1 (u : Fib G) : ℕ := dep (fun _ => 1) u

lemma Adv.dep {n : ℕ} {x y : Fr Q} {u v : Fib G} (h : Adv G n x u y v)
    (hb : ¬ Back u.1.1 (u.2, x)) : dep1 v = dep1 u + n := by
  induction h with
  | refl => rfl
  | up _ ih => rw [ih (not_back_down hb)]; simp only [dep1]; rw [dep_down _ hb]; omega
  | right _ ih => exact ih (not_back_sl hb)
  | left _ ih => exact ih (not_back_left hb)

lemma Adv.dep_root {n : ℕ} {x y : Fr Q} {v : Fib G} (h : Adv G n x (root G) y v) : dep1 v = n := by
  rw [h.dep (u := root G) id]; exact Nat.zero_add _

end Walk

end
end Fried.Final
