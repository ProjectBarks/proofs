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

public import Fried.Surface.Comb
public import Fried.Surface.Cyclic

/-! Tilings of bipartite graphs and of cyclic data. -/

@[expose] public section

namespace Fried.Surface

open Equiv

/-- The edges of a bipartite graph. -/
abbrev Edge {A B : Type} (E : A → B → Prop) := {t : A × B // E t.1 t.2}

/-- A tiling with one square per edge of `E`. -/
noncomputable def Tiling.ofGraph {A B : Type} (E : A → B → Prop) [Fintype (Edge E)] :
    Tiling (Edge E) A B :=
  Tiling.ofKey (fun q => q.1.1) (fun q => q.1.2) (fun q => (Fintype.equivFin (Edge E) q : ℕ))
    (fun _ _ _ h => (Fintype.equivFin _).injective (Fin.ext h))
    (fun _ _ _ h => (Fintype.equivFin _).injective (Fin.ext h))

/-- Connectedness in the form used by `ThurstonRealizes` and `Converse`. -/
theorem Tiling.connected_of_matrix {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (Ω : Matrix A B ℕ)
    {Q : Type} [Finite Q] (T : Tiling Q A B) (hT : ∀ a b, 0 < Ω a b → ∃ q, T.row q = a ∧ T.col q = b)
    [Nonempty Q] (hk : ∃ k : ℕ, ∀ i j, 0 < ((1 + bipartiteAdj Ω) ^ k) i j) : T.Connected := by
  classical
  obtain ⟨k, hk⟩ := hk
  let R : A → A → Prop := fun a a' => ∃ q r, T.row q = a ∧ T.row r = a' ∧ T.col q = T.col r
  -- invariant: every vertex reachable from `a` is attached to a row reachable from `a`
  let P : A → A ⊕ B → Prop := fun a v => match v with
    | .inl a' => Relation.ReflTransGen R a a'
    | .inr b => ∃ q, T.col q = b ∧ Relation.ReflTransGen R a (T.row q)
  refine T.connected fun a a' => ?_
  have step : ∀ u v, 0 < (1 + bipartiteAdj Ω) u v → P a u → P a v := by
    intro u v huv hu
    by_cases e : u = v
    · exact e ▸ hu
    rw [Matrix.add_apply, Matrix.one_apply_ne e, zero_add] at huv
    rcases u with u | u <;> rcases v with v | v <;> simp [bipartiteAdj] at huv
    · obtain ⟨q, h1, h2⟩ := hT u v huv
      exact ⟨q, h2, h1 ▸ hu⟩
    · obtain ⟨q, h1, h2⟩ := hT v u huv
      obtain ⟨r, h3, h4⟩ := hu
      exact h4.tail ⟨r, q, rfl, h1, h3.trans h2.symm⟩
  have : ∀ (n : ℕ) v, 0 < ((1 + bipartiteAdj Ω) ^ n) (.inl a) v → P a v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases e : (.inl a : A ⊕ B) = v
      · subst e; exact Relation.ReflTransGen.refl
      · simp [Matrix.one_apply_ne e] at hv
    | succ n ih =>
      intro v hv
      rw [pow_succ, Matrix.mul_apply] at hv
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv.ne'
      exact step u v (Nat.pos_of_ne_zero (right_ne_zero_of_mul hu))
        (ih u (Nat.pos_of_ne_zero (left_ne_zero_of_mul hu)))
  exact this k (.inl a') (hk _ _)

variable {x : ℝ} (D : CyclicDatum x)

/-- The equivariant tiling of a cyclic datum. -/
noncomputable def cTiling : Tiling (CSq D) (CA D) (CB D) :=
  Tiling.ofKey cRow cCol cKey (fun _ _ => cKey_inj_row) (fun _ _ => cKey_inj_col)

variable {D}

@[simp] lemma cTiling_row (q : CSq D) : (cTiling D).row q = cRow q := rfl
@[simp] lemma cTiling_col (q : CSq D) : (cTiling D).col q = cCol q := rfl

instance : Nonempty (CSq D) := ⟨⟨((⟨_, D.has_single⟩, 0), false), Or.inl rfl⟩⟩

/-- Shifting is an automorphism of the tiling. -/
theorem cTiling_aut (s : ZMod D.m) : (cTiling D).Aut (shiftSq s) :=
  ⟨cycPerm_comm (fun _ _ => cKey_inj_row) _ _ (shiftA D s).injective (cRow_shift s) (cKey_shift s),
   cycPerm_comm (fun _ _ => cKey_inj_col) _ _ (shiftB D s).injective (cCol_shift s) (cKey_shift s)⟩

variable (D) in
theorem cTiling_connected : (cTiling D).Connected := by
  refine (cTiling D).connected fun a a' => ?_
  let R : CA D → CA D → Prop := fun a a' =>
    ∃ q r, (cTiling D).row q = a ∧ (cTiling D).row r = a' ∧ (cTiling D).col q = (cTiling D).col r
  let P : CA D ⊕ CB D → Prop := fun v => match v with
    | .inl a' => Relation.ReflTransGen R a a'
    | .inr b => ∃ q : CSq D, cCol q = b ∧ Relation.ReflTransGen R a (cRow q)
  have step : ∀ u v, (cgraph D).Adj u v → P u → P v := by
    rintro (u | u) (v | v) h hu
    · exact h.elim
    · obtain ⟨q, h1, h2⟩ := (cross_iff u v).1 h
      exact ⟨q, h2, h1 ▸ hu⟩
    · obtain ⟨q, h1, h2⟩ := (cross_iff v u).1 h
      obtain ⟨r, h3, h4⟩ := hu
      exact h4.tail ⟨r, q, rfl, h1, h3.trans h2.symm⟩
    · exact h.elim
  obtain ⟨w⟩ := cgraph_connected D (.inl a) (.inl a')
  have : ∀ {u v} (_ : (cgraph D).Walk u v), P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (step _ _ h hu)
  exact this w Relation.ReflTransGen.refl

end Fried.Surface
