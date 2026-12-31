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

public import Fried.Algebra

/-! Combinatorics of the intersection graph of a `CyclicDatum` (Lemma 2.1). -/

@[expose] public section

namespace Fried.Surface

noncomputable section
variable {x : ℝ} (D : CyclicDatum x)

instance : NeZero D.m := ⟨by have := D.three_le; omega⟩

/-- Horizontal curves `a_{i,k}`. -/
abbrev CA := Bool × ZMod D.m
/-- Vertical curves `b_{c,k}`. -/
abbrev CB := D.cols × ZMod D.m

/-- The crossing relation of `D`. -/
def cross (a : CA D) (b : CB D) : Prop := crosses b.1.1 b.2 a

/-- Shift of a curve by `s` positions. -/
def shiftA (s : ZMod D.m) : Equiv.Perm (CA D) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight s)
def shiftB (s : ZMod D.m) : Equiv.Perm (CB D) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight s)

variable {D}

@[simp] lemma shiftA_apply (s : ZMod D.m) (a : CA D) : shiftA D s a = (a.1, a.2 + s) := rfl
@[simp] lemma shiftB_apply (s : ZMod D.m) (b : CB D) : shiftB D s b = (b.1, b.2 + s) := rfl

lemma cross_shift (s : ZMod D.m) (a : CA D) (b : CB D) :
    cross D (shiftA D s a) (shiftB D s b) ↔ cross D a b := by
  obtain ⟨i, k⟩ := a
  simp only [cross, crosses, shiftA_apply, shiftB_apply, Prod.mk.injEq, add_left_inj]
  rw [add_right_comm b.2 s, add_left_inj]

lemma delay_lt' (c : D.cols) : 2 * c.1.2.2 < D.m := D.delay_lt c c.2

lemma cast_ne_zero {l : ℕ} (h0 : 0 < l) (h1 : l < D.m) : (l : ZMod D.m) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (not_le.2 h1)

lemma cast_inj {l l' : ℕ} (h : l < D.m) (h' : l' < D.m) (e : (l : ZMod D.m) = l') : l = l' := by
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this

lemma cast_add_ne_zero {l l' : ℕ} (h0 : 0 < l) (h : 2 * l < D.m) (h' : 2 * l' < D.m) :
    (l : ZMod D.m) + l' ≠ 0 := by
  rw [← Nat.cast_add]; exact cast_ne_zero (by omega) (by omega)

lemma cross_base (b : CB D) : cross D (b.1.1.1, b.2) b := Or.inl rfl

lemma cross_next {c : Col} (hc : c ∈ D.cols) (hl : 0 < c.2.2) (k : ZMod D.m) :
    cross D (c.2.1, k + c.2.2) (⟨c, hc⟩, k) := Or.inr ⟨hl, rfl⟩

/-- The intersection graph of `D`. -/
def cgraph (D : CyclicDatum x) : SimpleGraph (CA D ⊕ CB D) where
  Adj u v := match u, v with
    | .inl a, .inr b => cross D a b
    | .inr b, .inl a => cross D a b
    | _, _ => False
  symm := ⟨by rintro (a|a) (b|b) h <;> exact h⟩
  loopless := ⟨by rintro (a|a) h <;> exact h⟩

lemma reach_step (i j : Bool) (h : (i, j, 1) ∈ D.cols) (k : ZMod D.m) :
    (cgraph D).Reachable (.inl (i, k)) (.inl (j, k + 1)) := by
  refine SimpleGraph.Reachable.trans (v := .inr (⟨_, h⟩, k)) (SimpleGraph.Adj.reachable ?_)
    (SimpleGraph.Adj.reachable ?_)
  · exact cross_base (⟨_, h⟩, k)
  · exact Or.inr ⟨one_pos, by simp⟩

lemma reach_all (i : Bool) (k : ZMod D.m) : (cgraph D).Reachable (.inl (i, 0)) (.inl (i, k)) := by
  rw [← ZMod.natCast_zmod_val k]
  induction k.val with
  | zero => simp
  | succ n ih => simpa using ih.trans (reach_step i i (D.has_next i) n)

variable (D) in
/-- The intersection graph is connected. -/
theorem cgraph_connected : (cgraph D).Connected := by
  have hA : ∀ a : CA D, (cgraph D).Reachable (.inl (false, 0)) (.inl a) := by
    rintro ⟨i, k⟩
    cases i
    · exact reach_all _ k
    · exact (reach_step _ _ D.has_link 0).trans ((reach_all _ _).symm.trans (reach_all _ k))
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨.inl (false, 0), ?_⟩
  rintro (a | b)
  · exact hA a
  · exact (hA _).trans (SimpleGraph.Adj.reachable (cross_base b))

lemma one_ne_zero' : (1 : ZMod D.m) ≠ 0 := by
  have := D.three_le
  simpa using cast_ne_zero (D := D) (l := 1) one_pos (by omega)

lemma cross_self_next {i : Bool} {k : ZMod D.m} {a : CA D}
    (h : cross D a (⟨(i, i, 1), D.has_next i⟩, k)) : a = (i, k) ∨ a = (i, k + 1) := by
  simpa [cross, crosses] using h

/-- Distinct horizontal curves have distinct neighbor sets, using only the pairs `(i,i,1)`. -/
theorem crossA_injective : Function.Injective fun a : CA D => {b | cross D a b} := by
  rintro ⟨i, k⟩ a e
  have h1 : cross D a (⟨(i, i, 1), D.has_next i⟩, k) := (Set.ext_iff.1 e _).1 (Or.inl rfl)
  have h2 : cross D a (⟨(i, i, 1), D.has_next i⟩, k - 1) :=
    (Set.ext_iff.1 e _).1 (Or.inr ⟨one_pos, by simp⟩)
  rcases cross_self_next h1 with rfl | rfl
  · rfl
  rcases cross_self_next h2 with h | h
  · have := cast_add_ne_zero (D := D) (l := 1) (l' := 1) one_pos (by have := D.three_le; omega)
      (by have := D.three_le; omega)
    simp only [Prod.mk.injEq, true_and] at h
    simp only [Nat.cast_one] at this
    exact absurd (by linear_combination h) this
  · simp at h; exact absurd h one_ne_zero'

/-- The canonical form of a column: singletons carry `false` in the unused slot. -/
def canon (c : Col) : Col := if c.2.2 = 0 then (c.1, false, 0) else c

lemma crosses_canon {m : ℕ} (c : Col) (k : ZMod m) (a : Bool × ZMod m) :
    crosses (canon c) k a ↔ crosses c k a := by
  unfold canon; split_ifs with h <;> simp [crosses, h]

lemma canon_eq {c : Col} (h : c.2.2 = 0 → c.2.1 = false) : canon c = c := by
  obtain ⟨i, j, l⟩ := c
  unfold canon; split_ifs with h0
  · simp_all
  · rfl

lemma canon_canon (c : Col) : canon (canon c) = canon c := by
  unfold canon; split_ifs with h <;> simp_all

/-- Vertical curves with the same neighbor set agree up to the unused slot of singletons. -/
theorem crossB_eq {b b' : CB D} (e : ∀ a, cross D a b ↔ cross D a b') :
    canon b.1 = canon b'.1 ∧ b.2 = b'.2 := by
  obtain ⟨⟨⟨i, j, l⟩, hc⟩, k⟩ := b
  obtain ⟨⟨⟨i', j', l'⟩, hc'⟩, k'⟩ := b'
  have hl : 2 * l < D.m := D.delay_lt _ hc
  have hl' : 2 * l' < D.m := D.delay_lt _ hc'
  have e : ∀ u v, ((u = i ∧ v = k) ∨ (0 < l ∧ u = j ∧ v = k + l)) ↔
      ((u = i' ∧ v = k') ∨ (0 < l' ∧ u = j' ∧ v = k' + l')) := fun u v => by
    simpa only [cross, crosses, Prod.mk.injEq] using e (u, v)
  have e1 := (e i k).1 (Or.inl ⟨rfl, rfl⟩)
  have e2 := (e i' k').2 (Or.inl ⟨rfl, rfl⟩)
  rcases Nat.eq_zero_or_pos l with rfl | p
  · rcases Nat.eq_zero_or_pos l' with rfl | p'
    · simp at e1; obtain ⟨rfl, rfl⟩ := e1; simp [canon]
    · have e3 := (e j' (k' + l')).2 (Or.inr ⟨p', rfl, rfl⟩)
      simp at e2 e3
      obtain ⟨-, rfl⟩ := e2
      exact absurd (by simpa using e3.2) (cast_ne_zero (D := D) p' (by omega))
  have e4 := (e j (k + l)).1 (Or.inr ⟨p, rfl, rfl⟩)
  rcases Nat.eq_zero_or_pos l' with rfl | p'
  · simp at e1 e4
    obtain ⟨-, rfl⟩ := e1
    exact absurd (by simpa using e4.2) (cast_ne_zero (D := D) p (by omega))
  simp only [p, p', true_and] at e1 e4
  rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, h0⟩
  · rcases e4 with ⟨-, h⟩ | ⟨rfl, h⟩
    · exact absurd (by simpa using h) (cast_ne_zero (D := D) p (by omega))
    · have := cast_inj (D := D) (by omega) (by omega) (add_left_cancel h)
      subst this; simp [canon, p.ne']
  · rcases e4 with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd (by linear_combination h - h0) (cast_add_ne_zero (D := D) p hl hl')
    · exact absurd (by linear_combination h - h0) (cast_ne_zero (D := D) p (by omega))

/-- With canonical columns, distinct vertical curves have distinct neighbor sets. -/
theorem crossB_injective (hcan : ∀ c ∈ D.cols, c.2.2 = 0 → c.2.1 = false) :
    Function.Injective fun b : CB D => {a | cross D a b} := by
  intro b b' e
  obtain ⟨h1, h2⟩ := crossB_eq (b := b) (b' := b') (Set.ext_iff.1 e)
  rw [canon_eq (hcan _ b.1.2), canon_eq (hcan _ b'.1.2)] at h1
  exact Prod.ext (Subtype.ext h1) h2

/-- A curve distinguishing any two distinct curves of `D` (up to `canon`). -/
theorem exists_sepA {a a' : CA D} (h : a ≠ a') : ∃ b, ¬ (cross D a b ↔ cross D a' b) := by
  by_contra hn
  push Not at hn
  exact h (crossA_injective (Set.ext hn))

variable (D) in
open Classical in
/-- The intersection matrix of `D`. -/
def cΩ : Matrix (CA D) (CB D) ℕ := Matrix.of fun a b => if cross D a b then 1 else 0

/-! ### Squares of a cyclic datum, indexed equivariantly -/

/-- A square of `D`: a vertical curve and one of its live slots. -/
abbrev CSq (D : CyclicDatum x) := {t : CB D × Bool // t.2 = false ∨ 0 < t.1.1.1.2.2}

/-- The horizontal curve through a square. -/
def cRow (q : CSq D) : CA D :=
  if q.1.2 then (q.1.1.1.1.2.1, q.1.1.2 + q.1.1.1.1.2.2) else (q.1.1.1.1.1, q.1.1.2)

/-- The vertical curve through a square. -/
def cCol (q : CSq D) : CB D := q.1.1

theorem cross_iff (a : CA D) (b : CB D) : cross D a b ↔ ∃ q : CSq D, cRow q = a ∧ cCol q = b := by
  constructor
  · rintro (rfl | ⟨hl, rfl⟩)
    · exact ⟨⟨(b, false), Or.inl rfl⟩, rfl, rfl⟩
    · exact ⟨⟨(b, true), Or.inr hl⟩, rfl, rfl⟩
  · rintro ⟨⟨⟨b, s⟩, hs⟩, rfl, rfl⟩
    cases s
    · exact Or.inl rfl
    · exact Or.inr ⟨hs.resolve_left (by simp), rfl⟩

theorem cSq_ext {q q' : CSq D} (h1 : cRow q = cRow q') (h2 : cCol q = cCol q') : q = q' := by
  obtain ⟨⟨b, s⟩, hs⟩ := q
  obtain ⟨⟨b', s'⟩, hs'⟩ := q'
  simp only [cCol] at h2; subst h2
  have key : ∀ l, 0 < l → 2 * l < D.m → (l : ZMod D.m) ≠ 0 := fun l h0 h =>
    cast_ne_zero (D := D) h0 (by omega)
  cases s <;> cases s'
  · rfl
  · simp only [cRow] at h1; simp at h1 hs'
    exact absurd h1.2 (key _ hs' (delay_lt' b.1))
  · simp only [cRow] at h1; simp at h1 hs
    exact absurd h1.2 (key _ hs (delay_lt' b.1))
  · rfl

/-- Shift of squares. -/
def shiftSq (s : ZMod D.m) : Equiv.Perm (CSq D) where
  toFun q := ⟨(shiftB D s q.1.1, q.1.2), q.2⟩
  invFun q := ⟨(shiftB D (-s) q.1.1, q.1.2), q.2⟩
  left_inv q := by simp
  right_inv q := by simp

@[simp] lemma cCol_shift (s : ZMod D.m) (q : CSq D) : cCol (shiftSq s q) = shiftB D s (cCol q) := rfl

@[simp] lemma cRow_shift (s : ZMod D.m) (q : CSq D) : cRow (shiftSq s q) = shiftA D s (cRow q) := by
  obtain ⟨⟨b, t⟩, ht⟩ := q
  cases t <;> simp [cRow, shiftSq, add_right_comm]

lemma shiftSq_add (s t : ZMod D.m) (q : CSq D) : shiftSq (s + t) q = shiftSq t (shiftSq s q) := by
  simp [shiftSq, add_assoc]

lemma shiftSq_zero (q : CSq D) : shiftSq 0 q = q := by simp [shiftSq]

lemma shiftSq_free {s : ZMod D.m} {q : CSq D} (h : shiftSq s q = q) : s = 0 := by
  simpa [shiftSq] using congrArg (fun q : CSq D => q.1.1.2) h

/-- An equivariant key ordering the squares along each curve. -/
noncomputable def cKey (q : CSq D) : ℕ :=
  2 * (Fintype.equivFin D.cols q.1.1.1 : ℕ) + q.1.2.toNat

@[simp] lemma cKey_shift (s : ZMod D.m) (q : CSq D) : cKey (shiftSq s q) = cKey q := rfl

lemma cKey_inj {q q' : CSq D} (h : cKey q = cKey q') : q.1.1.1 = q'.1.1.1 ∧ q.1.2 = q'.1.2 := by
  obtain ⟨⟨⟨c, k⟩, t⟩, _⟩ := q
  obtain ⟨⟨⟨c', k'⟩, t'⟩, _⟩ := q'
  simp only [cKey] at h
  have : (Fintype.equivFin D.cols c : ℕ) = Fintype.equivFin D.cols c' ∧ t = t' := by
    cases t <;> cases t' <;> simp at h ⊢ <;> omega
  exact ⟨(Fintype.equivFin D.cols).injective (Fin.ext this.1), this.2⟩

lemma cKey_inj_row {q q' : CSq D} (h : cRow q = cRow q') (hk : cKey q = cKey q') : q = q' := by
  obtain ⟨h1, h2⟩ := cKey_inj hk
  obtain ⟨⟨⟨c, k⟩, t⟩, _⟩ := q
  obtain ⟨⟨⟨c', k'⟩, t'⟩, _⟩ := q'
  simp only at h1 h2; subst h1 h2
  cases t <;> simp [cRow] at h <;> simp [h]

lemma cKey_inj_col {q q' : CSq D} (h : cCol q = cCol q') (hk : cKey q = cKey q') : q = q' :=
  Subtype.ext (Prod.ext h (cKey_inj hk).2)

end
end Fried.Surface
