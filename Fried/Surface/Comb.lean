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

/-! Combinatorics of surfaces glued from squares by two permutations. -/

@[expose] public section


namespace Fried.Surface

open Equiv Function

/-! ### Cyclic successor inside the fibers of a labeling -/

section Succ
variable {Q A : Type} [Fintype Q] (lab : Q → A) (key : Q → ℕ)

/-- `s` follows `q` in its fiber, in increasing cyclic order of `key`. -/
def IsSucc (q s : Q) : Prop := lab s = lab q ∧
    ((key q < key s ∧ ∀ r, lab r = lab q → key q < key r → key s ≤ key r) ∨
     ((∀ r, lab r = lab q → key r ≤ key q) ∧ ∀ r, lab r = lab q → key s ≤ key r))

lemma exists_isSucc (q : Q) : ∃ s, IsSucc lab key q s := by
  classical
  by_cases h : ∃ r, lab r = lab q ∧ key q < key r
  · obtain ⟨s, hs, hm⟩ := Finset.exists_min_image
      (Finset.univ.filter fun r => lab r = lab q ∧ key q < key r) key
      (by obtain ⟨r, hr⟩ := h; exact ⟨r, by simpa using hr⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hm
    exact ⟨s, hs.1, Or.inl ⟨hs.2, fun r h1 h2 => hm r ⟨h1, h2⟩⟩⟩
  · obtain ⟨s, hs, hm⟩ := Finset.exists_min_image
      (Finset.univ.filter fun r => lab r = lab q) key ⟨q, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hm
    push Not at h
    exact ⟨s, hs, Or.inr ⟨h, hm⟩⟩

/-- The next element after `q` in its fiber, in increasing cyclic order of `key`. -/
noncomputable def succIn (q : Q) : Q := Classical.choose (exists_isSucc lab key q)

variable {lab key}

lemma succIn_spec (q : Q) : IsSucc lab key q (succIn lab key q) :=
  Classical.choose_spec (exists_isSucc lab key q)

lemma lab_succIn (q : Q) : lab (succIn lab key q) = lab q := (succIn_spec q).1

/-- Characterization of `succIn`. -/
lemma succIn_eq (hinj : ∀ q r, lab q = lab r → key q = key r → q = r) {q s : Q}
    (hs : lab s = lab q)
    (h : (key q < key s ∧ ∀ r, lab r = lab q → key q < key r → key s ≤ key r) ∨
     ((∀ r, lab r = lab q → key r ≤ key q) ∧ ∀ r, lab r = lab q → key s ≤ key r)) :
    succIn lab key q = s := by
  obtain ⟨h1, h2⟩ := succIn_spec (lab := lab) (key := key) q
  refine hinj _ _ (h1.trans hs.symm) ?_
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
  · exact le_antisymm (d _ hs a) (b _ h1 c)
  · exact absurd (c _ hs) (not_le.2 a)
  · exact absurd (a _ h1) (not_le.2 c)
  · exact le_antisymm (d _ hs) (b _ h1)

lemma succIn_injective (hinj : ∀ q r, lab q = lab r → key q = key r → q = r) :
    Injective (succIn lab key) := by
  intro q q' e
  obtain ⟨h1, h2⟩ := succIn_spec (lab := lab) (key := key) q
  obtain ⟨h1', h2'⟩ := succIn_spec (lab := lab) (key := key) q'
  rw [← e] at h1' h2'
  have hl : lab q = lab q' := h1.symm.trans h1'
  refine hinj _ _ hl ?_
  rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2' with ⟨c, d⟩ | ⟨c, d⟩
  · rcases lt_trichotomy (key q) (key q') with h | h | h
    · exact absurd (b _ hl.symm h) (not_le.2 c)
    · exact h
    · exact absurd (d _ hl h) (not_le.2 a)
  · exact absurd (d _ hl) (not_le.2 a)
  · exact absurd (b _ hl.symm) (not_le.2 c)
  · exact le_antisymm (c _ hl) (a _ hl.symm)

/-- The cyclic successor permutation inside fibers. -/
noncomputable def cycPerm (lab : Q → A) (key : Q → ℕ)
    (hinj : ∀ q r, lab q = lab r → key q = key r → q = r) : Perm Q :=
  Equiv.ofBijective (succIn lab key) (Finite.injective_iff_bijective.1 (succIn_injective hinj))

variable (hinj : ∀ q r, lab q = lab r → key q = key r → q = r)
include hinj

@[simp] lemma cycPerm_apply (q : Q) : cycPerm lab key hinj q = succIn lab key q := rfl

lemma cycPerm_lab (q : Q) : lab (cycPerm lab key hinj q) = lab q := lab_succIn q

lemma reach_up {q r : Q} (hl : lab r = lab q) (hk : key q ≤ key r) :
    ∃ n : ℕ, (succIn lab key)^[n] q = r := by
  induction hd : key r - key q using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    rcases hk.eq_or_lt with h | h
    · exact ⟨0, hinj _ _ hl.symm h⟩
    obtain ⟨h1, ⟨a, b⟩ | ⟨a, b⟩⟩ := succIn_spec (lab := lab) (key := key) q
    · have := b r hl h
      obtain ⟨n, hn⟩ := ih _ (by omega) (hl.trans h1.symm) this rfl
      exact ⟨n + 1, hn⟩
    · exact absurd (a r hl) (not_le.2 h)

lemma reach_top (q : Q) : ∃ n : ℕ, ∀ r, lab r = lab q → key r ≤ key ((succIn lab key)^[n] q) := by
  classical
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun r => lab r = lab q) key
    ⟨q, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hmax
  obtain ⟨n, hn⟩ := reach_up hinj ht (hmax q rfl)
  exact ⟨n, fun r hr => hn ▸ hmax r hr⟩

omit hinj in
lemma lab_iter (n : ℕ) (q : Q) : lab ((succIn lab key)^[n] q) = lab q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', lab_succIn (lab := lab), ih]

/-- The cycles of `cycPerm` are exactly the fibers. -/
theorem cycPerm_sameCycle (q r : Q) : (cycPerm lab key hinj).SameCycle q r ↔ lab q = lab r := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow]; exact (lab_iter n q).symm
  · intro hl
    obtain ⟨n, hn⟩ := reach_top hinj q
    set t := (succIn lab key)^[n] q with ht
    have hlt : lab t = lab q := lab_iter n q
    obtain ⟨h1, ⟨a, b⟩ | ⟨a, b⟩⟩ := succIn_spec (lab := lab) (key := key) t
    · exact absurd (hn _ (h1.trans hlt)) (not_le.2 a)
    obtain ⟨n', hn'⟩ := reach_up hinj (q := succIn lab key t) (r := r)
      (by rw [h1, hlt, hl]) (b r (by rw [hlt, hl]))
    refine ⟨(n' + (n + 1) : ℕ), ?_⟩
    rw [zpow_natCast, Perm.coe_pow, iterate_add_apply, iterate_succ_apply']
    exact hn'

/-- `cycPerm` commutes with any bijection preserving fibers and keys. -/
theorem cycPerm_comm (σ : Perm Q) (τ : A → A) (hτ : Injective τ) (hl : ∀ q, lab (σ q) = τ (lab q))
    (hk : ∀ q, key (σ q) = key q) (q : Q) :
    cycPerm lab key hinj (σ q) = σ (cycPerm lab key hinj q) := by
  obtain ⟨h1, h2⟩ := succIn_spec (lab := lab) (key := key) q
  have tr : ∀ r, lab r = lab (σ q) → lab (σ.symm r) = lab q ∧ key (σ.symm r) = key r := by
    intro r hr
    rw [← hk (σ.symm r), apply_symm_apply]
    exact ⟨hτ (by rw [← hl, apply_symm_apply, hr, hl]), rfl⟩
  refine succIn_eq hinj (by rw [cycPerm_apply, hl, hl, h1]) ?_
  simp only [cycPerm_apply, hk]
  rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, fun r hr hlt => by
      obtain ⟨u, v⟩ := tr r hr; rw [← v] at hlt ⊢; exact b _ u hlt⟩
  · exact Or.inr ⟨fun r hr => by obtain ⟨u, v⟩ := tr r hr; rw [← v]; exact a _ u,
      fun r hr => by obtain ⟨u, v⟩ := tr r hr; rw [← v]; exact b _ u⟩

end Succ

/-! ### Gluings -/

/-- A gluing of squares: the right side of `q` is glued to the left side of `right q`,
the top side of `q` to the bottom side of `up q`, by translations. -/
structure Gluing (Q : Type) where
  right : Perm Q
  up : Perm Q

namespace Gluing
variable {Q : Type} (G : Gluing Q)

/-- Rotation of lower-left corners around a common vertex. -/
def rot : Perm Q := ((G.up.symm.trans G.right.symm).trans G.up).trans G.right

@[simp] lemma rot_apply (q : Q) : G.rot q = G.right (G.up (G.right.symm (G.up.symm q))) := rfl
@[simp] lemma rot_symm_apply (q : Q) :
    G.rot.symm q = G.up (G.right (G.up.symm (G.right.symm q))) := rfl

/-- Vertices of the gluing, as orbits of lower-left corners. -/
def Vertex : Type := Quotient (Perm.SameCycle.setoid G.rot)

/-- The vertex at the lower-left corner of `q`. -/
def vert (q : Q) : G.Vertex := Quotient.mk _ q

lemma vert_eq {q r : Q} : G.vert q = G.vert r ↔ G.rot.SameCycle q r := Quotient.eq

@[simp] lemma vert_rot (q : Q) : G.vert (G.rot q) = G.vert q :=
  G.vert_eq.2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))

lemma vert_up_right (q : Q) : G.vert (G.up (G.right q)) = G.vert (G.right (G.up q)) := by
  rw [← G.vert_rot (G.up (G.right q))]; simp

/-- The vertex at corner `(i, j)` of `q`, with `true` meaning the far side. -/
def corner (q : Q) : Bool → Bool → G.Vertex
  | false, false => G.vert q
  | true, false => G.vert (G.right q)
  | false, true => G.vert (G.up q)
  | true, true => G.vert (G.right (G.up q))

@[simp] lemma corner_right (q : Q) (j : Bool) : G.corner (G.right q) false j = G.corner q true j := by
  cases j
  · rfl
  · exact G.vert_up_right q

@[simp] lemma corner_up (q : Q) (i : Bool) : G.corner (G.up q) i false = G.corner q i true := by
  cases i
  · rfl
  · rfl

/-- A canonical square having `v` as lower-left corner. -/
noncomputable def rep (v : G.Vertex) : Q := Quotient.out v

@[simp] lemma vert_rep (v : G.Vertex) : G.vert (G.rep v) = v := Quotient.out_eq v

/-- Connectedness of the gluing. -/
def Connected : Prop := Nonempty Q ∧ ∀ q r, Relation.EqvGen (fun a b => G.right a = b ∨ G.up a = b) q r

/-- An automorphism of a gluing. -/
structure Aut (σ : Perm Q) : Prop where
  right : ∀ q, G.right (σ q) = σ (G.right q)
  up : ∀ q, G.up (σ q) = σ (G.up q)

lemma Aut.left {σ : Perm Q} (h : G.Aut σ) (q : Q) : G.right.symm (σ q) = σ (G.right.symm q) := by
  rw [symm_apply_eq, h.right, apply_symm_apply]

lemma Aut.down {σ : Perm Q} (h : G.Aut σ) (q : Q) : G.up.symm (σ q) = σ (G.up.symm q) := by
  rw [symm_apply_eq, h.up, apply_symm_apply]

lemma Aut.rot {σ : Perm Q} (h : G.Aut σ) (q : Q) : G.rot (σ q) = σ (G.rot q) := by
  simp only [rot_apply, Aut.left G h, Aut.down G h, h.up, h.right]

lemma sameCycle_map {f : Perm Q} {σ : Q → Q} (h : ∀ q, f (σ q) = σ (f q)) [Finite Q] {q r : Q}
    (hs : f.SameCycle q r) : f.SameCycle (σ q) (σ r) := by
  obtain ⟨n, rfl⟩ := hs.exists_nat_pow_eq
  refine ⟨n, ?_⟩
  rw [zpow_natCast, Perm.coe_pow]
  exact (Function.Semiconj.iterate_right (f := σ) (fun q => (h q).symm) n q).symm

variable [Fintype Q]

noncomputable instance : Fintype G.Vertex := by
  classical unfold Vertex; infer_instance

/-- The number of full turns around the vertex at the lower-left corner of `q`. -/
noncomputable def turns (q : Q) : ℕ := minimalPeriod G.rot q

/-- The number of square corners meeting at the vertex. -/
noncomputable def corners (q : Q) : ℕ := 4 * G.turns q

/-- The cone angle at the vertex. -/
noncomputable def coneAngle (q : Q) : ℝ := 2 * Real.pi * G.turns q

lemma turns_pos (q : Q) : 0 < G.turns q :=
  minimalPeriod_pos_of_mem_periodicPts (G.rot.injective.mem_periodicPts q)

lemma four_le_corners (q : Q) : 4 ≤ G.corners q := by
  have := G.turns_pos q; unfold corners; omega

lemma turns_eq {q r : Q} (h : G.vert q = G.vert r) : G.turns q = G.turns r := by
  obtain ⟨n, rfl⟩ := (G.vert_eq.1 h).exists_nat_pow_eq
  rw [Perm.coe_pow]; exact (minimalPeriod_apply_iterate ⟨_, G.turns_pos q, isPeriodicPt_minimalPeriod _ _⟩ n).symm

/-- Euler characteristic `V - E + F = V - |Q|`. -/
noncomputable def euler : ℤ := (Fintype.card G.Vertex : ℤ) - Fintype.card Q

lemma sum_turns : ∑ v : G.Vertex, G.turns (G.rep v) = Fintype.card Q := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := G.vert) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun v _ => ?_
  set q := G.rep v
  rw [← Finset.card_range (G.turns q), ← Finset.card_image_of_injOn (f := fun n => (⇑G.rot)^[n] q)]
  · congr 1
    ext r
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨n, -, rfl⟩
      rw [← G.vert_rep v, G.vert_eq]
      exact (Perm.SameCycle.symm ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩)
    · intro h
      rw [← G.vert_rep v, G.vert_eq] at h
      obtain ⟨n, rfl⟩ := h.symm.exists_nat_pow_eq
      exact ⟨n % G.turns q, Nat.mod_lt _ (G.turns_pos q), by
        rw [Perm.coe_pow]; exact iterate_mod_minimalPeriod_eq⟩
  · intro a ha b hb e
    exact iterate_injOn_Iio_minimalPeriod (by simpa [turns] using ha) (by simpa [turns] using hb) e

lemma euler_nonpos : G.euler ≤ 0 := by
  unfold euler
  rw [← G.sum_turns, sub_nonpos]
  exact_mod_cast (Finset.card_eq_sum_ones _).trans_le (Finset.sum_le_sum fun v _ => G.turns_pos _)

/-- Gauss–Bonnet: total excess angle equals `-2π χ`. -/
lemma gauss_bonnet : ∑ v : G.Vertex, (G.coneAngle (G.rep v) - 2 * Real.pi) = -2 * Real.pi * G.euler := by
  simp only [coneAngle, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, euler]
  rw [← Nat.cast_sum, G.sum_turns]; push_cast; ring

end Gluing

/-! ### Gluings from a labeled set of crossings -/

/-- A gluing whose horizontal and vertical cycles are the fibers of `row` and `col`. -/
structure Tiling (Q A B : Type) extends Gluing Q where
  row : Q → A
  col : Q → B
  row_iff : ∀ q r, right.SameCycle q r ↔ row q = row r
  col_iff : ∀ q r, up.SameCycle q r ↔ col q = col r

namespace Tiling
variable {Q A B : Type}

/-- The tiling with cyclic orders given by `key`. -/
noncomputable def ofKey [Fintype Q] (row : Q → A) (col : Q → B) (key : Q → ℕ)
    (hr : ∀ q r, row q = row r → key q = key r → q = r)
    (hc : ∀ q r, col q = col r → key q = key r → q = r) : Tiling Q A B where
  right := cycPerm row key hr
  up := cycPerm col key hc
  row := row
  col := col
  row_iff := cycPerm_sameCycle hr
  col_iff := cycPerm_sameCycle hc

variable (T : Tiling Q A B)

@[simp] lemma row_right (q : Q) : T.row (T.right q) = T.row q :=
  ((T.row_iff _ _).1 ⟨1, by simp⟩).symm
@[simp] lemma col_up (q : Q) : T.col (T.up q) = T.col q :=
  ((T.col_iff _ _).1 ⟨1, by simp⟩).symm
@[simp] lemma row_left (q : Q) : T.row (T.right.symm q) = T.row q := by
  rw [← T.row_right, apply_symm_apply]
@[simp] lemma col_down (q : Q) : T.col (T.up.symm q) = T.col q := by
  rw [← T.col_up, apply_symm_apply]

lemma eqvGen_of_sameCycle [Finite Q] {f : Perm Q} {R : Q → Q → Prop} (hR : ∀ a, R a (f a))
    {q r : Q} (h : f.SameCycle q r) : Relation.EqvGen R q r := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow]
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [iterate_succ_apply']
    exact .trans _ _ _ (ih ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩) (.rel _ _ (hR _))

/-- Connectedness of a tiling from connectedness of the bipartite graph. -/
theorem connected [Finite Q] [Nonempty Q]
    (h : ∀ a a' : A, Relation.ReflTransGen (fun a a' => ∃ q r, T.row q = a ∧ T.row r = a' ∧ T.col q = T.col r) a a') :
    T.Connected := by
  refine ⟨inferInstance, fun q r => ?_⟩
  have hr : ∀ q r, T.row q = T.row r →
      Relation.EqvGen (fun a b => T.right a = b ∨ T.up a = b) q r :=
    fun q r e => eqvGen_of_sameCycle (R := fun a b => T.right a = b ∨ T.up a = b)
      (fun a => Or.inl rfl) ((T.row_iff q r).2 e)
  have hc : ∀ q r, T.col q = T.col r →
      Relation.EqvGen (fun a b => T.right a = b ∨ T.up a = b) q r :=
    fun q r e => eqvGen_of_sameCycle (R := fun a b => T.right a = b ∨ T.up a = b)
      (fun a => Or.inr rfl) ((T.col_iff q r).2 e)
  suffices ∀ a, Relation.ReflTransGen (fun a a' => ∃ q r, T.row q = a ∧ T.row r = a' ∧ T.col q = T.col r)
      (T.row q) a → ∀ r, T.row r = a → Relation.EqvGen (fun a b => T.right a = b ∨ T.up a = b) q r from
    this _ (h _ _) r rfl
  intro a ha
  induction ha with
  | refl => exact fun r e => hr _ _ e.symm
  | tail _ hstep ih =>
    obtain ⟨s, t, hs, ht, hst⟩ := hstep
    exact fun r e => .trans _ _ _ (ih s hs) (.trans _ _ _ (hc s t hst) (hr t r (ht.trans e.symm)))

end Tiling

end Fried.Surface
