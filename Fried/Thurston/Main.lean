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

public import Fried.Thurston.TwistAff
public import Fried.Surface.Realize

/-! Thurston's construction: every `ρ` with `ThurstonRealizes ρ` is the stretch factor of a
pseudo-Anosov homeomorphism. -/

@[expose] public section

namespace Fried.Thurston

open Relation Finset
open Fried.Surface (Tiling)

noncomputable section

/-- On a finite set, points of one cycle of a permutation are joined by forward steps. -/
theorem reach_of_sameCycle {Q : Type} [Finite Q] {f : Equiv.Perm Q} {r : Q → Q → Prop}
    (hr : ∀ a, r a (f a)) {a b : Q} (h : f.SameCycle a b) : ReflTransGen r a b := by
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
  clear h
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.tail (hr _)

namespace Datum
variable {ρ : ℝ} (D : Datum ρ)

def key (q : D.Cross) : ℕ := Fintype.equivFin D.Cross q

theorem key_inj (q p : D.Cross) (h : D.key q = D.key p) : q = p :=
  (Fintype.equivFin _).injective (Fin.ext h)

def tiling : Tiling D.Cross (Fin D.a) (Fin D.b) :=
  Tiling.ofKey (fun q => q.1.1) (fun q => q.1.2) D.key (fun q p _ => D.key_inj q p)
    (fun q p _ => D.key_inj q p)

instance : Nonempty D.Cross :=
  let ⟨j, hj⟩ := D.row_nonempty ⟨0, D.a_pos⟩
  ⟨⟨(_, j), hj⟩⟩

theorem one_of_pos {i : Fin D.a} {j : Fin D.b} (h : 0 < D.Ω i j) : D.Ω i j = 1 :=
  le_antisymm (D.simple i j) h

theorem reach (q p : D.Cross) :
    ReflTransGen (fun x y => D.tiling.right x = y ∨ D.tiling.up x = y) q p := by
  have hc := (D.tiling.connected_of_matrix D.Ω (fun a b h => ⟨⟨(a, b), D.one_of_pos h⟩, rfl, rfl⟩)
    D.conn).2 q p
  let r : D.Cross → D.Cross → Prop := fun x y => D.tiling.right x = y ∨ D.tiling.up x = y
  have hr : ∀ a b, D.tiling.right.SameCycle a b → ReflTransGen r a b := fun a b =>
    reach_of_sameCycle (r := r) fun _ => Or.inl rfl
  have hu : ∀ a b, D.tiling.up.SameCycle a b → ReflTransGen r a b := fun a b =>
    reach_of_sameCycle (r := r) fun _ => Or.inr rfl
  suffices h : ReflTransGen r q p ∧ ReflTransGen r p q from h.1
  induction hc with
  | rel a b h =>
    rcases h with rfl | rfl
    · have : D.tiling.right.SameCycle a (D.tiling.right a) := ⟨1, by simp⟩
      exact ⟨hr _ _ this, hr _ _ this.symm⟩
    · have : D.tiling.up.SameCycle a (D.tiling.up a) := ⟨1, by simp⟩
      exact ⟨hu _ _ this, hu _ _ this.symm⟩
  | refl => exact ⟨.refl, .refl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

/-- One cell per crossing. -/
def gluing : Gluing (Fin D.a) (Fin D.b) D.Cross where
  finite := inferInstance
  row := D.tiling.row
  col := D.tiling.col
  right := D.tiling.right
  up := D.tiling.up
  sameCycle_right := D.tiling.row_iff
  sameCycle_up := D.tiling.col_iff
  row_surj i := let ⟨j, hj⟩ := D.row_nonempty i; ⟨⟨(i, j), hj⟩, rfl⟩
  col_surj j := let ⟨i, hi⟩ := D.col_nonempty j; ⟨⟨(i, j), hi⟩, rfl⟩
  nonempty := inferInstance
  connected := D.reach

/-- The rectangles, with sides read off the Perron vector. -/
def rects : Rects D.gluing where
  w := D.l
  h := D.h
  r := D.r
  key := D.key
  injR q p _ := D.key_inj q p
  injC q p _ := D.key_inj q p
  right_eq _ := rfl
  up_eq _ := rfl
  w_pos := D.l_pos
  h_pos := D.h_pos
  row_circ q := by
    refine Eq.trans ?_ (D.row_circ q.1.1)
    refine sum_bij (fun p _ => p.1.2) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
      (fun j hj => ?_) fun _ _ => rfl
    · have : p.1.1 = q.1.1 := (mem_filter.1 hp).2
      exact mem_filter.2 ⟨mem_univ _, this ▸ p.2⟩
    · exact Subtype.ext (Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) e)
    · exact ⟨⟨(q.1.1, j), (mem_filter.1 hj).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
  col_circ q := by
    refine Eq.trans ?_ (D.col_circ q.1.2)
    refine sum_bij (fun p _ => p.1.1) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
      (fun i hi => ?_) fun _ _ => rfl
    · have : p.1.2 = q.1.2 := (mem_filter.1 hp).2
      exact mem_filter.2 ⟨mem_univ _, this ▸ p.2⟩
    · exact Subtype.ext (Prod.ext e ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm))
    · exact ⟨⟨(i, q.1.2), (mem_filter.1 hi).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩

end Datum

/-- Thurston's construction. -/
theorem thurstonGeometry : Contract.ThurstonGeometry := by
  intro ρ hρ
  obtain ⟨D⟩ := nonempty_datum hρ
  obtain ⟨S, ⟨R⟩⟩ := Fried.Surface.realize _ _ _ D.gluing
  obtain ⟨L, L', ε, hε, hdet, h1, h2, hc⟩ := D.conj
  have hL : 0 < L.det := by rw [hdet]; exact one_pos
  have H := (D.rects.word_aff R hL h1 h2 D.w).isAffine
  refine ⟨S, (D.rects.pres R).word D.w, D.one_lt, (Geom.of D.rects.shape D.rects.valid L hL).flat R, ?_⟩
  change FlatStructure.IsAffine _ _ (L * thurstonWord D.r D.w * L') at H
  rw [hc] at H
  rcases hε with rfl | rfl
  · rwa [one_smul] at H
  · rw [neg_one_smul] at H
    intro x hx hfx
    obtain ⟨c, c1, c', c2, c3, c4, c5⟩ := H x hx hfx
    exact ⟨c, c1, c', c2, c3, c4, AffPM.neg c5⟩

end
end Fried.Thurston
