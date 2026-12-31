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

/-! Normalizing the columns of a cyclic datum: `(i, true, 0)` and `(i, false, 0)` describe the
same singleton, and merging them makes the neighbor sets of the `b`-curves distinct. -/

@[expose] public section

namespace Fried.Core

open Finset

/-- The canonical form of a column: singletons have second entry `false`. -/
def canonCol (c : Col) : Col := if c.2.2 = 0 then (c.1, false, 0) else c

theorem canonCol_delay (c : Col) : (canonCol c).2.2 = c.2.2 := by
  obtain ⟨i, j, l⟩ := c; unfold canonCol; split_ifs with h <;> simp_all

theorem canonCol_of_pos {c : Col} (h : 0 < c.2.2) : canonCol c = c := ite_eq_right h.ne'

theorem canonCol_idem (c : Col) : canonCol (canonCol c) = canonCol c := by
  obtain ⟨i, j, _ | l⟩ := c <;> rfl

theorem gen_canonCol (x : ℝ) (p : Bool → ℝ) (c : Col) (r : Bool) :
    gen x p (canonCol c) r = gen x p c r := by
  obtain ⟨i, j, _ | l⟩ := c <;> simp [canonCol, gen]

theorem crosses_canonCol {m : ℕ} (c : Col) (k : ZMod m) (a : Bool × ZMod m) :
    crosses (canonCol c) k a ↔ crosses c k a := by
  obtain ⟨i, j, _ | l⟩ := c <;> simp [canonCol, crosses]

/-- The same datum with duplicate singletons merged. -/
noncomputable def canonDatum {x : ℝ} (D : CyclicDatum x) : CyclicDatum x where
  m := D.m
  three_le := D.three_le
  cols := D.cols.image canonCol
  n c := ∑ d ∈ D.cols with canonCol d = c, D.n d
  p := D.p
  p_pos := D.p_pos
  n_pos c hc := by
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨d, mem_filter.2 ⟨hd, rfl⟩, D.n_pos d hd⟩
  delay_lt c hc := by
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    rw [canonCol_delay]; exact D.delay_lt d hd
  has_single := mem_image.2 ⟨_, D.has_single, rfl⟩
  has_next i := mem_image.2 ⟨_, D.has_next i, rfl⟩
  has_link := mem_image.2 ⟨_, D.has_link, rfl⟩
  solves r := by
    rw [← D.solves r, ← sum_fiberwise_of_maps_to (t := D.cols.image canonCol) (g := canonCol) (fun d hd => mem_image_of_mem _ hd)]
    refine sum_congr rfl fun c _ => ?_
    rw [Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [← (mem_filter.1 hd).2, gen_canonCol]

theorem canonDatum_canon {x : ℝ} (D : CyclicDatum x) :
    ∀ c ∈ (canonDatum D).cols, c.2.2 = 0 → c.2.1 = false := by
  intro c hc
  obtain ⟨⟨i, j, _ | l⟩, -, rfl⟩ := mem_image.1 hc <;> simp [canonCol]

theorem zmod_natCast_ne_zero {m l : ℕ} (hl : 0 < l) (hm : l < m) : (l : ZMod m) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hl h) (by omega)

/-- Distinct canonical `b`-curves with delays below `m/2` have distinct neighbor sets. -/
theorem crosses_inj {m : ℕ} {c c' : Col} {k k' : ZMod m}
    (hc : 2 * c.2.2 < m) (hc' : 2 * c'.2.2 < m)
    (h0 : c.2.2 = 0 → c.2.1 = false) (h0' : c'.2.2 = 0 → c'.2.1 = false)
    (h : ∀ a, crosses c k a ↔ crosses c' k' a) : c = c' ∧ k = k' := by
  obtain ⟨i, j, l⟩ := c
  obtain ⟨i', j', l'⟩ := c'
  simp only at hc hc' h0 h0'
  have e1 := (h (i, k)).1 (Or.inl rfl)
  have e2 := (h (i', k')).2 (Or.inl rfl)
  simp only [crosses, Prod.mk.injEq] at e1 e2
  rcases Nat.eq_zero_or_pos l with rfl | hl <;> rcases Nat.eq_zero_or_pos l' with rfl | hl'
  · obtain ⟨rfl, rfl⟩ := e1.resolve_right (by simp)
    rw [h0 rfl, h0' rfl]; exact ⟨rfl, rfl⟩
  · have e3 := (h (j', k' + l')).2 (Or.inr ⟨hl', rfl⟩)
    simp [crosses] at e3
    obtain ⟨-, rfl⟩ := e3
    obtain ⟨-, e⟩ := e2.resolve_right (by simp)
    exact absurd (by simpa using e.symm) (zmod_natCast_ne_zero hl' (by omega : l' < m))
  · have e3 := (h (j, k + l)).1 (Or.inr ⟨hl, rfl⟩)
    simp [crosses] at e3
    obtain ⟨-, rfl⟩ := e3
    obtain ⟨-, e⟩ := e1.resolve_right (by simp)
    exact absurd (by simpa using e.symm) (zmod_natCast_ne_zero hl (by omega : l < m))
  · have e3 := (h (j, k + l)).1 (Or.inr ⟨hl, rfl⟩)
    have e4 := (h (j', k' + l')).2 (Or.inr ⟨hl', rfl⟩)
    simp only [crosses, Prod.mk.injEq, hl, hl', true_and] at e3 e4
    have cast_inj : ∀ a b : ℕ, a < m → b < m → (a : ZMod m) = b → a = b := fun a b ha hb e =>
      by
        have : NeZero m := ⟨by omega⟩
        have := congrArg ZMod.val e
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
    rcases e1 with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · obtain ⟨rfl, e⟩ := e3.resolve_left fun e => zmod_natCast_ne_zero hl (by omega : l < m) (by simpa using e.2)
      rw [cast_inj l l' (by omega) (by omega) (add_left_cancel e)]; exact ⟨rfl, rfl⟩
    · exfalso
      obtain ⟨-, e⟩ := e3.resolve_right fun e => zmod_natCast_ne_zero hl (by omega : l < m) (by simpa using e.2)
      refine zmod_natCast_ne_zero (m := m) (l := l + l') (by omega) (by omega) ?_
      push_cast
      linear_combination e

/-- In a normalized datum, the `b`-curves are determined by their neighbor sets. -/
theorem canonDatum_crosses_inj {x : ℝ} (D : CyclicDatum x) {c c' : Col} {k k' : ZMod D.m}
    (hc : c ∈ (canonDatum D).cols) (hc' : c' ∈ (canonDatum D).cols)
    (h : ∀ a, crosses c k a ↔ crosses c' k' a) : c = c' ∧ k = k' :=
  crosses_inj ((canonDatum D).delay_lt c hc) ((canonDatum D).delay_lt c' hc')
    (canonDatum_canon D c hc) (canonDatum_canon D c' hc') h

end Fried.Core
