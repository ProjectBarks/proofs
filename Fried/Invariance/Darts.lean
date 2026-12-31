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

public import Fried.NormalForm.Cross
public import Fried.NormalForm.Split
public import Fried.Surface.Fan

/-! Darts of a grid of squares glued by translations and half turns. A dart `(x, k)` is the
directed edge leaving the center of `x` forward along axis `k`, together with the quarter cell
on its left. The quarter cell is read in the corner coordinates of `Fried.Surface.loc`. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology Function Equiv
open Fried.Growth (Fr halfTurn_halfTurn halfTurn_fst zpow_succ_apply zpow_add_apply zpow_nat_apply)

noncomputable section

/-- A directed edge with the quarter cell on its left. -/
abbrev Dart (Q : Type) := Fr Q × Bool

/-- The next dart counterclockwise around the same center. -/
def ccw {Q : Type} : Dart Q → Dart Q
  | (x, false) => (x, true)
  | (x, true) => (halfTurn x, false)

/-- The next dart clockwise around the same center. -/
def cw {Q : Type} : Dart Q → Dart Q
  | (x, true) => (x, false)
  | (x, false) => (halfTurn x, true)

@[simp] lemma ccw_false {Q : Type} (x : Fr Q) : ccw (x, false) = (x, true) := rfl
@[simp] lemma ccw_true {Q : Type} (x : Fr Q) : ccw (x, true) = (halfTurn x, false) := rfl
@[simp] lemma cw_false {Q : Type} (x : Fr Q) : cw (x, false) = (halfTurn x, true) := rfl
@[simp] lemma cw_true {Q : Type} (x : Fr Q) : cw (x, true) = (x, false) := rfl
@[simp] lemma cw_ccw {Q : Type} (d : Dart Q) : cw (ccw d) = d := by
  obtain ⟨x, _ | _⟩ := d <;> simp
@[simp] lemma ccw_cw {Q : Type} (d : Dart Q) : ccw (cw d) = d := by
  obtain ⟨x, _ | _⟩ := d <;> simp
@[simp] lemma ccw_fst {Q : Type} (d : Dart Q) : (ccw d).1.1 = d.1.1 := by
  obtain ⟨x, _ | _⟩ := d <;> rfl
@[simp] lemma cw_fst {Q : Type} (d : Dart Q) : (cw d).1.1 = d.1.1 := by
  obtain ⟨x, _ | _⟩ := d <;> rfl

/-- The corner of the unturned cell occupied by the quarter cell of `d`. -/
def corner {Q : Type} : Dart Q → Fin 4
  | ((_, true), false) => 0
  | ((_, true), true) => 1
  | ((_, false), false) => 2
  | ((_, false), true) => 3

/-- The dart of cell `q` at corner `i`. -/
def dartAt {Q : Type} (q : Q) : Fin 4 → Dart Q
  | 0 => ((q, true), false)
  | 1 => ((q, true), true)
  | 2 => ((q, false), false)
  | 3 => ((q, false), true)

@[simp] lemma corner_dartAt {Q : Type} (q : Q) (i : Fin 4) : corner (dartAt q i) = i := by
  rcases Fried.Surface.fin4 i with rfl | rfl | rfl | rfl <;> rfl
@[simp] lemma dartAt_fst {Q : Type} (q : Q) (i : Fin 4) : (dartAt q i).1.1 = q := by
  rcases Fried.Surface.fin4 i with rfl | rfl | rfl | rfl <;> rfl
@[simp] lemma dartAt_corner {Q : Type} (d : Dart Q) : dartAt d.1.1 (corner d) = d := by
  obtain ⟨⟨q, _ | _⟩, _ | _⟩ := d <;> rfl

/-- Two permutations of oriented cells compatible with half turns. -/
structure Grid (Q : Type) where
  finite : Finite Q
  fwd : Bool → Perm (Fr Q)
  turn : ∀ k x, fwd k (halfTurn x) = halfTurn ((fwd k).symm x)

/-- The grid of a gluing. -/
def gridOf {A B Q : Type} (G : HalfGluing A B Q) : Grid Q := ⟨G.finite, Growth.fwd G, Growth.fwd_turn⟩

/-- The grid of signed crossings. -/
def gridP {S : Surface} {A B : Type} (P : FillingPair S A B) (sg : NormalForm.Cross P → Bool) :
    Grid (NormalForm.Cross P) where
  finite := inferInstance
  fwd k := if k then NormalForm.upP P sg else NormalForm.rightP P
  turn k x := by cases k <;> exact NormalForm.lift2_turn _ _ x

lemma gridOf_gluing {S : Surface} {A B : Type} {P : FillingPair S A B}
    {sg : NormalForm.Cross P → Bool} (h : NormalForm.Good P sg) :
    gridOf (NormalForm.gluing P h) = gridP P sg := by
  unfold gridOf gridP; congr 1; funext k; cases k <;> rfl

namespace Grid
variable {Q : Type} (Γ : Grid Q)

lemma turn' (k : Bool) (x : Fr Q) : (Γ.fwd k).symm (halfTurn x) = halfTurn (Γ.fwd k x) := by
  rw [Equiv.symm_apply_eq, Γ.turn, Equiv.symm_apply_apply]

/-- The dart leaving along the same edge from its other end. -/
def opp (d : Dart Q) : Dart Q := (halfTurn (Γ.fwd d.2 d.1), d.2)

@[simp] lemma opp_opp (d : Dart Q) : Γ.opp (Γ.opp d) = d := by simp [opp, Γ.turn]
@[simp] lemma opp_snd (d : Dart Q) : (Γ.opp d).2 = d.2 := rfl
@[simp] lemma opp_fst (d : Dart Q) : (Γ.opp d).1.1 = (Γ.fwd d.2 d.1).1 := rfl

/-- The next dart counterclockwise around the face on the left. -/
def step : Perm (Dart Q) where
  toFun d := ccw (Γ.fwd d.2 d.1, d.2)
  invFun d := ((Γ.fwd (cw d).2).symm (cw d).1, (cw d).2)
  left_inv d := by simp
  right_inv d := by simp

lemma step_apply (d : Dart Q) : Γ.step d = ccw (Γ.fwd d.2 d.1, d.2) := rfl
@[simp] lemma step_false (x : Fr Q) : Γ.step (x, false) = (Γ.fwd false x, true) := rfl
@[simp] lemma step_true (x : Fr Q) : Γ.step (x, true) = (halfTurn (Γ.fwd true x), false) := rfl
@[simp] lemma step_fst (d : Dart Q) : (Γ.step d).1.1 = (Γ.fwd d.2 d.1).1 := ccw_fst _
@[simp] lemma step_snd (d : Dart Q) : (Γ.step d).2 = !d.2 := by
  obtain ⟨x, _ | _⟩ := d <;> rfl

lemma ccw_step (d : Dart Q) : ccw (Γ.step d) = Γ.opp d := by
  obtain ⟨x, _ | _⟩ := d <;> simp [opp]

lemma step_opp (d : Dart Q) : Γ.step (Γ.opp d) = cw d := by
  obtain ⟨x, _ | _⟩ := d <;> simp [opp, Γ.turn]

lemma opp_ccw (d : Dart Q) : Γ.opp (ccw d) = Γ.step.symm d := by
  rw [Equiv.eq_symm_apply, step_opp, cw_ccw]

lemma step_step (x : Fr Q) :
    Γ.step (Γ.step (halfTurn x, false)) = ((Γ.fwd true).symm ((Γ.fwd false).symm x), false) := by
  simp [Γ.turn]

/-! ### Faces -/

/-- The number of darts around the face of `d`. -/
def nsec (d : Dart Q) : ℕ := minimalPeriod Γ.step d

lemma nsec_pos (d : Dart Q) : 0 < Γ.nsec d :=
  have := Γ.finite
  minimalPeriod_pos_of_mem_periodicPts (Γ.step.injective.mem_periodicPts d)

lemma zpow_nsec (d : Dart Q) (m : ℤ) : (Γ.step ^ (m * Γ.nsec d)) d = d := by
  have h : (Γ.step ^ (Γ.nsec d : ℤ)) d = d := by rw [zpow_nat_apply]; exact iterate_minimalPeriod
  rw [mul_comm, zpow_mul]
  exact Perm.zpow_apply_eq_self_of_apply_eq_self h m

lemma nsec_eq {d e : Dart Q} (h : Γ.step.SameCycle d e) : Γ.nsec d = Γ.nsec e := by
  have := Γ.finite
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [nsec, nsec, Perm.coe_pow, minimalPeriod_apply_iterate (Γ.step.injective.mem_periodicPts d)]

/-- A chosen dart of the face of `d`. -/
def rep (d : Dart Q) : Dart Q := (Quotient.mk (Perm.SameCycle.setoid Γ.step) d).out

lemma sameCycle_rep (d : Dart Q) : Γ.step.SameCycle (Γ.rep d) d :=
  Quotient.mk_out (s := Perm.SameCycle.setoid Γ.step) d

lemma rep_eq {d e : Dart Q} (h : Γ.step.SameCycle d e) : Γ.rep d = Γ.rep e :=
  congrArg Quotient.out (Quotient.sound (s := Perm.SameCycle.setoid Γ.step) h)

@[simp] lemma rep_rep (d : Dart Q) : Γ.rep (Γ.rep d) = Γ.rep d := Γ.rep_eq (Γ.sameCycle_rep d)
@[simp] lemma nsec_rep (d : Dart Q) : Γ.nsec (Γ.rep d) = Γ.nsec d := Γ.nsec_eq (Γ.sameCycle_rep d)
@[simp] lemma rep_zpow (d : Dart Q) (k : ℤ) : Γ.rep ((Γ.step ^ k) d) = Γ.rep d :=
  (Γ.rep_eq ⟨k, rfl⟩).symm
@[simp] lemma nsec_zpow (d : Dart Q) (k : ℤ) : Γ.nsec ((Γ.step ^ k) d) = Γ.nsec d :=
  (Γ.nsec_eq ⟨k, rfl⟩).symm
@[simp] lemma rep_step (d : Dart Q) : Γ.rep (Γ.step d) = Γ.rep d := by
  simpa using Γ.rep_zpow d 1
@[simp] lemma nsec_step (d : Dart Q) : Γ.nsec (Γ.step d) = Γ.nsec d := by
  simpa using Γ.nsec_zpow d 1

lemma exists_idx (d : Dart Q) : ∃ i < Γ.nsec d, Γ.step^[i] (Γ.rep d) = d := by
  have := Γ.finite
  obtain ⟨n, hn⟩ := (Γ.sameCycle_rep d).exists_nat_pow_eq
  refine ⟨n % Γ.nsec d, Nat.mod_lt _ (Γ.nsec_pos d), ?_⟩
  rw [← Γ.nsec_rep, nsec, iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hn]

/-- The position of `d` around its face. -/
def idx (d : Dart Q) : ℕ := (Γ.exists_idx d).choose

lemma idx_lt (d : Dart Q) : Γ.idx d < Γ.nsec d := (Γ.exists_idx d).choose_spec.1
@[simp] lemma iter_idx (d : Dart Q) : Γ.step^[Γ.idx d] (Γ.rep d) = d :=
  (Γ.exists_idx d).choose_spec.2

lemma idx_iter (d : Dart Q) {i : ℕ} (hi : i < Γ.nsec d) : Γ.idx (Γ.step^[i] (Γ.rep d)) = i := by
  have h := Γ.iter_idx (Γ.step^[i] (Γ.rep d))
  have hl := Γ.idx_lt (Γ.step^[i] (Γ.rep d))
  have e : Γ.step.SameCycle (Γ.rep d) (Γ.step^[i] (Γ.rep d)) := ⟨i, zpow_nat_apply _ _ _⟩
  rw [← Γ.rep_eq e, rep_rep] at h
  rw [← Γ.nsec_eq e, nsec_rep] at hl
  rw [← Γ.nsec_rep] at hi hl
  exact iterate_injOn_Iio_minimalPeriod (f := Γ.step) (x := Γ.rep d) hl hi h

lemma eq_of_idx {d e : Dart Q} (h : Γ.rep d = Γ.rep e) (h' : Γ.idx d = Γ.idx e) : d = e := by
  rw [← Γ.iter_idx d, h, h', iter_idx]

lemma idx_step (d : Dart Q) : ∃ m : ℤ, (Γ.idx (Γ.step d) : ℝ) = Γ.idx d + 1 + m * Γ.nsec d := by
  have h : Γ.step^[Γ.idx d + 1] (Γ.rep d) = Γ.step d := by rw [iterate_succ_apply', iter_idx]
  rcases (Nat.succ_le_of_lt (Γ.idx_lt d)).lt_or_eq with hl | he
  · exact ⟨0, by rw [← h, Γ.idx_iter d hl]; simp⟩
  · have : Γ.step d = Γ.step^[0] (Γ.rep d) := by
      rw [← h, show Γ.idx d + 1 = Γ.nsec (Γ.rep d) by rw [nsec_rep]; exact he, nsec,
        iterate_minimalPeriod]; rfl
    refine ⟨-1, ?_⟩
    rw [this, Γ.idx_iter d (Γ.nsec_pos d), ← he]; push_cast; ring

/-- A property passing along `step` holds around the whole face. -/
lemma face_ind {p : Dart Q → Prop} (h : ∀ d, p d → p (Γ.step d)) {d e : Dart Q}
    (hde : Γ.rep d = Γ.rep e) (hd : p d) : p e := by
  have := Γ.finite
  have hc : Γ.step.SameCycle d e := (Γ.sameCycle_rep d).symm.trans (hde ▸ Γ.sameCycle_rep e)
  obtain ⟨n, rfl⟩ := hc.exists_nat_pow_eq
  rw [Perm.coe_pow]
  clear hc hde
  induction n with
  | zero => exact hd
  | succ n ih => rw [iterate_succ_apply']; exact h _ ih

/-- A chosen direction of the edge of `d`. -/
def canon (d : Dart Q) : Dart Q := haveI : Nonempty (Dart Q) := ⟨d⟩; Classical.epsilon fun e => e = d ∨ e = Γ.opp d

lemma canon_cases (d : Dart Q) : Γ.canon d = d ∨ Γ.canon d = Γ.opp d :=
  haveI : Nonempty (Dart Q) := ⟨d⟩
  Classical.epsilon_spec (p := fun e => e = d ∨ e = Γ.opp d) ⟨d, .inl rfl⟩

@[simp] lemma canon_opp (d : Dart Q) : Γ.canon (Γ.opp d) = Γ.canon d := by
  unfold canon; congr 1; funext e; rw [opp_opp]; exact propext or_comm

end Grid

end
end Fried.Invariance
