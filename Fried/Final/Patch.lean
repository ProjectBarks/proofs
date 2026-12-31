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

public import Fried.Final.GridTree

/-! Transports of a combinatorial covering inside rectangular patches of a gluing. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Final

open Function Fried.Growth

noncomputable section

variable {A B Q U : Type} {G : HalfGluing A B Q}

/-- Exchange the two indices when `d`. -/
def sw2 {α : Type} (d : Bool) (p : α × α) : α × α := if d then p.swap else p
@[simp] lemma sw2_false {α : Type} (p : α × α) : sw2 false p = p := rfl
@[simp] lemma sw2_true {α : Type} (p : α × α) : sw2 true p = p.swap := rfl
@[simp] lemma sw2_sw2 {α : Type} (d : Bool) (p : α × α) : sw2 d (sw2 d p) = p := by
  cases d <;> rfl

/-- An `M × N` grid of cells of `G`; the first index runs along `right`, the second along `up`. -/
structure Patch (G : HalfGluing A B Q) where
  M : ℕ
  N : ℕ
  M_pos : 0 < M
  N_pos : 0 < N
  c : ℕ → ℕ → Fr Q
  right : ∀ a b, a + 1 < M → b < N → G.right (c a b) = c (a + 1) b
  up : ∀ a b, a < M → b + 1 < N → G.up (c a b) = c a (b + 1)

variable (C : Sys G U)

lemma mv_sq (d : Bool) (x : Fr Q) :
    C.mv (d, fwd G (!d) x) * C.mv (!d, x) = C.mv (!d, fwd G d x) * C.mv (d, x) := by
  ext u
  cases d
  · exact (C.sq x u).symm
  · exact C.sq x u

lemma mv_rev' (e : Ed Q) : C.mv (rev G e) = (C.mv e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (Equiv.ext fun u => C.mv_rev e u)

/-- Moving forward from a turned frame undoes a forward move. -/
lemma mv_turn (d : Bool) (z : Fr Q) :
    C.mv (d, halfTurn z) = (C.mv (d, fwd G (!d) z))⁻¹ := by
  rw [← mv_rev']; simp [rev]

lemma mv_turn' (d : Bool) (z : Fr Q) :
    C.mv (d, fwd G (!d) (halfTurn z)) = (C.mv (d, z))⁻¹ := by
  rw [← mv_rev']; simp [rev, fwd_turn]

namespace Patch
section
variable (P : Patch G)

/-- Size along axis `d`. -/
def sz (d : Bool) : ℕ := if d then P.N else P.M

lemma sz_pos (d : Bool) : 0 < P.sz d := by cases d; exacts [P.M_pos, P.N_pos]

/-- The cell at `a` along `d` and `b` across. -/
def cd (d : Bool) (a b : ℕ) : Fr Q := if d then P.c b a else P.c a b

lemma cd_fwd (d : Bool) {a b : ℕ} (ha : a + 1 < P.sz d) (hb : b < P.sz (!d)) :
    fwd G d (P.cd d a b) = P.cd d (a + 1) b := by
  cases d; exacts [P.right a b ha hb, P.up b a hb ha]

lemma cd_side (d : Bool) {a b : ℕ} (ha : a < P.sz d) (hb : b + 1 < P.sz (!d)) :
    fwd G (!d) (P.cd d a b) = P.cd d a (b + 1) := by
  cases d; exacts [P.up a b ha hb, P.right b a hb ha]

/-- The frame whose edge along `d` runs from vertex `(a, b)` to `(a + 1, b)`. -/
def ed (d : Bool) (a b : ℕ) : Fr Q :=
  if b < P.sz (!d) then P.cd d a b else fwd G (!d) (P.cd d a (b - 1))

lemma ed_of_lt (d : Bool) (a : ℕ) {b : ℕ} (hb : b < P.sz (!d)) : P.ed d a b = P.cd d a b :=
  ite_eq_left hb

lemma ed_succ (d : Bool) {a b : ℕ} (ha : a < P.sz d) (hb : b < P.sz (!d)) :
    P.ed d a (b + 1) = fwd G (!d) (P.cd d a b) := by
  unfold ed
  split_ifs with h
  · exact (P.cd_side d ha h).symm
  · rfl

end

/-- Transport along the bottom row. -/
def row (P : Patch G) : ℕ → Equiv.Perm U
  | 0 => 1
  | a + 1 => C.mv (false, P.c a 0) * row P a

/-- Transport up column `a`. -/
def col (P : Patch G) (a : ℕ) : ℕ → Equiv.Perm U
  | 0 => row C P a
  | b + 1 => C.mv (true, P.c a b) * col P a b

lemma col_succ (P : Patch G) {a b : ℕ} (ha : a + 1 < P.M) (hb : b ≤ P.N) :
    col C P (a + 1) b = C.mv (false, P.ed false a b) * col C P a b := by
  induction b with
  | zero => rw [P.ed_of_lt false a P.N_pos]; rfl
  | succ b ih =>
    have h1 : a < P.sz false := by simp [sz]; omega
    have h2 : b < P.sz (!false) := by simp [sz]; omega
    rw [col, col, ih (by omega), P.ed_of_lt false a h2, P.ed_succ false h1 h2]
    simp only [cd, Bool.false_eq_true, ite_false, Bool.not_false, fwd]
    rw [← mul_assoc, ← mul_assoc, ← P.right a b ha (by omega)]
    congr 1
    exact (mv_sq C false _).symm

/-- The transport from vertex `(0, 0)` to vertex `(a, b)`. -/
def T (P : Patch G) (a b : ℕ) : Equiv.Perm U :=
  if a < P.M then col C P a b
  else C.mv (false, P.ed false (P.M - 1) b) * col C P (P.M - 1) b

lemma T_zero (P : Patch G) : T C P 0 0 = 1 := by rw [T, ite_eq_left P.M_pos]; rfl

lemma T_right (P : Patch G) {a b : ℕ} (ha : a < P.M) (hb : b ≤ P.N) :
    T C P (a + 1) b = C.mv (false, P.ed false a b) * T C P a b := by
  rw [T, T, ite_eq_left ha]
  split_ifs with h
  · exact col_succ C P h hb
  · rw [show P.M - 1 = a by omega]

lemma T_up_aux (P : Patch G) {a b : ℕ} (h : a < P.M) :
    T C P a (b + 1) = C.mv (true, P.c a b) * T C P a b := by
  rw [T, T, ite_eq_left h, ite_eq_left h]; rfl

lemma T_up (P : Patch G) {a b : ℕ} (ha : a ≤ P.M) (hb : b < P.N) :
    T C P a (b + 1) = C.mv (true, P.ed true b a) * T C P a b := by
  by_cases h : a < P.M
  · rw [T, T, ite_eq_left h, ite_eq_left h, P.ed_of_lt true b h]; rfl
  · obtain rfl : a = P.M - 1 + 1 := by have := P.M_pos; omega
    have h1 : P.M - 1 < P.M := by have := P.M_pos; omega
    rw [T_right C P h1 (by omega), T_right C P h1 hb.le, T_up_aux C P h1,
      P.ed_of_lt false _ hb, P.ed_succ false h1 hb, P.ed_succ true hb h1]
    simp only [cd, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true, fwd]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    exact mv_sq C false _

/-- The transport to the vertex at `a` along `d` and `b` across. -/
def Td (P : Patch G) (d : Bool) (a b : ℕ) : Equiv.Perm U := if d then T C P b a else T C P a b

lemma Td_fwd (P : Patch G) (d : Bool) {a b : ℕ} (ha : a < P.sz d) (hb : b ≤ P.sz (!d)) :
    Td C P d (a + 1) b = C.mv (d, P.ed d a b) * Td C P d a b := by
  cases d; exacts [T_right C P ha hb, T_up C P hb ha]

lemma Td_swap (P : Patch G) (d : Bool) (a b : ℕ) : Td C P (!d) b a = Td C P d a b := by
  cases d <;> rfl

lemma cd_swap (P : Patch G) (d : Bool) (a b : ℕ) : P.cd (!d) b a = P.cd d a b := by
  cases d <;> rfl

/-- Two families of transports with the same steps differ by a constant. -/
lemma const_ratio {f g : ℕ → Equiv.Perm U} {n : ℕ}
    (h : ∀ k < n, ∃ σ, f (k + 1) = σ * f k ∧ g (k + 1) = σ * g k) :
    ∀ k ≤ n, (g k)⁻¹ * f k = (g 0)⁻¹ * f 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    obtain ⟨σ, h1, h2⟩ := h k hk
    rw [h1, h2, ← ih (by omega)]; group

/-! ### The turned patch -/

/-- The same patch after a half turn. -/
def turn (P : Patch G) : Patch G where
  M := P.M
  N := P.N
  M_pos := P.M_pos
  N_pos := P.N_pos
  c a b := halfTurn (P.c (P.M - 1 - a) (P.N - 1 - b))
  right a b ha hb := by
    rw [G.right_turn, (Equiv.symm_apply_eq _).2]
    rw [P.right _ _ (by omega) (by omega)]; congr 2; omega
  up a b ha hb := by
    rw [G.up_turn, (Equiv.symm_apply_eq _).2]
    rw [P.up _ _ (by omega) (by omega)]; congr 2; omega

lemma turn_sz (P : Patch G) (d : Bool) : P.turn.sz d = P.sz d := by cases d <;> rfl

lemma turn_cd (P : Patch G) (d : Bool) (a b : ℕ) :
    P.turn.cd d a b = halfTurn (P.cd d (P.sz d - 1 - a) (P.sz (!d) - 1 - b)) := by
  cases d <;> rfl

lemma turn_mv (P : Patch G) (d : Bool) {a b : ℕ} (ha : a < P.sz d) (hb : b ≤ P.sz (!d)) :
    C.mv (d, P.turn.ed d a b) = (C.mv (d, P.ed d (P.sz d - 1 - a) (P.sz (!d) - b)))⁻¹ := by
  have hN := P.sz_pos (!d)
  have ha' : P.sz d - 1 - a < P.sz d := by omega
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [P.turn.ed_of_lt d a (by rwa [turn_sz]), turn_cd, Nat.sub_zero, Nat.sub_zero,
      show P.sz (!d) = P.sz (!d) - 1 + 1 by omega, P.ed_succ d ha' (by omega), Nat.add_sub_cancel,
      mv_turn]
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [P.turn.ed_succ d (by rwa [turn_sz]) (by rw [turn_sz]; omega), turn_cd, mv_turn']
    rcases Nat.lt_or_ge (b + 1) (P.sz (!d)) with h | h
    · rw [show P.sz (!d) - (b + 1) = P.sz (!d) - 1 - (b + 1) + 1 by omega,
        P.ed_succ d ha' (by omega), P.cd_side d ha' (by omega)]
      congr 4; omega
    · rw [show P.sz (!d) - (b + 1) = 0 by omega, P.ed_of_lt d _ hN,
        show P.sz (!d) - 1 - b = 0 by omega]

lemma turn_ratio_aux (P : Patch G) (d : Bool) {b : ℕ} (hb : b ≤ P.sz (!d)) :
    ∀ a ≤ P.sz d, (Td C P d (P.sz d - a) (P.sz (!d) - b))⁻¹ * Td C P.turn d a b =
      (Td C P d (P.sz d - 0) (P.sz (!d) - b))⁻¹ * Td C P.turn d 0 b :=
  const_ratio (f := fun a => Td C P.turn d a b)
    (g := fun a => Td C P d (P.sz d - a) (P.sz (!d) - b)) fun a ha => by
      refine ⟨_, Td_fwd C P.turn d (by rwa [turn_sz]) (by rwa [turn_sz]), ?_⟩
      rw [turn_mv C P d ha hb, show P.sz d - a = P.sz d - 1 - a + 1 by omega,
        Td_fwd C P d (by omega) (by omega), inv_mul_cancel_left,
        show P.sz d - (a + 1) = P.sz d - 1 - a by omega]

/-- Transports in the turned patch. -/
lemma T_turn (P : Patch G) {a b : ℕ} (ha : a ≤ P.M) (hb : b ≤ P.N) :
    T C P.turn a b = T C P (P.M - a) (P.N - b) * (T C P P.M P.N)⁻¹ := by
  have h1 := turn_ratio_aux C P false (b := b) hb a ha
  have h2 := turn_ratio_aux C P true (b := 0) (Nat.zero_le _) b hb
  simp only [Td, sz, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
    Nat.sub_zero, T_zero, mul_one] at h1 h2
  rw [← h2, ← h1, mul_inv_cancel_left]

end Patch

end
end Fried.Final
