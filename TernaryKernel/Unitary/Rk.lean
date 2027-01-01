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

public import TernaryKernel.Unitary.Fld

/-! # Rank one data for `SU₃` in an arbitrary group -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Un

variable (L : Type) [Field L] [QF L] (G : Type) [Group G]

/-- A torus, a Heisenberg group and a Weyl element inside `G`. -/
structure Rk where
  t : Lˣ →* G
  u : Un L →* G
  w : G
  tu : ∀ b x, t b * u x = u (act b x) * t b
  wt : ∀ b, w * t b = t (sg b) * w
  ww : w * w = t (-1)

variable {L G}

namespace Rk

variable (R : Rk L G)

/-- The element `u l t a w u r` of the big cell. -/
def big (l : Un L) (a : Lˣ) (r : Un L) : G := R.u l * R.t a * R.w * R.u r

/-- The Bruhat relation at `x`. -/
def Rel (x : Un L) : Prop := R.w * R.u x * R.w = R.big x.lam x.al x.rho

/-- `w u x w` lies in the big cell. -/
def InBig (x : Un L) : Prop := ∃ l a r, R.w * R.u x * R.w = R.big l a r

variable {R}

theorem ut (b : Lˣ) (x : Un L) : R.u x * R.t b = R.t b * R.u (act b⁻¹ x) := by
  rw [R.tu, ← act_act, mul_inv_cancel, act_one]

theorem tw (b : Lˣ) : R.t b * R.w = R.w * R.t (sg b) := by rw [R.wt, sg_sg]

theorem w_inv : R.w⁻¹ = R.t (-1) * R.w :=
  inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, R.wt, sg_neg_one, mul_assoc, R.ww, ← map_mul]; simp)

theorem w_inv_sq : R.w⁻¹ * R.w⁻¹ = R.t (-1) := by
  rw [← mul_inv_rev, R.ww, ← map_inv, inv_neg_one]

theorem t_big (b : Lˣ) (l : Un L) (a : Lˣ) (r : Un L) :
    R.t b * R.big l a r = R.big (act b l) (b * a) r := by
  simp only [big, map_mul, ← mul_assoc, R.tu]

theorem big_t (b : Lˣ) (l : Un L) (a : Lˣ) (r : Un L) :
    R.big l a r * R.t b = R.big l (a * sg b) (act b⁻¹ r) := by
  calc R.big l a r * R.t b = R.u l * R.t a * R.w * (R.u r * R.t b) := by rw [big, mul_assoc]
    _ = R.u l * R.t a * (R.w * R.t b) * R.u (act b⁻¹ r) := by rw [ut b r]; simp only [mul_assoc]
    _ = _ := by rw [R.wt, big, map_mul]; simp only [mul_assoc]

theorem u_big (x l : Un L) (a : Lˣ) (r : Un L) : R.u x * R.big l a r = R.big (x * l) a r := by
  simp only [big, map_mul, mul_assoc]

theorem big_u (x l : Un L) (a : Lˣ) (r : Un L) : R.big l a r * R.u x = R.big l a (r * x) := by
  simp only [big, map_mul, mul_assoc]

/-- Conjugating the Bruhat relation. -/
theorem conj_wuw (b : Lˣ) (x : Un L) :
    R.w * R.u (act (sg b) x) * R.w = R.t b * (R.w * R.u x * R.w) * R.t b⁻¹ := by
  have e1 : R.u (act (sg b) x) = R.t (sg b) * R.u x * R.t (sg b⁻¹) := by
    rw [R.tu, sg_inv, map_inv, mul_inv_cancel_right]
  have e2 : R.w * R.t (sg b) = R.t b * R.w := (tw b).symm
  have e3 : R.t (sg b⁻¹) * R.w = R.w * R.t b⁻¹ := (R.wt _).symm
  rw [e1]
  calc _ = R.w * R.t (sg b) * R.u x * (R.t (sg b⁻¹) * R.w) := by simp only [mul_assoc]
    _ = _ := by rw [e2, e3]; simp only [mul_assoc]

theorem InBig.conj {x : Un L} (h : R.InBig x) (b : Lˣ) : R.InBig (act (sg b) x) := by
  obtain ⟨l, a, r, h⟩ := h
  exact ⟨_, _, _, by rw [conj_wuw, h, t_big, big_t]⟩

/-- The product formula. -/
theorem prod_eq {x x' l l' r r' : Un L} {a a' c : Lˣ} {p : G}
    (h : R.w * R.u x * R.w = p * R.big x.lam x.al x.rho)
    (h' : R.w * R.u x' * R.w = R.big x'.lam x'.al x'.rho)
    (hm : R.w * R.u (mid x x') * R.w = R.big l' a' r') (hl : l = x.lam * act (-x.al) l')
    (hc : c = -x.al * a' * x'.al) (hr : r = act (sg x'.al)⁻¹ r' * x'.rho) :
    R.w * R.u (x * x') * R.w = p * R.big l c r := by
  subst hl hc hr
  have e : R.w * R.u (x * x') * R.w = R.w * R.u x * R.w * R.t (-1) * (R.w * R.u x' * R.w) := by
    rw [← w_inv_sq, map_mul]; group
  have e2 : R.big x.lam x.al x.rho * R.t (-1) * R.big x'.lam x'.al x'.rho =
      R.u x.lam * R.t (-x.al) * (R.w * R.u (mid x x') * R.w) * R.t (sg x'.al) * R.u x'.rho := by
    have e3 : R.u x.rho * R.t (-1) = R.t (-1) * R.u (act (-1) x.rho) := by rw [ut, inv_neg_one]
    have e4 : R.t (-x.al) * R.w = R.t x.al * R.w * R.t (-1) := by
      rw [mul_assoc, R.wt, sg_neg_one, ← mul_assoc, ← map_mul, mul_neg_one]
    calc _ = R.u x.lam * R.t x.al * R.w * (R.u x.rho * R.t (-1)) *
          (R.u x'.lam * (R.t x'.al * R.w) * R.u x'.rho) := by simp only [big, mul_assoc]
      _ = R.u x.lam * (R.t x.al * R.w * R.t (-1)) * R.u (act (-1) x.rho) *
          (R.u x'.lam * (R.w * R.t (sg x'.al)) * R.u x'.rho) := by
          rw [e3, tw x'.al]; simp only [mul_assoc]
      _ = _ := by rw [← e4]; simp only [mid, map_mul, mul_assoc]
  rw [e, h, h', mul_assoc p, mul_assoc p, e2, hm, mul_assoc (R.u _), t_big, u_big, big_t, big_u,
    sg_sg]

end Rk

end

end ShellLib.U3
