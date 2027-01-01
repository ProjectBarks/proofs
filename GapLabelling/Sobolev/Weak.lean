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

public import GapLabelling.Sobolev.Volt

@[expose] public section

section
/-!
# Weak derivatives on the unit square
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Sobolev

open GapLabelling.Oper MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

theorem pr_congr_left {a a' : Bf} (b : Bf) (h : ∀ x ∈ Icc (0 : ℝ) 1, a x = a' x) (u : L2s) :
    pr a b u = pr a' b u := by
  rw [pr_def, pr_def, tp_congr (a' := a') (b' := b) fun x hx y _ => by rw [h x hx]]

theorem pr_congr_right (a : Bf) {b b' : Bf} (h : ∀ x ∈ Icc (0 : ℝ) 1, b x = b' x) (u : L2s) :
    pr a b u = pr a b' u := by
  rw [pr_def, pr_def, tp_congr (a' := a) (b' := b') fun x _ y hy => by rw [h y hy]]

theorem pr_zero_left (b : Bf) (u : L2s) : pr (Bf.const 0) b u = 0 := by
  rw [pr_const_left]; simp

theorem pr_zero_right (a : Bf) (u : L2s) : pr a (Bf.const 0) u = 0 := by
  rw [pr_const_right]; simp

theorem tp_congr_left {a a' : Bf} (b : Bf) (h : ∀ x ∈ Icc (0 : ℝ) 1, a x = a' x) :
    tp a b = tp a' b := tp_congr fun x hx y _ => by rw [h x hx]

/-! ### Profiles -/

namespace Prof

theorem anti_d (a : Bf) : (anti a).d = a - Bf.const a.I := rfl

theorem I_d (a : Prof) : a.d.I = a.v 1 - a.v 0 := by rw [a.v_one]; ring

@[simp] theorem lin_d (x : ℝ) : lin.d x = 1 := rfl
@[simp] theorem rlin_d (x : ℝ) : rlin.d x = -1 := rfl
@[simp] theorem sub_v (a b : Prof) (x : ℝ) : (a - b).v x = a.v x - b.v x := by
  change a.v x + -1 * b.v x = _; ring
@[simp] theorem sub_d (a b : Prof) (x : ℝ) : (a - b).d x = a.d x - b.d x := by
  change a.d x + -1 * b.d x = _; ring

/-- The part of a profile vanishing at both ends. -/
def mid (a : Prof) : Prof := a - rlin.smul (a.v 0) - lin.smul (a.v 1)

theorem mid_Z (a : Prof) : a.mid.Z := ⟨by simp [mid], by simp [mid]⟩

end Prof

open Prof

/-! ### Weak derivative in the first variable -/

/-- `p` is the weak derivative of `u` in the first variable. -/
def Dx (u p : L2s) : Prop := ∀ a : Prof, a.Z → ∀ b, pr a.d b u + pr a.v b p = 0

/-- `q` is the weak derivative of `u` in the second variable. -/
def Dy (u q : L2s) : Prop := ∀ b : Prof, b.Z → ∀ a, pr a b.d u + pr a b.v q = 0

theorem dy_iff (u q : L2s) : Dy u q ↔ Dx (swp u) (swp q) := by
  simp only [Dy, Dx, pr_swp]

/-- Trace at `x = 0`. -/
def t0 (u p : L2s) (b : Bf) : ℂ := pr o1 b u - pr rlin.v b p

/-- Trace at `x = 1`. -/
def t1 (u p : L2s) (b : Bf) : ℂ := pr o1 b u + pr lin.v b p

/-- Integration by parts in the first variable. -/
theorem Dx.parts {u p : L2s} (h : Dx u p) (a : Prof) (b : Bf) :
    pr a.d b u + pr a.v b p = a.v 1 * t1 u p b - a.v 0 * t0 u p b := by
  have := h a.mid a.mid_Z b
  rw [pr_congr_left (a' := a.d - Bf.const (a.v 1 - a.v 0)) b (fun x _ => by simp [mid]; ring),
    pr_congr_left (a := a.mid.v) (a' := a.v - rlin.v.smul (a.v 0) - lin.v.smul (a.v 1)) b
      (fun x _ => by simp [mid])] at this
  simp only [pr_sub_left, pr_smul_left, pr_const_left (a.v 1 - a.v 0)] at this
  push_cast at this
  rw [t1, t0]; linear_combination this

theorem Dy.parts {u q : L2s} (h : Dy u q) (b : Prof) (a : Bf) :
    pr a b.d u + pr a b.v q = b.v 1 * t1 (swp u) (swp q) a - b.v 0 * t0 (swp u) (swp q) a := by
  simpa only [pr_swp] using ((dy_iff u q).1 h).parts b a

theorem pr_anti_d (a b : Bf) (u : L2s) : pr (anti a).d b u = pr a b u - a.I * pr o1 b u := by
  rw [anti_d, pr_sub_left, pr_const_left]

theorem anti_d_v {a : Prof} (ha : a.Z) (x : ℝ) : (anti a.d).v x = a.v x := by
  rw [cum_anti, I_d, ha.1, ha.2, a.spec x, ha.1]; ring

theorem dx_Vx (p : L2s) : Dx (Vx p) p := fun a ha b => by
  rw [pr_Vx, pr_congr_left b fun x _ => anti_d_v ha x]; ring

theorem pr_one_Vx (b : Bf) (p : L2s) : pr o1 b (Vx p) = 0 := by
  rw [pr_Vx, pr_congr_left (a' := Bf.const 0) b fun x _ => by rw [cum_anti]; simp, pr_zero_left,
    neg_zero]

theorem dx_Ex (u : L2s) : Dx (Ex u) 0 := fun a ha b => by
  rw [pr_Ex, I_d, ha.1, ha.2]; simp

theorem Dx.add {u p u' p' : L2s} (h : Dx u p) (h' : Dx u' p') : Dx (u + u') (p + p') :=
  fun a ha b => by simp only [map_add]; linear_combination h a ha b + h' a ha b

theorem Dx.eq {u p : L2s} (h : Dx u p) : u = Ex u + Vx p := L2s_ext fun a b => by
  rw [map_add, pr_Ex, pr_Vx]
  have := h _ (anti_Z a) b
  rw [pr_anti_d] at this
  linear_combination this

/-! ### The second variable -/

/-- Conjugation of an operator by transposition. -/
def tr' (T : L2s →L[ℂ] L2s) : L2s →L[ℂ] L2s := swp ∘L T ∘L swp

theorem pr_tr' (T : L2s →L[ℂ] L2s) (a b : Bf) (u : L2s) : pr a b (tr' T u) = pr b a (T (swp u)) :=
  pr_swp a b _

/-- Averaging in the second variable. -/
def Ey : L2s →L[ℂ] L2s := tr' Ex
/-- The primitive of mean zero in the second variable. -/
def Vy : L2s →L[ℂ] L2s := tr' Vx

theorem pr_Ey (a b : Bf) (u : L2s) : pr a b (Ey u) = b.I * pr a o1 u := by
  rw [Ey, pr_tr', pr_Ex, pr_swp]

theorem pr_Vy (a b : Bf) (u : L2s) : pr a b (Vy u) = -pr a (anti b).v u := by
  rw [Vy, pr_tr', pr_Vx, pr_swp]

theorem norm_swp (u : L2s) : ‖swp u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ mp_swap).norm_map u

theorem norm_Vy_le (u : L2s) : ‖Vy u‖ ≤ ‖u‖ := by
  change ‖swp (Vx (swp u))‖ ≤ _
  rw [norm_swp, ← norm_swp u]; exact norm_Vx_le _

theorem Dy.eq {u q : L2s} (h : Dy u q) : u = Ey u + Vy q := by
  have := congrArg swp ((dy_iff u q).1 h).eq
  rwa [swp_swp, map_add] at this

theorem dx_Vy_Ex (q : L2s) : Dx (Vy (Ex q)) 0 := fun a ha b => by
  rw [pr_Vy, pr_Ex, I_d, ha.1, ha.2]; simp

/-- The mean. -/
def mean : L2s →L[ℂ] ℂ := pr o1 o1

theorem Ey_Ex (u : L2s) : Ey (Ex u) = mean u • tp o1 o1 := L2s_ext fun a b => by
  rw [pr_Ey, pr_Ex, map_smul, pr_tp]
  simp [Bf.mul_comm' a, Bf.mul_comm' b, show ∀ c : Bf, o1 * c = c from fun c => by ext; simp,
    mean]; ring

theorem norm_tp_one : ‖tp o1 o1‖ = 1 := by
  have := norm_tp_sq o1 o1
  rw [show o1 * o1 = o1 by ext; simp, Bf.I_const] at this
  nlinarith [norm_nonneg (tp o1 o1)]

/-- Poincaré–Wirtinger. -/
theorem wirtinger {u p q : L2s} (hp : Dx u p) (hq : Dy u q) :
    ‖u - mean u • tp o1 o1‖ ≤ ‖p‖ + ‖q‖ := by
  have e : u - mean u • tp o1 o1 = Vx p + Vy (Ex q) := by
    have h2 : Ex u = Ey (Ex u) + Vy (Ex q) := by
      have h3 : Ey (Ex u) = Ex (Ey u) := L2s_ext fun a b => by
        simp only [pr_Ey, pr_Ex]; ring
      have h4 : Vy (Ex q) = Ex (Vy q) := L2s_ext fun a b => by
        simp only [pr_Vy, pr_Ex]; ring
      rw [h3, h4, ← map_add, ← hq.eq]
    rw [← Ey_Ex, sub_eq_iff_eq_add']
    conv_lhs => rw [hp.eq, h2]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_Vx_le _)
    ((norm_Vy_le _).trans (norm_Ex_le _)))

/-- The Poincaré lemma on the square. -/
theorem poinc1 {p q : L2s}
    (h : ∀ a b : Prof, a.Z → b.Z → pr a.v b.d p = pr a.d b.v q) :
    ∃ u, Dx u p ∧ Dy u q := by
  refine ⟨Vx p + Vy (Ex q), by simpa using (dx_Vx p).add (dx_Vy_Ex q), fun b hb a => ?_⟩
  rw [map_add, pr_Vx, pr_Vy, pr_Ex, h _ _ (anti_Z a) hb, pr_anti_d,
    pr_congr_right o1 fun x _ => anti_d_v hb x]
  ring

end
end GapLabelling.Sobolev
end
