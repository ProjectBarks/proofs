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

public import TernaryKernel.Unitary.Mat

/-! # Bruhat decomposition in the model -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Un Matrix

variable {L : Type} [Field L] [QF L]

theorem bM20 (l : Un L) (a : L) (r : Un L) : bM l a r 2 0 = -(cj a)⁻¹ := rfl
theorem bM10 (l : Un L) (a : L) (r : Un L) : bM l a r 1 0 = -(l.y * (cj a)⁻¹) := rfl
theorem bM00 (l : Un L) (a : L) (r : Un L) : bM l a r 0 0 = -(l.z * (cj a)⁻¹) := rfl
theorem bM22 (l : Un L) (a : L) (r : Un L) : bM l a r 2 2 = -((cj a)⁻¹ * r.z) := rfl
theorem bM21 (l : Un L) (a : L) (r : Un L) : bM l a r 2 1 = (cj a)⁻¹ * (th * cj r.y) := rfl

theorem big_inj {l l' r r' : Un L} {a a' : Lˣ} (h : rk.big l a r = rk.big l' a' r') :
    l = l' ∧ a = a' ∧ r = r' := by
  have H := congrArg mv h
  rw [mv_big, mv_big] at H
  have e := fun i j => congrFun (congrFun H i) j
  have ha := inv_ne_zero (cj_ne a.ne_zero)
  obtain rfl : a = a' := Units.ext (cj.injective (by
    have := e 2 0; rw [bM20, bM20] at this; simpa using this))
  have e1 := e 1 0; have e0 := e 0 0; have e2 := e 2 2; have e3 := e 2 1
  rw [bM10, bM10, neg_inj] at e1
  rw [bM00, bM00, neg_inj] at e0
  rw [bM22, bM22, neg_inj] at e2
  rw [bM21, bM21] at e3
  exact ⟨ext' (mul_right_cancel₀ ha e1) (mul_right_cancel₀ ha e0), rfl,
    ext' (cj.injective (mul_left_cancel₀ th_ne (mul_left_cancel₀ ha e3))) (mul_left_cancel₀ ha e2)⟩

theorem big_ne_one (l : Un L) (a : Lˣ) (r : Un L) : rk.big l a r ≠ 1 := fun h => by
  have H := congrFun (congrFun (congrArg mv h) 2) 0
  rw [mv_big, bM20, mv_one] at H
  simp at H

theorem tu_apply (a : Lˣ) (x : Un L) : mv (tG a * uG x) =
    !![(a : L), -(a * (th * cj x.y)), a * x.z; 0, cj (a : L) / a, cj (a : L) / a * x.y;
      0, 0, (cj (a : L))⁻¹] := by
  rw [mv_mul, mv_tG, mv_uG]
  ext i j; fin_cases i <;> fin_cases j <;> simp [uM, tM, Matrix.mul_apply, Fin.sum_univ_three]

theorem tu_eq_one {a : Lˣ} {x : Un L} (h : tG a * uG x = 1) : a = 1 ∧ x = 1 := by
  have H := congrArg mv h
  rw [tu_apply, mv_one] at H
  obtain rfl : a = 1 := Units.ext (by simpa using congrFun (congrFun H 0) 0)
  rw [show tG (1 : Lˣ) = 1 from map_one rk.t, one_mul] at h
  exact ⟨rfl, eq_one (congrFun (congrFun (congrArg mv h) 0) 2)⟩

theorem ent' (g : Gm L) (i j : Fin 3) : mv g 0 i * cj (mv g 2 j) + th * (mv g 1 i * cj (mv g 1 j)) -
    mv g 2 i * cj (mv g 0 j) = Jm i j := ent g i j

theorem adm_col (g : Gm L) (j : Fin 3) (hj : (Jm : Mt L) j j = 0) : Adm (mv g 1 j) (mv g 0 j * cj (mv g 2 j)) := by
  have := ent' g j j
  rw [hj] at this
  unfold Adm; rw [map_mul, cj_cj]; linear_combination this

theorem mv_mul_inv (g : Gm L) : mv g * mv g⁻¹ = 1 := by rw [← mv_mul, mul_inv_cancel]; rfl
theorem mv_inv_mul (g : Gm L) : mv g⁻¹ * mv g = 1 := by rw [← mv_mul, inv_mul_cancel]; rfl

theorem tM_mul_apply (a : L) (A : Mt L) (i j : Fin 3) : (tM a * A) i j = tM a i i * A i j := by
  fin_cases i <;> simp [tM, Matrix.mul_apply, Fin.sum_univ_three]

/-- An element with first column `e₀` is unipotent. -/
theorem exists_u (k : Gm L) (k00 : mv k 0 0 = 1) (k20 : mv k 2 0 = 0) : ∃ x, k = uG x := by
  have k10 : mv k 1 0 = 0 := by simpa [k20, Jm] using ent' k 0 0
  have k21 : mv k 2 1 = 0 := by simpa [k00, k10, k20, Jm] using ent' k 0 1
  have k22 : mv k 2 2 = 1 := cj.injective (by simpa [k00, k10, k20, Jm] using ent' k 0 2)
  have k11 : (mv k).det = 1 := mv_det k
  rw [det_fin_three, k00, k10, k20, k21, k22] at k11
  simp at k11
  have k01 : mv k 0 1 = -(th * cj (mv k 1 2)) := by
    have := ent' k 1 2
    simp [k11, k21, k22, Jm] at this
    linear_combination this
  have hadm : Adm (mv k 1 2) (mv k 0 2) := by simpa [k22] using adm_col k 2 rfl
  refine ⟨⟨_, _, hadm⟩, mv_inj ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [uM, k00, k11, k22, k10, k20, k21, k01]

/-- The small cell. -/
theorem exists_small (g : Gm L) (h : mv g 2 0 = 0) : ∃ a x, g = tG a * uG x := by
  have h10 : mv g 1 0 = 0 := by simpa [h, Jm] using ent' g 0 0
  have hd := mv_det g
  rw [det_fin_three, h, h10] at hd
  have ha : mv g 0 0 ≠ 0 := fun e => by rw [e] at hd; simp at hd
  set a : Lˣ := Units.mk0 _ ha
  have H : ∀ i, mv g i 0 = tM (a : L) i i * mv ((tG a)⁻¹ * g) i 0 := fun i => by
    rw [← tM_mul_apply, ← mv_tG, ← mv_mul, mul_inv_cancel_left]
  have e0 := H 0
  have e2 := H 2
  have ha' : (a : L) = mv g 0 0 := rfl
  have k00 : mv ((tG a)⁻¹ * g) 0 0 = 1 := by
    have : (a : L) * 1 = a * mv ((tG a)⁻¹ * g) 0 0 := by rw [mul_one]; exact e0
    exact (mul_left_cancel₀ a.ne_zero this).symm
  have k20 : mv ((tG a)⁻¹ * g) 2 0 = 0 := by
    rw [h] at e2
    exact (mul_eq_zero.1 e2.symm).resolve_left (inv_ne_zero (cj_ne a.ne_zero))
  obtain ⟨x, hx⟩ := exists_u _ k00 k20
  exact ⟨a, x, by rw [← hx, mul_inv_cancel_left]⟩

/-- The big cell. -/
theorem exists_big (g : Gm L) (h : mv g 2 0 ≠ 0) : ∃ l a r, g = rk.big l a r := by
  have hc := cj_ne h
  have hadm : Adm (mv g 1 0 / mv g 2 0) (mv g 0 0 / mv g 2 0) := by
    have := adm_col g 0 rfl
    unfold Adm at *; rw [map_mul, cj_cj] at this
    rw [map_div₀, map_div₀]; field_simp; linear_combination this
  let l : Un L := ⟨_, _, hadm⟩
  let a : Lˣ := Units.mk0 (-(cj (mv g 2 0))⁻¹) (neg_ne_zero.2 (inv_ne_zero hc))
  have hca : (cj (a : L))⁻¹ = -mv g 2 0 := by simp [a]
  set B := rk.big l a 1 with hB
  have hb : mv B = bM l a 1 := mv_big _ _ _
  have H : ∀ i, mv g i 0 = bM l a 1 i 0 * mv (B⁻¹ * g) 0 0 +
      bM l a 1 i 1 * mv (B⁻¹ * g) 1 0 + bM l a 1 i 2 * mv (B⁻¹ * g) 2 0 := fun i => by
    rw [← hb, ← Fin.sum_univ_three (fun j => mv B i j * mv (B⁻¹ * g) j 0),
      ← Matrix.mul_apply, ← mv_mul, mul_inv_cancel_left]
  have e2 := H 2
  have e0 := H 0
  simp [bM, hca] at e2
  have k00 : mv (B⁻¹ * g) 0 0 = 1 :=
    mul_left_cancel₀ h (by rw [mul_one]; exact e2.symm)
  have hl : l.z = mv g 0 0 / mv g 2 0 := rfl
  have hl' : l.y = mv g 1 0 / mv g 2 0 := rfl
  have e1 := H 1
  have hm : cj (a : L) / a ≠ 0 := div_ne_zero (cj_ne a.ne_zero) a.ne_zero
  simp [bM, hca, hl', k00, div_mul_cancel₀ _ h] at e1
  have k10 : mv (B⁻¹ * g) 1 0 = 0 := by first | exact e1 | exact (mul_eq_zero.1 e1).resolve_left hm
  simp [bM, hca, hl, k00, k10, div_mul_cancel₀ _ h] at e0
  have k20 : mv (B⁻¹ * g) 2 0 = 0 := by first | exact e0 | exact (mul_eq_zero.1 e0).resolve_left a.ne_zero
  obtain ⟨x, hx⟩ := exists_u _ k00 k20
  refine ⟨l, a, x, ?_⟩
  rw [← mul_inv_cancel_left B g, hx, hB, ← rk_u, Rk.big_u, one_mul]

theorem exists_cell (g : Gm L) : (∃ a x, g = tG a * uG x) ∨ ∃ l a r, g = rk.big l a r := by
  by_cases h : mv g 2 0 = 0
  · exact Or.inl (exists_small g h)
  · exact Or.inr (exists_big g h)

/-! ### The lower unipotent elements -/

/-- The upper central unipotent. -/
def xG (f : L) : Gm L := uG (cen f)

/-- The lower central unipotent. -/
def yG (f : L) : Gm L := wG * uG (cen (-f)) * wG⁻¹

theorem mv_yG (f : L) : mv (yG f) = !![1, 0, 0; 0, 1, 0; re f, 0, 1] := by
  have : (wG : Gm L)⁻¹ = tG (-1) * wG := Rk.w_inv (R := rk)
  rw [yG, this, mv_mul, mv_mul, mv_mul, mv_wG, mv_uG, mv_tG]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [uM, tM, wM, re_neg, Matrix.mul_apply, Fin.sum_univ_three]

theorem mv_wd {f : L} (hf : cj f = f) (h0 : f ≠ 0) :
    mv (xG f * yG (-f⁻¹) * xG f) = !![0, 0, f; 0, 1, 0; -f⁻¹, 0, 0] := by
  have hf' : cj (-f⁻¹) = -f⁻¹ := by rw [map_neg, map_inv₀, hf]
  rw [mv_mul, mv_mul, mv_yG, xG, mv_uG]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [uM, re_of hf, re_of hf', Matrix.mul_apply, Fin.sum_univ_three, h0]

theorem w_eq : (wG : Gm L) = xG 1 * yG (-1) * xG 1 := mv_inj (by
  have := mv_wd (f := (1 : L)) (map_one _) one_ne_zero
  rw [inv_one] at this
  rw [this, mv_wG]; simp [wM])

theorem t_eq (e : Lˣ) (hf : cj (e : L) = e) :
    tG e = xG (e : L) * yG (-(e : L)⁻¹) * xG (e : L) * (xG 1 * yG (-1) * xG 1)⁻¹ := by
  rw [← w_eq, eq_mul_inv_iff_mul_eq]
  refine mv_inj ?_
  rw [mv_wd hf e.ne_zero, mv_mul, mv_tG, mv_wG]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tM, wM, hf, Matrix.mul_apply, Fin.sum_univ_three]

end

end ShellLib.U3
