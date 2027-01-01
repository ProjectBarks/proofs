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

public import TernaryKernel.Unitary.Rk

/-! # The matrix model of `SU₃` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Un Matrix

variable {L : Type} [Field L] [QF L]

/-- `3 × 3` matrices. -/
abbrev Mt (L : Type) := Matrix (Fin 3) (Fin 3) L

/-- The Gram matrix of the model. -/
def Jm : Mt L := !![0, 0, 1; 0, th, 0; -1, 0, 0]

/-- The form. -/
def hm (x y : Fin 3 → L) : L := x 0 * cj (y 2) + th * (x 1 * cj (y 1)) - x 2 * cj (y 0)

theorem gram_ent (g : Mt L) (i j : Fin 3) :
    (gᵀ * Jm * g.map cj : Mt L) i j = hm (fun k => g k i) (fun k => g k j) := by
  simp [hm, Jm, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- The model group. -/
abbrev Gm (L : Type) [Field L] [QF L] : Type := TernaryKernel.SU (cj : L →+* L) Jm

/-- The underlying matrix. -/
abbrev mv (g : Gm L) : Mt L := ((g : Matrix.SpecialLinearGroup (Fin 3) L) : Mt L)

theorem mv_mul (g h : Gm L) : mv (g * h) = mv g * mv h := rfl
theorem mv_one : mv (1 : Gm L) = 1 := rfl
theorem mv_inj {g h : Gm L} (e : mv g = mv h) : g = h := Subtype.ext (Subtype.ext e)
theorem mv_det (g : Gm L) : (mv g).det = 1 := (g : Matrix.SpecialLinearGroup (Fin 3) L).2

theorem ent (g : Gm L) (i j : Fin 3) : hm (fun k => mv g k i) (fun k => mv g k j) = Jm i j := by
  rw [← gram_ent]; exact congrFun (congrFun g.2 i) j

/-- Building an element. -/
def mkG (A : Mt L) (hd : A.det = 1)
    (hi : ∀ i j, hm (fun k => A k i) (fun k => A k j) = Jm i j) : Gm L :=
  ⟨⟨A, hd⟩, by
    change Aᵀ * Jm * A.map cj = Jm
    ext i j; rw [gram_ent, hi]⟩

@[simp] theorem mv_mkG (A : Mt L) (hd : A.det = 1) (hi) : mv (mkG A hd hi) = A := rfl

/-! ### The matrices -/

def uM (x : Un L) : Mt L := !![1, -(th * cj x.y), x.z; 0, 1, x.y; 0, 0, 1]

def tM (a : L) : Mt L := !![a, 0, 0; 0, cj a / a, 0; 0, 0, (cj a)⁻¹]

def wM : Mt L := !![0, 0, 1; 0, 1, 0; -1, 0, 0]

/-- `u l t a w u r`. -/
def bM (l : Un L) (a : L) (r : Un L) : Mt L :=
  !![-(l.z * (cj a)⁻¹), l.z * (cj a)⁻¹ * (th * cj r.y) - th * cj l.y * (cj a / a),
      a - th * cj l.y * (cj a / a) * r.y - l.z * (cj a)⁻¹ * r.z;
    -(l.y * (cj a)⁻¹), l.y * (cj a)⁻¹ * (th * cj r.y) + cj a / a,
      cj a / a * r.y - l.y * (cj a)⁻¹ * r.z;
    -(cj a)⁻¹, (cj a)⁻¹ * (th * cj r.y), -((cj a)⁻¹ * r.z)]

theorem bM_eq (l : Un L) (a : L) (r : Un L) : uM l * tM a * wM * uM r = bM l a r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [uM, tM, wM, bM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem uM_mul (x x' : Un L) : uM (x * x') = uM x * uM x' := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [uM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem uM_one : uM (1 : Un L) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [uM]

theorem tM_mul (a b : L) : tM (a * b) = tM a * tM b := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem tM_one : tM (1 : L) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tM]

def uG (x : Un L) : Gm L := mkG (uM x) (by simp [uM, det_fin_three]) fun i j => by
  have h := x.adm; unfold Adm at h
  fin_cases i <;> fin_cases j <;> simp [uM, hm, Jm] <;> first | ring1 | linear_combination h

def tG (a : Lˣ) : Gm L := mkG (tM (a : L)) (by
    have := a.ne_zero; have := cj_ne a.ne_zero
    simp [tM, det_fin_three]; field_simp) fun i j => by
  have := a.ne_zero; have := cj_ne a.ne_zero
  fin_cases i <;> fin_cases j <;> simp [tM, hm, Jm] <;> field_simp

def wG : Gm L := mkG wM (by simp [wM, det_fin_three]) fun i j => by
  fin_cases i <;> fin_cases j <;> simp [wM, hm, Jm]

@[simp] theorem mv_uG (x : Un L) : mv (uG x) = uM x := rfl
@[simp] theorem mv_tG (a : Lˣ) : mv (tG a) = tM (a : L) := rfl
@[simp] theorem mv_wG : mv (wG : Gm L) = wM := rfl

/-- The rank one data of the model. -/
def rk : Rk L (Gm L) where
  t := MonoidHom.mk' tG fun a b => mv_inj (tM_mul _ _)
  u := MonoidHom.mk' uG fun a b => mv_inj (uM_mul _ _)
  w := wG
  tu b x := mv_inj (by
    have := b.ne_zero; have := cj_ne b.ne_zero
    change tM _ * uM _ = uM _ * tM _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [uM, tM, nm, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp)
  wt b := mv_inj (by
    change wM * tM _ = tM _ * wM
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wM, tM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)
  ww := mv_inj (by
    change wM * wM = tM _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wM, tM, Matrix.mul_apply, Fin.sum_univ_three])

@[simp] theorem rk_t (a : Lˣ) : rk.t a = tG a := rfl
@[simp] theorem rk_u (x : Un L) : rk.u x = uG x := rfl
@[simp] theorem rk_w : (rk : Rk L (Gm L)).w = wG := rfl

theorem mv_big (l : Un L) (a : Lˣ) (r : Un L) : mv (rk.big l a r) = bM l a r := bM_eq _ _ _

theorem rel_rk {x : Un L} (h : x ≠ 1) : rk.Rel x := mv_inj (by
  rw [mv_big, val_al h]
  have h1 := x.adm; unfold Adm at h1
  have hz := z_ne h; have hz' := cj_ne hz
  change wM * uM x * wM = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [uM, wM, bM, y_lam h, z_lam h, y_rho h, z_rho h, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> first | ring1 | linear_combination h1 | linear_combination -h1)

end

end ShellLib.U3
