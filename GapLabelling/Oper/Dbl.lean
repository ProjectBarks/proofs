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

public import GapLabelling.Oper.Grid

@[expose] public section

section
/-!
# The doubly augmented `3 × 3` double complex on a grid
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace GapLabelling.Oper.Pert

/-- Data of a doubly augmented double complex. -/
structure Dbl (R : Type*) where
  k : Fin 3 → R
  dk : Fin 2 → R
  s : Fin 3 → Fin 3 → R
  d : Fin 3 → Fin 2 → R
  r : Fin 3 → R
  e : Fin 2 → Fin 3 → R
  hr : Fin 3 → R
  he : Fin 2 → Fin 3 → R
  c : Fin 3 → R
  b : Fin 2 → R
  inc : Fin 3 → R
  pr : Fin 3 → R
  h : Fin 3 → Fin 2 → R

namespace Dbl
variable {R : Type*} [Ring R] (Z : Dbl R)

structure Ok : Prop where
  k_idem : ∀ l, Z.k l * Z.k l = Z.k l
  s_idem : ∀ i l, Z.s i l * Z.s i l = Z.s i l
  c_idem : ∀ i, Z.c i * Z.c i = Z.c i
  dk_maps : ∀ l, Mp (Z.k l.castSucc) (Z.k l.succ) (Z.dk l)
  d_maps : ∀ i l, Mp (Z.s i l.castSucc) (Z.s i l.succ) (Z.d i l)
  r_maps : ∀ l, Mp (Z.k l) (Z.s 0 l) (Z.r l)
  e_maps : ∀ i l, Mp (Z.s i.castSucc l) (Z.s i.succ l) (Z.e i l)
  hr_maps : ∀ l, Mp (Z.s 0 l) (Z.k l) (Z.hr l)
  he_maps : ∀ i l, Mp (Z.s i.succ l) (Z.s i.castSucc l) (Z.he i l)
  b_maps : ∀ i, Mp (Z.c i.castSucc) (Z.c i.succ) (Z.b i)
  inc_maps : ∀ i, Mp (Z.c i) (Z.s i 0) (Z.inc i)
  pr_maps : ∀ i, Mp (Z.s i 0) (Z.c i) (Z.pr i)
  h_maps : ∀ i l, Mp (Z.s i l.succ) (Z.s i l.castSucc) (Z.h i l)
  dk_sq : Z.dk 1 * Z.dk 0 = 0
  d_sq : ∀ i, Z.d i 1 * Z.d i 0 = 0
  e_sq : ∀ l, Z.e 1 l * Z.e 0 l = 0
  e_r : ∀ l, Z.e 0 l * Z.r l = 0
  b_sq : Z.b 1 * Z.b 0 = 0
  r_comm : ∀ l, Z.d 0 l * Z.r l.castSucc = Z.r l.succ * Z.dk l
  e_comm : ∀ i l, Z.d i.succ l * Z.e i l.castSucc = Z.e i l.succ * Z.d i.castSucc l
  inc_comm : ∀ i, Z.e i 0 * Z.inc i.castSucc = Z.inc i.succ * Z.b i
  inc_d : ∀ i, Z.d i 0 * Z.inc i = 0
  row_k : ∀ l, Z.hr l * Z.r l = Z.k l
  row_0 : ∀ l, Z.r l * Z.hr l + Z.he 0 l * Z.e 0 l = Z.s 0 l
  row_1 : ∀ l, Z.e 0 l * Z.he 0 l + Z.he 1 l * Z.e 1 l = Z.s 1 l
  row_2 : ∀ l, Z.e 1 l * Z.he 1 l = Z.s 2 l
  col_c : ∀ i, Z.pr i * Z.inc i = Z.c i
  col_0 : ∀ i, Z.inc i * Z.pr i + Z.h i 0 * Z.d i 0 = Z.s i 0
  col_1 : ∀ i, Z.d i 0 * Z.h i 0 + Z.h i 1 * Z.d i 1 = Z.s i 1
  col_2 : ∀ i, Z.d i 1 * Z.h i 1 = Z.s i 2

end Dbl

/-- The grid. -/
abbrev Gd : Type := ZMod 4 × ZMod 4

/-- A table on the grid. -/
def tab {R : Type*} (t : Fin 4 → Fin 4 → R) (j : Gd) : R := t j.1 j.2

/-- Total degree. -/
def wt (j : Gd) : ℤ := (j.1.val + j.2.val : ℕ)

theorem gd16 {Q : Gd → Prop}
    (h00 : Q (0, 0)) (h01 : Q (0, 1)) (h02 : Q (0, 2)) (h03 : Q (0, 3))
    (h10 : Q (1, 0)) (h11 : Q (1, 1)) (h12 : Q (1, 2)) (h13 : Q (1, 3))
    (h20 : Q (2, 0)) (h21 : Q (2, 1)) (h22 : Q (2, 2)) (h23 : Q (2, 3))
    (h30 : Q (3, 0)) (h31 : Q (3, 1)) (h32 : Q (3, 2)) (h33 : Q (3, 3))
    : ∀ j, Q j
  | (⟨0, _⟩, ⟨0, _⟩) => h00
  | (⟨0, _⟩, ⟨1, _⟩) => h01
  | (⟨0, _⟩, ⟨2, _⟩) => h02
  | (⟨0, _⟩, ⟨3, _⟩) => h03
  | (⟨1, _⟩, ⟨0, _⟩) => h10
  | (⟨1, _⟩, ⟨1, _⟩) => h11
  | (⟨1, _⟩, ⟨2, _⟩) => h12
  | (⟨1, _⟩, ⟨3, _⟩) => h13
  | (⟨2, _⟩, ⟨0, _⟩) => h20
  | (⟨2, _⟩, ⟨1, _⟩) => h21
  | (⟨2, _⟩, ⟨2, _⟩) => h22
  | (⟨2, _⟩, ⟨3, _⟩) => h23
  | (⟨3, _⟩, ⟨0, _⟩) => h30
  | (⟨3, _⟩, ⟨1, _⟩) => h31
  | (⟨3, _⟩, ⟨2, _⟩) => h32
  | (⟨3, _⟩, ⟨3, _⟩) => h33

section
variable {R : Type*} [Ring R]

theorem zz : (0 : R) * 0 = 0 := mul_zero _
theorem zl (x : R) : (0 : R) * x = 0 := zero_mul _
theorem zr (x : R) : x * (0 : R) = 0 := mul_zero _
theorem sqnn {a b : R} (h : a * b = 0) : -a * -b = 0 := by rw [neg_mul_neg, h]
theorem anp {a b c d : R} (h : a * b = c * d) : -a * b + c * d = 0 := by
  rw [neg_mul, h, neg_add_cancel]
theorem apn {a b c d : R} (h : a * b = c * d) : a * b + -c * d = 0 := by
  rw [neg_mul, h, add_neg_cancel]
theorem apn' {a b c d : R} (h : a * b = c * d) : a * b + c * -d = 0 := by
  rw [mul_neg, h, add_neg_cancel]
theorem apn2 {a b c d : R} (h : a * b = c * d) : a * -b + c * d = 0 := by
  rw [mul_neg, h, neg_add_cancel]
theorem c0 {a b p : R} (h : a * b = p) : (0 : R) * 0 + a * b = p := by
  rw [mul_zero, zero_add, h]
theorem c2 {a b p : R} (h : a * b = p) : a * b + (0 : R) * 0 = p := by
  rw [mul_zero, add_zero, h]
theorem c0n {a b p : R} (h : a * b = p) : (0 : R) * 0 + -a * -b = p := by
  rw [neg_mul_neg, c0 h]
theorem c1n {a b c d p : R} (h : a * b + c * d = p) : -a * -b + -c * -d = p := by
  rw [neg_mul_neg, neg_mul_neg, h]
theorem c2n {a b p : R} (h : a * b = p) : -a * -b + (0 : R) * 0 = p := by
  rw [neg_mul_neg, c2 h]
theorem zzz : (0 : R) * 0 + 0 * 0 = 0 := by rw [mul_zero, add_zero]
theorem az {a b : R} (h : a = 0) (h' : b = 0) : a + b = 0 := by rw [h, h', add_zero]
end

namespace Dbl
variable {R : Type*} [Ring R] (Z : Dbl R)

def rp : Gd → R := tab
    ![![0, Z.k 0, Z.k 1, Z.k 2],
    ![0, Z.s 0 0, Z.s 0 1, Z.s 0 2],
    ![0, Z.s 1 0, Z.s 1 1, Z.s 1 2],
    ![0, Z.s 2 0, Z.s 2 1, Z.s 2 2]]

def rx : Gd → R := tab
    ![![0, -Z.r 0, Z.r 1, -Z.r 2],
    ![0, -Z.e 0 0, Z.e 0 1, -Z.e 0 2],
    ![0, -Z.e 1 0, Z.e 1 1, -Z.e 1 2],
    ![0, 0, 0, 0]]

def ry : Gd → R := tab
    ![![0, Z.dk 0, Z.dk 1, 0],
    ![0, Z.d 0 0, Z.d 0 1, 0],
    ![0, Z.d 1 0, Z.d 1 1, 0],
    ![0, Z.d 2 0, Z.d 2 1, 0]]

def rh : Gd → R := tab
    ![![0, 0, 0, 0],
    ![0, -Z.hr 0, Z.hr 1, -Z.hr 2],
    ![0, -Z.he 0 0, Z.he 0 1, -Z.he 0 2],
    ![0, -Z.he 1 0, Z.he 1 1, -Z.he 1 2]]

def cxr (j : Gd) : ℕ := j.1.val

def rD (hZ : Z.Ok) : Dir wt R where
  δ := (1, 0)
  ε := (0, 1)
  cx := cxr
  p := Z.rp
  x := Z.rx
  y := Z.ry
  h := Z.rh
  idem := gd16 (Q := fun j => Z.rp j * Z.rp j = Z.rp j)
      zz (hZ.k_idem 0) (hZ.k_idem 1) (hZ.k_idem 2)
      zz (hZ.s_idem 0 0) (hZ.s_idem 0 1) (hZ.s_idem 0 2)
      zz (hZ.s_idem 1 0) (hZ.s_idem 1 1) (hZ.s_idem 1 2)
      zz (hZ.s_idem 2 0) (hZ.s_idem 2 1) (hZ.s_idem 2 2)
  mx := gd16 (Q := fun j => Mp (Z.rp j) (Z.rp (j + (1, 0))) (Z.rx j))
      (Mp.zero' _ _) (Mp.neg (hZ.r_maps 0)) (hZ.r_maps 1) (Mp.neg (hZ.r_maps 2))
      (Mp.zero' _ _) (Mp.neg (hZ.e_maps 0 0)) (hZ.e_maps 0 1) (Mp.neg (hZ.e_maps 0 2))
      (Mp.zero' _ _) (Mp.neg (hZ.e_maps 1 0)) (hZ.e_maps 1 1) (Mp.neg (hZ.e_maps 1 2))
      (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _)
  my := gd16 (Q := fun j => Mp (Z.rp j) (Z.rp (j + (0, 1))) (Z.ry j))
      (Mp.zero' _ _) (hZ.dk_maps 0) (hZ.dk_maps 1) (Mp.zero' _ _)
      (Mp.zero' _ _) (hZ.d_maps 0 0) (hZ.d_maps 0 1) (Mp.zero' _ _)
      (Mp.zero' _ _) (hZ.d_maps 1 0) (hZ.d_maps 1 1) (Mp.zero' _ _)
      (Mp.zero' _ _) (hZ.d_maps 2 0) (hZ.d_maps 2 1) (Mp.zero' _ _)
  mh := gd16 (Q := fun j => Mp (Z.rp j) (Z.rp (j + -(1, 0))) (Z.rh j))
      (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _)
      (Mp.zero' _ _) (Mp.neg (hZ.hr_maps 0)) (hZ.hr_maps 1) (Mp.neg (hZ.hr_maps 2))
      (Mp.zero' _ _) (Mp.neg (hZ.he_maps 0 0)) (hZ.he_maps 0 1) (Mp.neg (hZ.he_maps 0 2))
      (Mp.zero' _ _) (Mp.neg (hZ.he_maps 1 0)) (hZ.he_maps 1 1) (Mp.neg (hZ.he_maps 1 2))
  xx := gd16 (Q := fun j => Z.rx (j + (1, 0)) * Z.rx j = 0)
      zz (sqnn (hZ.e_r 0)) (hZ.e_r 1) (sqnn (hZ.e_r 2))
      zz (sqnn (hZ.e_sq 0)) (hZ.e_sq 1) (sqnn (hZ.e_sq 2))
      zz (zl (-Z.e 1 0)) (zl (Z.e 1 1)) (zl (-Z.e 1 2))
      zz (zr (-Z.r 0)) (zr (Z.r 1)) (zr (-Z.r 2))
  yy := gd16 (Q := fun j => Z.ry (j + (0, 1)) * Z.ry j = 0)
      (zr (Z.dk 0)) (hZ.dk_sq) (zl (Z.dk 1)) zz
      (zr (Z.d 0 0)) (hZ.d_sq 0) (zl (Z.d 0 1)) zz
      (zr (Z.d 1 0)) (hZ.d_sq 1) (zl (Z.d 1 1)) zz
      (zr (Z.d 2 0)) (hZ.d_sq 2) (zl (Z.d 2 1)) zz
  xy := gd16 (Q := fun j => Z.rx (j + (0, 1)) * Z.ry j + Z.ry (j + (1, 0)) * Z.rx j = 0)
      (az (zr (-Z.r 0)) zz) (apn' (hZ.r_comm 0).symm) (anp (hZ.r_comm 1).symm) (az zz (zl (-Z.r 2)))
      (az (zr (-Z.e 0 0)) zz) (apn' (hZ.e_comm 0 0).symm) (anp (hZ.e_comm 0 1).symm) (az zz (zl (-Z.e 0 2)))
      (az (zr (-Z.e 1 0)) zz) (apn' (hZ.e_comm 1 0).symm) (anp (hZ.e_comm 1 1).symm) (az zz (zl (-Z.e 1 2)))
      (az zz zz) (az (zl (Z.d 2 0)) (zr (Z.dk 0))) (az (zl (Z.d 2 1)) (zr (Z.dk 1))) (az zz zz)
  con := gd16 (Q := fun j => Z.rx (j - (1, 0)) * Z.rh j + Z.rh (j + (1, 0)) * Z.rx j = Z.rp j)
      zzz (c0n (hZ.row_k 0)) (c0 (hZ.row_k 1)) (c0n (hZ.row_k 2))
      zzz (c1n (hZ.row_0 0)) (hZ.row_0 1) (c1n (hZ.row_0 2))
      zzz (c1n (hZ.row_1 0)) (hZ.row_1 1) (c1n (hZ.row_1 2))
      zzz (c2n (hZ.row_2 0)) (c2 (hZ.row_2 1)) (c2n (hZ.row_2 2))
  gx := gd16 (Q := fun j => Z.rx j = 0 ∨ (cxr (j + (1, 0)) = cxr j + 1 ∧ wt (j + (1, 0)) = wt j + 1))
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  gy := gd16 (Q := fun j => Z.ry j = 0 ∨ (cxr (j + (0, 1)) = cxr j ∧ wt (j + (0, 1)) = wt j + 1))
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
  gh := gd16 (Q := fun j => Z.rh j = 0 ∨ (cxr j = cxr (j + -(1, 0)) + 1 ∧ wt j = wt (j + -(1, 0)) + 1))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)

def cp : Gd → R := tab
    ![![0, 0, 0, 0],
    ![Z.c 0, Z.s 0 0, Z.s 0 1, Z.s 0 2],
    ![Z.c 1, Z.s 1 0, Z.s 1 1, Z.s 1 2],
    ![Z.c 2, Z.s 2 0, Z.s 2 1, Z.s 2 2]]

def cx : Gd → R := tab
    ![![0, 0, 0, 0],
    ![Z.inc 0, Z.d 0 0, Z.d 0 1, 0],
    ![Z.inc 1, Z.d 1 0, Z.d 1 1, 0],
    ![Z.inc 2, Z.d 2 0, Z.d 2 1, 0]]

def cy : Gd → R := tab
    ![![0, 0, 0, 0],
    ![Z.b 0, -Z.e 0 0, Z.e 0 1, -Z.e 0 2],
    ![Z.b 1, -Z.e 1 0, Z.e 1 1, -Z.e 1 2],
    ![0, 0, 0, 0]]

def ch : Gd → R := tab
    ![![0, 0, 0, 0],
    ![0, Z.pr 0, Z.h 0 0, Z.h 0 1],
    ![0, Z.pr 1, Z.h 1 0, Z.h 1 1],
    ![0, Z.pr 2, Z.h 2 0, Z.h 2 1]]

def cxc (j : Gd) : ℕ := j.2.val

def cD (hZ : Z.Ok) : Dir wt R where
  δ := (0, 1)
  ε := (1, 0)
  cx := cxc
  p := Z.cp
  x := Z.cx
  y := Z.cy
  h := Z.ch
  idem := gd16 (Q := fun j => Z.cp j * Z.cp j = Z.cp j)
      zz zz zz zz
      (hZ.c_idem 0) (hZ.s_idem 0 0) (hZ.s_idem 0 1) (hZ.s_idem 0 2)
      (hZ.c_idem 1) (hZ.s_idem 1 0) (hZ.s_idem 1 1) (hZ.s_idem 1 2)
      (hZ.c_idem 2) (hZ.s_idem 2 0) (hZ.s_idem 2 1) (hZ.s_idem 2 2)
  mx := gd16 (Q := fun j => Mp (Z.cp j) (Z.cp (j + (0, 1))) (Z.cx j))
      (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _)
      (hZ.inc_maps 0) (hZ.d_maps 0 0) (hZ.d_maps 0 1) (Mp.zero' _ _)
      (hZ.inc_maps 1) (hZ.d_maps 1 0) (hZ.d_maps 1 1) (Mp.zero' _ _)
      (hZ.inc_maps 2) (hZ.d_maps 2 0) (hZ.d_maps 2 1) (Mp.zero' _ _)
  my := gd16 (Q := fun j => Mp (Z.cp j) (Z.cp (j + (1, 0))) (Z.cy j))
      (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _)
      (hZ.b_maps 0) (Mp.neg (hZ.e_maps 0 0)) (hZ.e_maps 0 1) (Mp.neg (hZ.e_maps 0 2))
      (hZ.b_maps 1) (Mp.neg (hZ.e_maps 1 0)) (hZ.e_maps 1 1) (Mp.neg (hZ.e_maps 1 2))
      (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _)
  mh := gd16 (Q := fun j => Mp (Z.cp j) (Z.cp (j + -(0, 1))) (Z.ch j))
      (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _) (Mp.zero' _ _)
      (Mp.zero' _ _) (hZ.pr_maps 0) (hZ.h_maps 0 0) (hZ.h_maps 0 1)
      (Mp.zero' _ _) (hZ.pr_maps 1) (hZ.h_maps 1 0) (hZ.h_maps 1 1)
      (Mp.zero' _ _) (hZ.pr_maps 2) (hZ.h_maps 2 0) (hZ.h_maps 2 1)
  xx := gd16 (Q := fun j => Z.cx (j + (0, 1)) * Z.cx j = 0)
      zz zz zz zz
      (hZ.inc_d 0) (hZ.d_sq 0) (zl (Z.d 0 1)) (zr (Z.inc 0))
      (hZ.inc_d 1) (hZ.d_sq 1) (zl (Z.d 1 1)) (zr (Z.inc 1))
      (hZ.inc_d 2) (hZ.d_sq 2) (zl (Z.d 2 1)) (zr (Z.inc 2))
  yy := gd16 (Q := fun j => Z.cy (j + (1, 0)) * Z.cy j = 0)
      (zr (Z.b 0)) (zr (-Z.e 0 0)) (zr (Z.e 0 1)) (zr (-Z.e 0 2))
      (hZ.b_sq) (sqnn (hZ.e_sq 0)) (hZ.e_sq 1) (sqnn (hZ.e_sq 2))
      (zl (Z.b 1)) (zl (-Z.e 1 0)) (zl (Z.e 1 1)) (zl (-Z.e 1 2))
      zz zz zz zz
  xy := gd16 (Q := fun j => Z.cx (j + (1, 0)) * Z.cy j + Z.cy (j + (0, 1)) * Z.cx j = 0)
      (az (zr (Z.inc 0)) zz) (az (zr (Z.d 0 0)) zz) (az (zr (Z.d 0 1)) zz) (az zz zz)
      (apn (hZ.inc_comm 0).symm) (apn2 (hZ.e_comm 0 0)) (apn (hZ.e_comm 0 1)) (az (zl (-Z.e 0 2)) (zr (Z.b 0)))
      (apn (hZ.inc_comm 1).symm) (apn2 (hZ.e_comm 1 0)) (apn (hZ.e_comm 1 1)) (az (zl (-Z.e 1 2)) (zr (Z.b 1)))
      (az zz (zl (Z.inc 2))) (az zz (zl (Z.d 2 0))) (az zz (zl (Z.d 2 1))) (az zz zz)
  con := gd16 (Q := fun j => Z.cx (j - (0, 1)) * Z.ch j + Z.ch (j + (0, 1)) * Z.cx j = Z.cp j)
      zzz zzz zzz zzz
      (c0 (hZ.col_c 0)) (hZ.col_0 0) (hZ.col_1 0) (c2 (hZ.col_2 0))
      (c0 (hZ.col_c 1)) (hZ.col_0 1) (hZ.col_1 1) (c2 (hZ.col_2 1))
      (c0 (hZ.col_c 2)) (hZ.col_0 2) (hZ.col_1 2) (c2 (hZ.col_2 2))
  gx := gd16 (Q := fun j => Z.cx j = 0 ∨ (cxc (j + (0, 1)) = cxc j + 1 ∧ wt (j + (0, 1)) = wt j + 1))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
  gy := gd16 (Q := fun j => Z.cy j = 0 ∨ (cxc (j + (1, 0)) = cxc j ∧ wt (j + (1, 0)) = wt j + 1))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  gh := gd16 (Q := fun j => Z.ch j = 0 ∨ (cxc j = cxc (j + -(0, 1)) + 1 ∧ wt j = wt (j + -(0, 1)) + 1))
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)

end Dbl
end GapLabelling.Oper.Pert
end
