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

public import TernaryKernel.Core.Pre
public import Mathlib

/-! # The Heisenberg group of `SU₃` over a field with involution -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

/-- A field with an involution and a purely imaginary element `th`. -/
class QF (L : Type) [Field L] where
  cj : L →+* L
  cj_cj : ∀ x, cj (cj x) = x
  th : L
  cj_th : cj th = -th
  th_ne : th ≠ 0
  hv : L
  two_hv : 2 * hv = 1

export QF (cj cj_cj th cj_th th_ne hv two_hv)

variable {L : Type} [Field L] [QF L]

attribute [simp] cj_cj cj_th th_ne

theorem cj_ne {x : L} (h : x ≠ 0) : cj x ≠ 0 := (map_ne_zero cj).2 h

@[simp] theorem cj_eq_zero {x : L} : cj x = 0 ↔ x = 0 := map_eq_zero cj

@[simp] theorem cj_hv : cj (hv : L) = hv := by
  have h := congrArg cj (two_hv (L := L))
  rw [map_mul, map_ofNat, map_one] at h
  linear_combination hv * h - cj (hv : L) * two_hv (L := L)

/-- The norm. -/
def nm (x : L) : L := x * cj x

@[simp] theorem cj_nm (x : L) : cj (nm x) = nm x := by rw [nm, map_mul, cj_cj, mul_comm]
theorem nm_mul (x y : L) : nm (x * y) = nm x * nm y := by simp only [nm, map_mul]; ring
@[simp] theorem nm_zero : nm (0 : L) = 0 := by simp [nm]
@[simp] theorem nm_neg (x : L) : nm (-x) = nm x := by simp [nm]
@[simp] theorem nm_cj (x : L) : nm (cj x) = nm x := by rw [nm, nm, cj_cj, mul_comm]
theorem nm_ne {x : L} (h : x ≠ 0) : nm x ≠ 0 := mul_ne_zero h (cj_ne h)
theorem nm_inv (x : L) : nm x⁻¹ = (nm x)⁻¹ := by simp only [nm, map_inv₀, mul_inv]

/-- The real part. -/
def re (x : L) : L := hv * (x + cj x)

@[simp] theorem cj_re (x : L) : cj (re x) = re x := by
  rw [re, map_mul, map_add, cj_hv, cj_cj, add_comm]
theorem re_of {x : L} (h : cj x = x) : re x = x := by
  rw [re, h]; linear_combination x * two_hv (L := L)
theorem re_add (x y : L) : re (x + y) = re x + re y := by simp only [re, map_add]; ring
theorem re_neg (x : L) : re (-x) = -re x := by simp only [re, map_neg]; ring
@[simp] theorem re_zero : re (0 : L) = 0 := by simp [re]
theorem re_mul {c : L} (h : cj c = c) (x : L) : re (c * x) = c * re x := by
  simp only [re, map_mul, h]; ring
@[simp] theorem cj_nat (n : ℕ) : cj (n : L) = n := map_natCast cj n

/-- The admissibility condition for `(y, z)`. -/
def Adm (y z : L) : Prop := z - cj z + th * (y * cj y) = 0

variable (L) in
/-- The Heisenberg group, in coordinates `(y, z)`. -/
@[ext] structure Un where
  y : L
  z : L
  adm : Adm y z

namespace Un

theorem ext' {a b : Un L} (h1 : a.y = b.y) (h2 : a.z = b.z) : a = b := Un.ext h1 h2

instance : One (Un L) := ⟨⟨0, 0, by simp [Adm]⟩⟩
instance : Mul (Un L) := ⟨fun a b => ⟨a.y + b.y, a.z + b.z - th * cj a.y * b.y, by
  have h1 := a.adm; have h2 := b.adm; unfold Adm at *
  simp only [map_add, map_sub, map_mul, cj_cj, cj_th]
  linear_combination h1 + h2⟩⟩
instance : Inv (Un L) := ⟨fun a => ⟨-a.y, -cj a.z, by
  have h1 := a.adm; unfold Adm at *
  simp only [map_neg, cj_cj]
  linear_combination h1⟩⟩

@[simp] theorem y_one : (1 : Un L).y = 0 := rfl
@[simp] theorem z_one : (1 : Un L).z = 0 := rfl
@[simp] theorem y_mul (a b : Un L) : (a * b).y = a.y + b.y := rfl
@[simp] theorem z_mul (a b : Un L) : (a * b).z = a.z + b.z - th * cj a.y * b.y := rfl
@[simp] theorem y_inv (a : Un L) : a⁻¹.y = -a.y := rfl
@[simp] theorem z_inv (a : Un L) : a⁻¹.z = -cj a.z := rfl

instance : Group (Un L) := Group.ofLeftAxioms
  (fun a b c => ext' (by simp [add_assoc]) (by simp; ring))
  (fun a => ext' (by simp) (by simp))
  (fun a => ext' (by simp) (by
    have h1 := a.adm; unfold Adm at h1
    simp only [z_mul, z_inv, y_inv, z_one, map_neg]
    linear_combination h1))

theorem eq_one {a : Un L} (h : a.z = 0) : a = 1 := by
  have h1 := a.adm; unfold Adm at h1
  rw [h] at h1
  simp only [map_zero, sub_self, zero_add, mul_eq_zero, th_ne, false_or, cj_eq_zero,
    or_self] at h1
  exact ext' h1 h

theorem z_ne {a : Un L} (h : a ≠ 1) : a.z ≠ 0 := mt eq_one h
theorem ne_one {a : Un L} (h : a.z ≠ 0) : a ≠ 1 := fun e => h (by rw [e]; rfl)

/-- The element with coordinates `(y, f)`. -/
def mk' (y f : L) : Un L := ⟨y, re f - hv * th * (y * cj y), by
  unfold Adm
  simp only [map_sub, map_mul, cj_cj, cj_th, cj_hv, cj_re]
  linear_combination (-(th * (y * cj y))) * two_hv (L := L)⟩

@[simp] theorem y_mk' (y f : L) : (mk' y f).y = y := rfl
theorem z_mk' (y f : L) : (mk' y f).z = re f - hv * th * (y * cj y) := rfl

theorem z_eq (a : Un L) : a.z = re a.z - hv * th * (a.y * cj a.y) := by
  have h1 := a.adm; unfold Adm at h1
  unfold re
  linear_combination hv * h1 - a.z * two_hv (L := L)

theorem mk'_re (a : Un L) : mk' a.y a.z = a := ext' rfl a.z_eq.symm

/-- The central element `re f`. -/
def cen (f : L) : Un L := ⟨0, re f, by simp [Adm]⟩

@[simp] theorem y_cen (f : L) : (cen f).y = 0 := rfl
@[simp] theorem z_cen (f : L) : (cen f).z = re f := rfl

theorem cen_add (f g : L) : cen (f + g) = cen f * cen g := ext' (by simp) (by simp [re_add])
@[simp] theorem cen_zero : cen (0 : L) = 1 := ext' rfl (by simp)
theorem cen_neg (f : L) : cen (-f) = (cen f)⁻¹ := ext' (by simp) (by simp [re_neg])

theorem eq_cen {a : Un L} (h : a.y = 0) : a = cen a.z := by
  refine ext' h ?_
  conv_lhs => rw [a.z_eq]
  simp [h]

theorem comm_of {a : Un L} (h : a.y = 0) (b : Un L) : Commute a b :=
  ext' (by simp [h]) (by simp [h]; ring)

theorem cj_z_of {a : Un L} (h : a.y = 0) : cj a.z = a.z := by
  have h1 := a.adm; unfold Adm at h1
  rw [h] at h1; simp at h1; exact (sub_eq_zero.1 h1).symm

/-- Scaling by a fixed scalar. -/
def scl (r : L) (hr : cj r = r) (a : Un L) : Un L := mk' (r * a.y) (r * a.z)

@[simp] theorem y_scl (r : L) (hr : cj r = r) (a : Un L) : (scl r hr a).y = r * a.y := rfl
theorem z_scl (r : L) (hr : cj r = r) (a : Un L) :
    (scl r hr a).z = r * re a.z - hv * th * (r * a.y * (r * cj a.y)) := by
  rw [scl, z_mk', re_mul hr, map_mul, hr]

theorem re_mul' (a b : Un L) : re (a * b).z = re a.z + re b.z +
    hv * th * (a.y * cj b.y - cj a.y * b.y) := by
  simp only [re, z_mul, map_sub, map_add, map_mul, cj_cj, cj_th]; ring

theorem pow_eq (a : Un L) (k : ℕ) : a ^ k = scl (k : L) (cj_nat k) a := by
  induction k with
  | zero => exact ext' (by simp) (by simp [z_scl])
  | succ k ih =>
    rw [pow_succ, ih]
    refine ext' (by simp; ring) ?_
    rw [z_mul, y_scl, z_scl, z_scl, map_mul, cj_nat]
    push_cast
    linear_combination a.z_eq + (k * th * (a.y * cj a.y)) * two_hv (L := L)

/-- The action of the torus. -/
def act (b : Lˣ) (a : Un L) : Un L := ⟨cj (b : L) ^ 2 / b * a.y, nm (b : L) * a.z, by
  have h1 := a.adm; unfold Adm at *
  have hb := b.ne_zero; have hb' := cj_ne hb
  simp only [map_mul, map_div₀, map_pow, cj_cj, cj_nm, nm]
  field_simp
  linear_combination ((b : L) * cj (b : L)) * h1⟩

@[simp] theorem y_act (b : Lˣ) (a : Un L) : (act b a).y = cj (b : L) ^ 2 / b * a.y := rfl
@[simp] theorem z_act (b : Lˣ) (a : Un L) : (act b a).z = nm (b : L) * a.z := rfl

theorem act_mul (b : Lˣ) (x x' : Un L) : act b (x * x') = act b x * act b x' := by
  have hb := b.ne_zero; have hb' := cj_ne hb
  refine ext' (by simp; ring) ?_
  simp only [z_act, z_mul, y_act, map_mul, map_div₀, map_pow, cj_cj, nm]
  field_simp

@[simp] theorem act_one (x : Un L) : act 1 x = x := ext' (by simp) (by simp [nm])

theorem act_act (b c : Lˣ) (x : Un L) : act (b * c) x = act b (act c x) :=
  ext' (by simp; ring) (by simp [nm_mul]; ring)

@[simp] theorem act_un_one (b : Lˣ) : act b (1 : Un L) = 1 := ext' (by simp) (by simp)

theorem act_ne {b : Lˣ} {x : Un L} (h : x ≠ 1) : act b x ≠ 1 := ne_one (mul_ne_zero (nm_ne b.ne_zero) (z_ne h))

theorem act_scl (b : Lˣ) (r : L) (hr : cj r = r) (x : Un L) :
    act b (scl r hr x) = scl r hr (act b x) := by
  have hb := b.ne_zero; have hb' := cj_ne hb
  refine ext' (by simp; ring) ?_
  rw [z_act, z_scl, z_scl, z_act, y_act, re_mul (cj_nm _)]
  simp only [map_mul, map_div₀, map_pow, cj_cj, nm]
  field_simp

end Un

/-- `sg b = 1 / conj b`. -/
def sg (b : Lˣ) : Lˣ := (Units.map (cj : L →+* L).toMonoidHom b)⁻¹

@[simp] theorem val_sg (b : Lˣ) : (sg b : L) = (cj (b : L))⁻¹ := by simp [sg]
@[simp] theorem sg_sg (b : Lˣ) : sg (sg b) = b := Units.ext (by simp)
theorem sg_mul (b c : Lˣ) : sg (b * c) = sg b * sg c := Units.ext (by simp [mul_comm])
@[simp] theorem sg_inv (b : Lˣ) : sg b⁻¹ = (sg b)⁻¹ := Units.ext (by simp)
@[simp] theorem sg_one : sg (1 : Lˣ) = 1 := Units.ext (by simp)
@[simp] theorem sg_neg_one : sg (-1 : Lˣ) = -1 := Units.ext (by simp)
theorem sg_zpow (b : Lˣ) (k : ℤ) : sg (b ^ k) = sg b ^ k := Units.ext (by simp)
theorem sg_of_fix {b : Lˣ} (h : cj (b : L) = b) : sg b = b⁻¹ := Units.ext (by simp [h])

open Classical in
/-- A total embedding into the units. -/
def un (x : L) : Lˣ := if h : x = 0 then 1 else Units.mk0 x h

theorem val_un {x : L} (h : x ≠ 0) : (un x : L) = x := by rw [un, dite_eq_right h]; rfl

namespace Un

theorem adm_inv (a : Un L) (h : a ≠ 1) : Adm (-a.y / a.z) (-a.z⁻¹) := by
  have h1 := a.adm; unfold Adm at *
  have hz := z_ne h; have hz' := cj_ne hz
  simp only [map_neg, map_div₀, map_inv₀]
  field_simp
  linear_combination h1

/-- The left factor of `w u w`. -/
def lam (a : Un L) : Un L := open Classical in if h : a = 1 then 1 else ⟨_, _, adm_inv a h⟩

/-- The right factor of `w u w`. -/
def rho (a : Un L) : Un L := open Classical in if h : a = 1 then 1 else
  ⟨-a.y / cj a.z, -a.z⁻¹, by
    have := adm_inv a h; unfold Adm at *
    simp only [map_neg, map_div₀, map_inv₀, cj_cj] at *
    linear_combination this⟩

/-- The torus factor of `w u w`. -/
def al (a : Un L) : Lˣ := un (-(cj a.z)⁻¹)

variable {a : Un L}

theorem y_lam (h : a ≠ 1) : a.lam.y = -a.y / a.z := by rw [lam, dite_eq_right h]
theorem z_lam (h : a ≠ 1) : a.lam.z = -a.z⁻¹ := by rw [lam, dite_eq_right h]
theorem y_rho (h : a ≠ 1) : a.rho.y = -a.y / cj a.z := by rw [rho, dite_eq_right h]
theorem z_rho (h : a ≠ 1) : a.rho.z = -a.z⁻¹ := by rw [rho, dite_eq_right h]
theorem val_al (h : a ≠ 1) : (a.al : L) = -(cj a.z)⁻¹ :=
  val_un (neg_ne_zero.2 (inv_ne_zero (cj_ne (z_ne h))))

/-- The middle factor in the product formula. -/
def mid (a b : Un L) : Un L := act (-1) a.rho * b.lam

theorem z_mid {b : Un L} (ha : a ≠ 1) (hb : b ≠ 1) : (mid a b).z = -(a * b).z / (a.z * b.z) := by
  have h1 := z_ne ha; have h2 := z_ne hb
  rw [mid, z_mul, z_act, y_act, z_rho ha, z_lam hb, y_rho ha, y_lam hb, z_mul]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one, nm, map_mul, map_div₀, cj_cj]
  field_simp
  simp only [map_one]
  ring

end Un

end

end ShellLib.U3
