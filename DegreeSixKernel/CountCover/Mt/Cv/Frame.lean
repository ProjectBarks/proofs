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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Steinberg frames for central extensions of `SL₂(F)`

A `Frame F E n` consists of lifts `X`, `Y` of the upper and lower unipotent elements of
`SL₂(F)` to a group `E`, together with a central copy of `ZMod n` and the cocycle `c` of the
lifts `H t` of the diagonal elements. We derive the relations among them.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false

noncomputable section

namespace CountCover.Mt

variable {F E : Type} [Field F] [Group E] {n : ℕ}

/-- The Weyl element `W t = X t Y (-t⁻¹) X t`. -/
def Wd (X Y : F → E) (t : Fˣ) : E := X t * Y (-(t : F)⁻¹) * X t

/-- The diagonal element `H t = W t W (-1)`. -/
def Hd (X Y : F → E) (t : Fˣ) : E := Wd X Y t * Wd X Y (-1)

variable (F E n) in
/-- Lifts of the unipotent elements with a central `ZMod n`. -/
structure Frame where
  ι : ZMod n → E
  ι_add : ∀ a b, ι (a + b) = ι a * ι b
  cen : ∀ a e, e * ι a = ι a * e
  X : F → E
  Y : F → E
  X_add : ∀ s t, X (s + t) = X s * X t
  Y_add : ∀ s t, Y (s + t) = Y s * Y t
  WX : ∀ (s : Fˣ) (u : F), Wd X Y s * X u = Y (-u / (s : F) ^ 2) * Wd X Y s
  WY : ∀ (s : Fˣ) (u : F), Wd X Y s * Y u = X (-u * (s : F) ^ 2) * Wd X Y s
  c : Fˣ → Fˣ → ZMod n
  hc : ∀ s t, Hd X Y s * Hd X Y t = ι (c s t) * Hd X Y (s * t)

namespace Frame

variable (S : Frame F E n)

/-! ### The central part -/

@[simp] theorem ι_zero : S.ι 0 = 1 := by
  have := S.ι_add 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

theorem ι_neg (a : ZMod n) : S.ι (-a) = (S.ι a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← S.ι_add, neg_add_cancel, ι_zero])

theorem ι_sub (a b : ZMod n) : S.ι (a - b) = S.ι a * (S.ι b)⁻¹ := by
  rw [sub_eq_add_neg, ι_add, ι_neg]

@[simp] theorem ι_ι (a b : ZMod n) (e : E) : S.ι a * (S.ι b * e) = S.ι (a + b) * e := by
  rw [ι_add, mul_assoc]

theorem mul_ι (a : ZMod n) (e : E) : e * S.ι a = S.ι a * e := S.cen a e

@[simp] theorem mul_ι' (a : ZMod n) (e f : E) : e * (S.ι a * f) = S.ι a * (e * f) := by
  rw [← mul_assoc, S.cen, mul_assoc]

theorem eq_ι_neg {a : ZMod n} {e f : E} (h : e = S.ι a * f) : f = S.ι (-a) * e := by
  rw [h, ι_ι, neg_add_cancel, ι_zero, one_mul]

/-! ### Unipotent elements -/

@[simp] theorem X_zero : S.X 0 = 1 := by
  have := S.X_add 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

@[simp] theorem Y_zero : S.Y 0 = 1 := by
  have := S.Y_add 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

theorem X_neg (t : F) : S.X (-t) = (S.X t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← X_add, neg_add_cancel, X_zero])

theorem Y_neg (t : F) : S.Y (-t) = (S.Y t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Y_add, neg_add_cancel, Y_zero])

/-! ### Weyl elements -/

/-- The Weyl element. -/
abbrev W (t : Fˣ) : E := Wd S.X S.Y t

/-- The diagonal element. -/
abbrev H (t : Fˣ) : E := Hd S.X S.Y t

theorem W_def (t : Fˣ) : S.W t = S.X t * S.Y (-(t : F)⁻¹) * S.X t := rfl

theorem H_def (t : Fˣ) : S.H t = S.W t * S.W (-1) := rfl

theorem H_mul (s t : Fˣ) : S.H s * S.H t = S.ι (S.c s t) * S.H (s * t) := S.hc s t

theorem WX' {s : Fˣ} {u v : F} (h : v = -u / (s : F) ^ 2) : S.W s * S.X u = S.Y v * S.W s := by
  rw [h, WX]

theorem WY' {s : Fˣ} {u v : F} (h : v = -u * (s : F) ^ 2) : S.W s * S.Y u = S.X v * S.W s := by
  rw [h, WY]

theorem XW' {s : Fˣ} {u v : F} (h : u = -v * (s : F) ^ 2) : S.X u * S.W s = S.W s * S.Y v :=
  (S.WY' h).symm

theorem YW' {s : Fˣ} {u v : F} (h : u = -v / (s : F) ^ 2) : S.Y u * S.W s = S.W s * S.X v :=
  (S.WX' h).symm

theorem W_alt (t : Fˣ) : S.W t = S.Y (-(t : F)⁻¹) * S.X t * S.Y (-(t : F)⁻¹) := by
  have h : S.W t * S.X t = S.Y (-(t : F)⁻¹) * S.W t := S.WX' (by field_simp)
  rw [S.W_def t] at h ⊢
  exact mul_right_cancel (h.trans (by simp only [mul_assoc]))

theorem WW' {s t r : Fˣ} (h : (r : F) = (s : F) ^ 2 / t) : S.W s * S.W t = S.W r * S.W s := by
  have h1 : S.W s * S.X t = S.Y (-(r : F)⁻¹) * S.W s := S.WX' (by rw [h]; field_simp)
  have h2 : S.W s * S.Y (-(t : F)⁻¹) = S.X r * S.W s := S.WY' (by rw [h]; field_simp)
  rw [S.W_def t, S.W_alt r]
  calc S.W s * (S.X t * S.Y (-(t : F)⁻¹) * S.X t)
      = S.W s * S.X t * S.Y (-(t : F)⁻¹) * S.X t := by simp only [mul_assoc]
    _ = S.Y (-(r : F)⁻¹) * (S.W s * S.Y (-(t : F)⁻¹)) * S.X t := by rw [h1, mul_assoc _ (S.W s)]
    _ = S.Y (-(r : F)⁻¹) * S.X r * (S.W s * S.X t) := by rw [h2]; simp only [mul_assoc]
    _ = _ := by rw [h1]; simp only [mul_assoc]

theorem W_neg (t : Fˣ) : S.W (-t) = (S.W t)⁻¹ := by
  rw [S.W_def, S.W_def]
  simp only [Units.val_neg, inv_neg, neg_neg, X_neg, Y_neg, inv_inv, mul_inv_rev, mul_assoc]

@[simp] theorem H_one : S.H 1 = 1 := by rw [H_def, W_neg, mul_inv_cancel]

theorem W_eq (t : Fˣ) : S.W t = S.H t * S.W 1 := by
  rw [H_def, W_neg, inv_mul_cancel_right]

theorem HX' {s : Fˣ} {u v : F} (h : v = u * (s : F) ^ 2) : S.H s * S.X u = S.X v * S.H s := by
  rw [H_def, mul_assoc, S.WX' (v := -u) (by simp), ← mul_assoc,
    S.WY' (v := v) (by rw [h]; ring), mul_assoc]

theorem XH' {s : Fˣ} {u v : F} (h : u = v * (s : F) ^ 2) : S.X u * S.H s = S.H s * S.X v :=
  (S.HX' h).symm

theorem HW' {s t r : Fˣ} (h : (r : F) = (s : F) ^ 2 * t) : S.H s * S.W t = S.W r * S.H s := by
  rw [H_def, mul_assoc, S.WW' (r := t⁻¹) (by simp), ← mul_assoc,
    S.WW' (r := r) (by rw [h]; simp [div_eq_mul_inv]), mul_assoc]

theorem H_mul_W (s t : Fˣ) : S.H s * S.W t = S.ι (S.c s t) * S.W (s * t) := by
  rw [S.W_eq t, ← mul_assoc, H_mul, mul_assoc, ← W_eq]

/-- `W s W (-r) = H s (H r)⁻¹`. -/
theorem W_W_neg {d r s : Fˣ} (h : s = d * r) : S.W s * S.W (-r) = S.ι (-S.c d r) * S.H d := by
  subst h
  have : S.H (d * r) * (S.H r)⁻¹ = S.ι (-S.c d r) * S.H d := by
    rw [S.eq_ι_neg (S.H_mul d r), mul_assoc, mul_inv_cancel_right]
  rw [← this, S.H_def, S.H_def, S.W_neg r]; group

theorem HY' {s : Fˣ} {u v : F} (h : u = v * (s : F) ^ 2) : S.H s * S.Y u = S.Y v * S.H s := by
  rw [H_def, mul_assoc, S.WY' (v := -u) (by simp), ← mul_assoc,
    S.WX' (v := v) (by rw [h]; field_simp), mul_assoc]

/-! ### Relations satisfied by the cocycle -/

section Rel

variable (hinj : Function.Injective S.ι)
include hinj

theorem c_ext {a b : ZMod n} {e : E} (h : S.ι a * e = S.ι b * e) : a = b :=
  hinj (mul_right_cancel h)

theorem c_cocycle (s t u : Fˣ) : S.c s t + S.c (s * t) u = S.c t u + S.c s (t * u) := by
  refine S.c_ext hinj (e := S.H (s * t * u)) ?_
  have h1 : S.H s * S.H t * S.H u = S.ι (S.c s t + S.c (s * t) u) * S.H (s * t * u) := by
    rw [H_mul, mul_assoc, H_mul, ι_ι]
  rw [← h1, mul_assoc, H_mul, mul_ι', H_mul, ι_ι, mul_assoc s]

theorem c_one_left (t : Fˣ) : S.c 1 t = 0 := by
  have := S.H_mul 1 t
  rw [H_one, one_mul, one_mul] at this
  exact S.c_ext hinj (e := S.H t) (by rw [← this]; simp)

theorem c_one_right (t : Fˣ) : S.c t 1 = 0 := by
  have := S.H_mul t 1
  rw [H_one, mul_one, mul_one] at this
  exact S.c_ext hinj (e := S.H t) (by rw [← this]; simp)

theorem c_neg_mul (d r : Fˣ) : S.c d (-(d * r)) = S.c d r := by
  have e : S.W (d * r) * S.W (-r) = S.W (d * -(d * r)) * S.W (- -(d * r)) := by
    rw [neg_neg]; exact S.WW' (by push_cast; field_simp)
  rw [S.W_W_neg rfl, S.W_W_neg rfl] at e
  exact neg_injective (S.c_ext hinj e).symm

theorem c_sq (t a : Fˣ) : S.c t (a * a) = S.c t a - S.c a t := by
  have h1 : S.H a * S.H t = S.ι (S.c a t - S.c t a) * (S.H t * S.H a) := by
    rw [H_mul, H_mul, mul_comm t a, ι_ι, sub_add_cancel]
  have h2 : S.H a * S.H t = S.ι (-S.c t (a * a)) * (S.H t * S.H a) := by
    rw [← mul_assoc, ← S.W_W_neg (s := t * (a * a)) rfl, S.H_def t, ← mul_assoc,
      S.HW' (r := t * (a * a)) (by push_cast; ring), mul_assoc,
      S.HW' (r := -(a * a)) (by push_cast; ring), mul_assoc]
  have := S.c_ext hinj (h2.symm.trans h1)
  linear_combination -this

end Rel

/-- Moving the last factor of a five-term product to the front. -/
theorem rot_left {k : E} {p q u v w p' : F} (hk : k * S.Y w = S.Y p' * k)
    (h : k = S.Y p * S.X u * S.Y q * S.X v * S.Y w) :
    S.X u * S.Y q = S.Y (-p - p') * k * S.X (-v) := by
  have : S.Y (-p') * k = S.Y p * S.X u * S.Y q * S.X v := by
    rw [Y_neg, inv_mul_eq_iff_eq_mul, ← mul_right_cancel_iff (a := S.Y w), mul_assoc, ← h, hk]
  rw [sub_eq_add_neg, Y_add, mul_assoc (S.Y _), this, Y_neg, X_neg]; group

/-- Moving the first factor of a five-term product to the back. -/
theorem rot_right {k : E} {p q u v w u' : F} (hk : S.X p * k = k * S.X u')
    (h : k = S.X p * (S.Y q * S.X u * S.Y w * S.X v)) :
    S.X u * S.Y w = S.Y (-q) * k * S.X (-u' - v) := by
  have : k * S.X (-u') = S.Y q * S.X u * S.Y w * S.X v := by
    rw [X_neg, mul_inv_eq_iff_eq_mul, ← mul_left_cancel_iff (a := S.X p), ← mul_assoc, ← h, hk]
  rw [sub_eq_add_neg, X_add, ← mul_assoc, mul_assoc (S.Y _), this, Y_neg, X_neg]; group

theorem ιH_Y {z : ZMod n} {d : Fˣ} {u v : F} (h : u = v * (d : F) ^ 2) :
    S.ι z * S.H d * S.Y u = S.Y v * (S.ι z * S.H d) := by
  rw [mul_assoc, S.HY' h, mul_ι']

theorem X_ιH {z : ZMod n} {d : Fˣ} {u v : F} (h : u = v * (d : F) ^ 2) :
    S.X u * (S.ι z * S.H d) = S.ι z * S.H d * S.X v := by
  rw [mul_ι', S.XH' h, mul_assoc]

/-- The Steinberg relation. -/
theorem c_steinberg (hinj : Function.Injective S.ι) {d f : Fˣ} (hf : (f : F) = 1 - d)
    (t : Fˣ) : S.c d (f * t) = S.c d t := by
  obtain ⟨e, he⟩ : ∃ e : Fˣ, e = -f := ⟨_, rfl⟩
  have he' : (e : F) = d - 1 := by rw [he]; push_cast; rw [hf]; ring
  have he0 := e.ne_zero
  have A := S.rot_left (p := -((e : F) * t)⁻¹) (u := e * t) (q := (t : F)⁻¹)
    (v := -(e * t / d)) (S.ιH_Y (z := -S.c d (e * t / d)) (d := d) (u := d / (e * t))
      (v := 1 / (d * e * t)) (by field_simp)) (by
    rw [← S.W_W_neg (s := e * t) (by simp), S.W_alt, S.W_alt]
    have : (t : F)⁻¹ = -((e : F) * t)⁻¹ + d / (e * t) := by field_simp; linear_combination he'
    have e1 : -(((-(e * t / d)) : Fˣ) : F)⁻¹ = d / (e * t) := by push_cast; field_simp
    rw [e1, this, Y_add]; push_cast; simp only [mul_assoc])
  have B := S.rot_right (q := -((d : F) * t)⁻¹) (u := e * t) (w := (t : F)⁻¹) (v := -t)
    (S.X_ιH (z := -S.c d t) (d := d) (u := d * t) (v := t / d) (by field_simp)) (by
    rw [← S.W_W_neg (s := d * t) rfl, S.W_def, S.W_def]
    have : (e : F) * t = d * t + -t := by rw [he']; ring
    rw [this, X_add]; push_cast; simp only [inv_neg, neg_neg, mul_assoc])
  have e2 : - -((e : F) * t)⁻¹ - 1 / ((d : F) * e * t) = - -((d : F) * t)⁻¹ := by
    field_simp; linear_combination -he'
  have e3 : - -((e : F) * t / d) = -(t / d) - -t := by field_simp; linear_combination he'
  rw [e2, e3, B] at A
  have h' := neg_injective (S.c_ext hinj (mul_left_cancel (mul_right_cancel A)))
  rw [h', ← S.c_neg_mul hinj d (e * t / d), he]
  congr 1
  ext; push_cast; field_simp

end Frame

end CountCover.Mt

end
end
