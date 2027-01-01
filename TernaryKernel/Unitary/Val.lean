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

public import TernaryKernel.Unitary.Lift

/-! # An unramified discrete valuation on a field with involution -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Un

/-- An unramified discrete valuation. -/
class QV (L : Type) [Field L] [QF L] where
  ord : L → ℤ
  ord_zero : ord 0 = 0
  ord_mul : ∀ {x y : L}, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  ord_add : ∀ {x y : L}, x + y ≠ 0 → (x ≠ 0 ∧ ord x ≤ ord (x + y)) ∨ (y ≠ 0 ∧ ord y ≤ ord (x + y))
  ord_cj : ∀ x, ord (cj x) = ord x
  ord_th : ord (th : L) = 0
  ord_hv : ord (hv : L) = 0
  pi : Lˣ
  cj_pi : cj (pi : L) = pi
  ord_pi : ord (pi : L) = 1

export QV (ord ord_zero ord_mul ord_cj ord_th ord_hv pi cj_pi ord_pi)

variable {L : Type} [Field L] [QF L] [QV L]

attribute [simp] ord_zero ord_cj ord_th ord_hv ord_pi

theorem hv_ne : (hv : L) ≠ 0 := fun h => by
  have := two_hv (L := L); rw [h, mul_zero] at this; exact zero_ne_one this

@[simp] theorem ord_one : ord (1 : L) = 0 := by
  have := ord_mul (one_ne_zero (α := L)) one_ne_zero
  rw [mul_one] at this; omega

@[simp] theorem ord_inv (x : L) : ord x⁻¹ = -ord x := by
  by_cases h : x = 0
  · simp [h]
  have := ord_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, ord_one] at this; omega

@[simp] theorem ord_neg_one : ord (-1 : L) = 0 := by
  have := ord_mul (neg_ne_zero.2 (one_ne_zero (α := L))) (neg_ne_zero.2 one_ne_zero)
  rw [neg_mul_neg, mul_one, ord_one] at this; omega

@[simp] theorem ord_neg (x : L) : ord (-x) = ord x := by
  by_cases h : x = 0
  · simp [h]
  rw [← neg_one_mul, ord_mul (neg_ne_zero.2 one_ne_zero) h, ord_neg_one, zero_add]

theorem ord_div {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : ord (x / y) = ord x - ord y := by
  rw [div_eq_mul_inv, ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]

@[simp] theorem ord_nm (x : L) : ord (nm x) = 2 * ord x := by
  by_cases h : x = 0
  · simp [h]
  rw [nm, ord_mul h (cj_ne h), ord_cj]; ring

@[simp] theorem ord_umul (a b : Lˣ) : ord ((a * b : Lˣ) : L) = ord (a : L) + ord (b : L) :=
  ord_mul a.ne_zero b.ne_zero

@[simp] theorem ord_uzpow (a : Lˣ) (k : ℤ) : ord ((a ^ k : Lˣ) : L) = k * ord (a : L) := by
  have h : ∀ m : ℕ, ord ((a ^ m : Lˣ) : L) = m * ord (a : L) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ord_umul, ih]; push_cast; ring
  cases k with
  | ofNat m => simpa using h m
  | negSucc m => rw [zpow_negSucc, Units.val_inv_eq_inv_val, ord_inv, h]; push_cast [Int.negSucc_eq]; ring

@[simp] theorem cj_uzpow {a : Lˣ} (h : cj (a : L) = a) (k : ℤ) : cj ((a ^ k : Lˣ) : L) = (a ^ k : Lˣ) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, h]

/-! ### Depth -/

/-- `x` has depth at least `k`. -/
def Dp (k : ℤ) (x : L) : Prop := x = 0 ∨ k ≤ ord x

theorem dp_zero (k : ℤ) : Dp k (0 : L) := Or.inl rfl

theorem dp_iff {k : ℤ} {x : L} (h : x ≠ 0) : Dp k x ↔ k ≤ ord x := by simp [Dp, h]

theorem dp_self (x : L) : Dp (ord x) x := Or.inr le_rfl

theorem Dp.mono {k l : ℤ} {x : L} (h : Dp l x) (hkl : k ≤ l) : Dp k x :=
  h.imp_right (le_trans hkl)

theorem Dp.add {k : ℤ} {x y : L} (hx : Dp k x) (hy : Dp k y) : Dp k (x + y) := by
  by_cases h : x + y = 0
  · exact Or.inl h
  refine Or.inr ?_
  rcases QV.ord_add h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact le_trans ((dp_iff h1).1 hx) h2
  · exact le_trans ((dp_iff h1).1 hy) h2

@[simp] theorem dp_neg {k : ℤ} {x : L} : Dp k (-x) ↔ Dp k x := by simp [Dp]
@[simp] theorem dp_cj {k : ℤ} {x : L} : Dp k (cj x) ↔ Dp k x := by simp [Dp]

theorem Dp.sub {k : ℤ} {x y : L} (hx : Dp k x) (hy : Dp k y) : Dp k (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (dp_neg.2 hy)

theorem Dp.mul {k l : ℤ} {x y : L} (hx : Dp k x) (hy : Dp l y) : Dp (k + l) (x * y) := by
  by_cases h1 : x = 0
  · simp [h1, Dp]
  by_cases h2 : y = 0
  · simp [h2, Dp]
  exact Or.inr (by rw [ord_mul h1 h2]; exact add_le_add ((dp_iff h1).1 hx) ((dp_iff h2).1 hy))

theorem Dp.mul' {k l m : ℤ} {x y : L} (hx : Dp k x) (hy : Dp l y) (h : m ≤ k + l) : Dp m (x * y) :=
  (hx.mul hy).mono h

theorem dp_mul_iff {k l : ℤ} {c x : L} (hc : c ≠ 0) (hl : ord c = l) : Dp (l + k) (c * x) ↔ Dp k x := by
  by_cases h : x = 0
  · simp [h, Dp]
  rw [dp_iff h, dp_iff (mul_ne_zero hc h), ord_mul hc h, hl]; omega

theorem dp_mul_unit {k : ℤ} {c x : L} (hc : c ≠ 0) (hl : ord c = 0) : Dp k (c * x) ↔ Dp k x := by
  simpa using dp_mul_iff (k := k) (x := x) hc hl

theorem dp_nm {k : ℤ} {x : L} : Dp (2 * k) (nm x) ↔ Dp k x := by
  by_cases h : x = 0
  · simp [h, Dp]
  rw [dp_iff h, dp_iff (nm_ne h), ord_nm]; omega

theorem Dp.re {k : ℤ} {x : L} (h : Dp k x) : Dp k (re x) :=
  (dp_mul_unit hv_ne ord_hv).2 (h.add (dp_cj.2 h))

theorem Dp.of_not {k : ℤ} {x : L} (h : ¬ Dp (k + 1) x) : x ≠ 0 ∧ ord x ≤ k := by
  simp only [Dp, not_or, not_le] at h; exact ⟨h.1, by omega⟩

/-- The imaginary part. -/
def imz (y : L) : L := hv * th * (y * cj y)

theorem imz_eq (y : L) : imz y = hv * th * nm y := rfl

theorem imz_ne {y : L} (h : y ≠ 0) : imz y ≠ 0 :=
  mul_ne_zero (mul_ne_zero hv_ne th_ne) (nm_ne h)

theorem ord_imz {y : L} (h : y ≠ 0) : ord (imz y) = 2 * ord y := by
  rw [imz_eq, ord_mul (mul_ne_zero hv_ne th_ne) (nm_ne h), ord_mul hv_ne th_ne]; simp

theorem dp_imz {k : ℤ} {y : L} : Dp (2 * k) (imz y) ↔ Dp k y := by
  rw [imz_eq, dp_mul_unit (mul_ne_zero hv_ne th_ne) (by rw [ord_mul hv_ne th_ne]; simp), dp_nm]

theorem imz_eq' (x : Un L) : imz x.y = re x.z - x.z := by
  unfold imz; linear_combination x.z_eq

theorem dp_imz_of {k : ℤ} (x : Un L) (h : Dp k x.z) : Dp k (imz x.y) := by
  rw [imz_eq']; exact h.re.sub h

theorem dp_y_of (x : Un L) (h : Dp 0 x.z) : Dp 0 x.y :=
  dp_imz.1 (by simpa using dp_imz_of x h)

theorem dp_y_of' (x : Un L) (h : Dp 1 x.z) : Dp 1 x.y := by
  have := dp_imz_of x h
  by_cases hy : x.y = 0
  · exact Or.inl hy
  have := (dp_iff (imz_ne hy)).1 this
  rw [ord_imz hy] at this
  exact Or.inr (by omega)

/-- If `z` has odd order, its real part has the same order. -/
theorem odd_re {x : Un L} (hx : x ≠ 1) (h : Odd (ord x.z)) :
    re x.z ≠ 0 ∧ ord (re x.z) = ord x.z := by
  have hz := z_ne hx
  have h1 := (dp_self x.z).re
  have h2 : Dp (ord x.z + 1) (imz x.y) := by
    by_cases hy : x.y = 0
    · exact Or.inl (by simp [hy, imz])
    have := (dp_iff (imz_ne hy)).1 (dp_imz_of x (dp_self x.z))
    rw [ord_imz hy] at this
    obtain ⟨m, hm⟩ := h
    exact Or.inr (by rw [ord_imz hy]; omega)
  have h3 : ¬ Dp (ord x.z + 1) (re x.z) := fun h3 => by
    have : Dp (ord x.z + 1) x.z := (congrArg (Dp (ord x.z + 1)) x.z_eq).mpr (h3.sub h2)
    have := (dp_iff hz).1 this; omega
  obtain ⟨h4, h5⟩ := Dp.of_not h3
  exact ⟨h4, le_antisymm h5 ((dp_iff h4).1 h1)⟩

end

end ShellLib.U3
