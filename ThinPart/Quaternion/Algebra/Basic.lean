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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Defs.Order

@[expose] public section

set_option linter.all false

/-!
# Quaternion algebras `(a, b)_R`: reduced norm, trace, base change, norm-one group
-/

set_option linter.unusedSectionVars false

namespace GapTheory.QF.Algebra

/-- The quaternion algebra `(a, b)_R`. -/
abbrev Q (R : Type) [CommRing R] (a b : R) := QuaternionAlgebra R a 0 b

section Ring

variable {R : Type} [CommRing R] {a b : R}


/-- The scalar `r` in the algebra. -/
def sc (r : R) : Q R a b := ⟨r, 0, 0, 0⟩

theorem sc_eq (r : R) : (sc r : Q R a b) = algebraMap R (Q R a b) r := rfl

@[simp] theorem sc_re (r : R) : (sc r : Q R a b).re = r := rfl
@[simp] theorem sc_imI (r : R) : (sc r : Q R a b).imI = 0 := rfl
@[simp] theorem sc_imJ (r : R) : (sc r : Q R a b).imJ = 0 := rfl
@[simp] theorem sc_imK (r : R) : (sc r : Q R a b).imK = 0 := rfl

theorem sc_injective : Function.Injective (sc : R → Q R a b) := fun _ _ h => congrArg (·.re) h

theorem sc_mul (r : R) (x : Q R a b) : sc r * x = r • x := (_root_.Algebra.smul_def r x).symm
theorem mul_sc (r : R) (x : Q R a b) : x * sc r = r • x := by
  rw [← sc_mul]; ext <;> simp [mul_comm]
@[simp] theorem sc_add (r s : R) : (sc (r + s) : Q R a b) = sc r + sc s := by ext <;> simp
@[simp] theorem sc_sub (r s : R) : (sc (r - s) : Q R a b) = sc r - sc s := by ext <;> simp
@[simp] theorem sc_zero : (sc 0 : Q R a b) = 0 := rfl
@[simp] theorem sc_one : (sc 1 : Q R a b) = 1 := rfl
theorem sc_smul (r s : R) : r • (sc s : Q R a b) = sc (r * s) := by ext <;> simp

@[simp] theorem nrd_zero : nrd (0 : Q R a b) = 0 := by simp [nrd]
@[simp] theorem nrd_neg (x : Q R a b) : nrd (-x) = nrd x := by simp [nrd]
@[simp] theorem nrd_smul (r : R) (x : Q R a b) : nrd (r • x) = r ^ 2 * nrd x := by
  simp [nrd]; ring
@[simp] theorem nrd_sc (r : R) : nrd (sc r : Q R a b) = r ^ 2 := by simp [nrd]
@[simp] theorem nrd_pow (x : Q R a b) (n : ℕ) : nrd (x ^ n) = nrd x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, nrd_mul, ih]

@[simp] theorem trd_zero : trd (0 : Q R a b) = 0 := by simp [trd]
@[simp] theorem trd_one : trd (1 : Q R a b) = 2 := by simp [trd]
@[simp] theorem trd_add (x y : Q R a b) : trd (x + y) = trd x + trd y := by simp [trd]; ring
@[simp] theorem trd_sub (x y : Q R a b) : trd (x - y) = trd x - trd y := by simp [trd]; ring
@[simp] theorem trd_neg (x : Q R a b) : trd (-x) = -trd x := by simp [trd]
@[simp] theorem trd_smul (r : R) (x : Q R a b) : trd (r • x) = r * trd x := by simp [trd]; ring
@[simp] theorem trd_star (x : Q R a b) : trd (star x) = trd x := by simp [trd]
@[simp] theorem trd_sc (r : R) : trd (sc r : Q R a b) = 2 * r := rfl
theorem trd_mul_comm (x y : Q R a b) : trd (x * y) = trd (y * x) := by simp [trd]; ring

theorem mul_star_self (x : Q R a b) : x * star x = sc (nrd x) := by
  ext <;> simp [nrd] <;> ring
theorem star_mul_self' (x : Q R a b) : star x * x = sc (nrd x) := star_mul_self x
theorem add_star_self (x : Q R a b) : x + star x = sc (trd x) := by
  ext <;> simp [trd]; ring
theorem star_eq_sub (x : Q R a b) : star x = sc (trd x) - x := by
  rw [← add_star_self]; abel
theorem star_smul' (r : R) (x : Q R a b) : star (r • x) = r • star x := by ext <;> simp

/-- Cayley-Hamilton. -/
theorem sq_eq (x : Q R a b) : x * x = trd x • x - sc (nrd x) := by
  ext <;> simp [nrd, trd] <;> ring

theorem nrd_add (x y : Q R a b) : nrd (x + y) = nrd x + nrd y + trd (x * star y) := by
  simp [nrd, trd]; ring

theorem nrd_sc_add (r : R) (x : Q R a b) : nrd (sc r + x) = r ^ 2 + r * trd x + nrd x := by
  simp [nrd, trd]; ring

theorem trd_mul_add (x y : Q R a b) : trd (x * y) + trd (x * star y) = trd x * trd y := by
  simp [trd]; ring

/-- `nrd` as a monoid homomorphism. -/
def nrdHom : Q R a b →* R where
  toFun := nrd
  map_one' := nrd_one
  map_mul' := nrd_mul

/-- `trd` as a linear map. -/
def trdLin : Q R a b →ₗ[R] R where
  toFun := trd
  map_add' := trd_add
  map_smul' := trd_smul

/-- The coordinates of a quaternion. -/
def coord (x : Q R a b) : Fin 4 → R := ![x.re, x.imI, x.imJ, x.imK]

/-- The quaternion with given coordinates. -/
def ofCoord (c : Fin 4 → R) : Q R a b := ⟨c 0, c 1, c 2, c 3⟩

@[simp] theorem coord_ofCoord (c : Fin 4 → R) (i : Fin 4) : coord (ofCoord c : Q R a b) i = c i := by
  fin_cases i <;> rfl
@[simp] theorem ofCoord_coord (x : Q R a b) : ofCoord (coord x) = x := rfl
@[simp] theorem coord_add (x y : Q R a b) (i : Fin 4) : coord (x + y) i = coord x i + coord y i := by
  fin_cases i <;> rfl
@[simp] theorem coord_sub (x y : Q R a b) (i : Fin 4) : coord (x - y) i = coord x i - coord y i := by
  fin_cases i <;> rfl
@[simp] theorem coord_neg (x : Q R a b) (i : Fin 4) : coord (-x) i = -coord x i := by
  fin_cases i <;> rfl
@[simp] theorem coord_smul (r : R) (x : Q R a b) (i : Fin 4) : coord (r • x) i = r * coord x i := by
  fin_cases i <;> rfl
@[simp] theorem coord_zero (i : Fin 4) : coord (0 : Q R a b) i = 0 := by fin_cases i <;> rfl

theorem ext_coord {x y : Q R a b} (h : ∀ i, coord x i = coord y i) : x = y :=
  QuaternionAlgebra.ext (h 0) (h 1) (h 2) (h 3)

theorem forall_coord {P : R → Prop} {x : Q R a b} :
    (∀ i, P (coord x i)) ↔ P x.re ∧ P x.imI ∧ P x.imJ ∧ P x.imK :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h i => by fin_cases i <;> simp [coord, h]⟩

/-- The `i`-th standard basis vector. -/
def bas (i : Fin 4) : Q R a b := ofCoord (Pi.single i 1)

theorem sum_bas (x : Q R a b) : ∑ i, coord x i • (bas i : Q R a b) = x := by
  rw [Fin.sum_univ_four]; ext <;> simp [bas, ofCoord, coord]

/-- The values of the trace form on the standard basis. -/
def gram (a b : R) : Fin 4 → R := ![2, 2 * a, 2 * b, -(2 * a * b)]

theorem trd_mul_bas (x : Q R a b) (i : Fin 4) : trd (x * bas i) = gram a b i * coord x i := by
  fin_cases i <;> simp [trd, bas, ofCoord, gram, coord] <;> ring

/-! ### Base change -/

variable {S : Type} [CommRing S]

attribute [simp] nrd_qmap
@[simp] theorem trd_qmap (f : R →+* S) (x : Q R a b) : trd (qmap f x) = f (trd x) := by
  simp [trd, map_ofNat]
@[simp] theorem qmap_star (f : R →+* S) (x : Q R a b) : qmap f (star x) = star (qmap f x) := by
  ext <;> simp
@[simp] theorem qmap_smul (f : R →+* S) (r : R) (x : Q R a b) : qmap f (r • x) = f r • qmap f x := by
  ext <;> simp
@[simp] theorem qmap_sc (f : R →+* S) (r : R) : qmap f (sc r : Q R a b) = sc (f r) := by
  ext <;> simp
@[simp] theorem coord_qmap (f : R →+* S) (x : Q R a b) (i : Fin 4) :
    coord (qmap f x) i = f (coord x i) := by fin_cases i <;> rfl
@[simp] theorem qmap_bas (f : R →+* S) (i : Fin 4) : qmap f (bas i : Q R a b) = bas i := by
  apply ext_coord; intro j; simp only [coord_qmap, bas, coord_ofCoord, Pi.single_apply]
  split_ifs <;> simp
theorem gram_map (f : R →+* S) (a b : R) (i : Fin 4) : gram (f a) (f b) i = f (gram a b i) := by
  fin_cases i <;> simp [gram, map_ofNat]

@[simp] theorem sl1_val_map (f : R →+* S) (x : SL1 a b) : (SL1.map f x).val = qmap f x.val := rfl

end Ring

section Field

variable {F : Type} [Field F] {a b : F}

/-- The inverse of a quaternion of nonzero norm. -/
def qinv (x : Q F a b) : Q F a b := (nrd x)⁻¹ • star x

theorem mul_qinv {x : Q F a b} (h : nrd x ≠ 0) : x * qinv x = 1 := by
  rw [qinv, mul_smul_comm, mul_star_self, sc_smul, inv_mul_cancel₀ h, sc_one]
theorem qinv_mul {x : Q F a b} (h : nrd x ≠ 0) : qinv x * x = 1 := by
  rw [qinv, smul_mul_assoc, star_mul_self', sc_smul, inv_mul_cancel₀ h, sc_one]
@[simp] theorem nrd_qinv (x : Q F a b) : nrd (qinv x) = (nrd x)⁻¹ := by
  rw [qinv, nrd_smul, nrd_star]
  by_cases h : nrd x = 0
  · simp [h]
  · field_simp

theorem isUnit_iff_nrd {x : Q F a b} : IsUnit x ↔ nrd x ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h
    have := congrArg nrd u.mul_inv
    rw [nrd_mul, h, zero_mul, nrd_one] at this
    exact zero_ne_one this
  · intro h; exact ⟨⟨x, qinv x, mul_qinv h, qinv_mul h⟩, rfl⟩

/-- A unit from an element of nonzero norm. -/
def mkUnit (x : Q F a b) (h : nrd x ≠ 0) : (Q F a b)ˣ := ⟨x, qinv x, mul_qinv h, qinv_mul h⟩

theorem gram_ne_zero [CharZero F] (ha : a ≠ 0) (hb : b ≠ 0) (i : Fin 4) : gram a b i ≠ 0 := by
  fin_cases i <;> simp [gram, ha, hb]

end Field

end GapTheory.QF.Algebra
