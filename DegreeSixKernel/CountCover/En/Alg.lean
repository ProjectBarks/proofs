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
/-! # The cubic algebra in coordinates -/

set_option autoImplicit false
namespace CountCover.En

open Matrix

/-- `3 × 3` matrices. -/
abbrev Mat3 (R : Type*) := Matrix (Fin 3) (Fin 3) R

/-- Coordinate vectors. -/
abbrev Vec3 (R : Type*) := Fin 3 → R

/-- The value of a quadratic form. -/
def qf {R : Type*} [CommRing R] (A : Mat3 R) (v : Vec3 R) : R := v ⬝ᵥ A *ᵥ v

theorem qf_congr {R : Type*} [CommRing R] (A E : Mat3 R) (v : Vec3 R) :
    qf (Eᵀ * A * E) v = qf A (E *ᵥ v) := by
  rw [qf, qf, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Change of coefficients of a vector. -/
def vmap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Vec3 R) : Vec3 S :=
  fun i => φ (x i)

/-- Change of coefficients of a matrix. -/
def mmap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat3 R) : Mat3 S :=
  A.map φ

@[simp] theorem vmap_apply {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Vec3 R)
    (i : Fin 3) : vmap φ x i = φ (x i) := rfl

@[simp] theorem mmap_apply {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat3 R)
    (i j : Fin 3) : mmap φ A i j = φ (A i j) := rfl

theorem mmap_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A B : Mat3 R) :
    mmap φ (A * B) = mmap φ A * mmap φ B := Matrix.map_mul

theorem mmap_transpose {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat3 R) :
    mmap φ Aᵀ = (mmap φ A)ᵀ := rfl

theorem mmap_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mmap φ (1 : Mat3 R) = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)

theorem det_mmap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat3 R) :
    (mmap φ A).det = φ A.det := (φ.map_det A).symm

theorem adjugate_mmap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat3 R) :
    (mmap φ A).adjugate = mmap φ A.adjugate := (φ.map_adjugate A).symm

theorem vmap_mulVec {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat3 R)
    (v : Vec3 R) : vmap φ (A *ᵥ v) = mmap φ A *ᵥ vmap φ v := funext fun i => φ.map_mulVec A v i

theorem qf_mmap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat3 R)
    (v : Vec3 R) : qf (mmap φ A) (vmap φ v) = φ (qf A v) := by
  rw [qf, qf, ← vmap_mulVec]; exact (φ.map_dotProduct v _).symm

/-- Coefficients of `z³ + a z² + b z + c`. -/
@[ext] structure Cb (R : Type*) where
  a : R
  b : R
  c : R

namespace Cb

variable {R S : Type*} [CommRing R] [CommRing S] (g : Cb R)

/-- Value of the cubic. -/
def ev (z : R) : R := z ^ 3 + g.a * z ^ 2 + g.b * z + g.c

/-- Change of coefficients. -/
def map (φ : R →+* S) : Cb S := ⟨φ g.a, φ g.b, φ g.c⟩

/-- Multiplication by `u`. -/
def comp : Mat3 R := !![0, 0, -g.c; 1, 0, -g.b; 0, 1, -g.a]

/-- Multiplication by `x`. -/
def mulM (x : Vec3 R) : Mat3 R :=
  !![x 0, -g.c * x 2, -g.c * (x 1 - g.a * x 2);
    x 1, x 0 - g.b * x 2, -g.c * x 2 - g.b * (x 1 - g.a * x 2);
    x 2, x 1 - g.a * x 2, x 0 - g.b * x 2 - g.a * (x 1 - g.a * x 2)]

/-- Product. -/
def mul (x y : Vec3 R) : Vec3 R := g.mulM x *ᵥ y

/-- The unit element. -/
def one : Vec3 R := ![1, 0, 0]

/-- The generator `u`. -/
def gen : Vec3 R := ![0, 1, 0]

/-- The norm. -/
def nrm (x : Vec3 R) : R :=
  x 0 ^ 3 - g.a * x 0 ^ 2 * x 1 + (g.a ^ 2 - 2 * g.b) * x 0 ^ 2 * x 2 + g.b * x 0 * x 1 ^ 2 +
    (3 * g.c - g.a * g.b) * x 0 * x 1 * x 2 + (g.b ^ 2 - 2 * g.a * g.c) * x 0 * x 2 ^ 2 -
    g.c * x 1 ^ 3 + g.a * g.c * x 1 ^ 2 * x 2 - g.b * g.c * x 1 * x 2 ^ 2 + g.c ^ 2 * x 2 ^ 3

/-- The adjugate: `x * adj x = nrm x`. -/
def adj (x : Vec3 R) : Vec3 R :=
  ![x 0 ^ 2 - g.a * x 0 * x 1 + (g.a ^ 2 - 2 * g.b) * x 0 * x 2 + g.b * x 1 ^ 2 +
      (g.c - g.a * g.b) * x 1 * x 2 + (g.b ^ 2 - g.a * g.c) * x 2 ^ 2,
    -x 0 * x 1 + g.a * x 1 ^ 2 - g.a ^ 2 * x 1 * x 2 + (g.a * g.b - g.c) * x 2 ^ 2,
    x 1 ^ 2 - x 0 * x 2 - g.a * x 1 * x 2 + g.b * x 2 ^ 2]

/-- Gram matrix of `lam (z z')`. -/
def lamM : Mat3 R := !![0, 0, 1; 0, 1, -g.a; 1, -g.a, g.a ^ 2 - g.b]

/-- Inverse of `lamM`. -/
def lamI : Mat3 R := !![g.b, g.a, 1; g.a, 1, 0; 1, 0, 0]

/-- Gram matrix of `-lam (s z z')`. -/
def gram (s : Vec3 R) : Mat3 R := -(g.lamM * g.mulM s)

theorem det_mulM (x : Vec3 R) : (g.mulM x).det = g.nrm x := by
  rw [det_fin_three]; simp [mulM, nrm]; ring

theorem mulM_one : g.mulM one = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mulM, one]

theorem mulM_gen : g.mulM gen = g.comp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mulM, gen, comp]

theorem mulM_mul (x y : Vec3 R) : g.mulM (g.mul x y) = g.mulM x * g.mulM y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mul, mulM, mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem mul_comm (x y : Vec3 R) : g.mul x y = g.mul y x := by
  ext i; fin_cases i <;> simp [mul, mulM, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem mul_adj (x : Vec3 R) : g.mul x (g.adj x) = ![g.nrm x, 0, 0] := by
  ext i; fin_cases i <;> simp [mul, adj, nrm, mulM, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem mulM_adj (x : Vec3 R) : g.mulM (g.adj x) = (g.mulM x).adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj, mulM, adjugate_fin_three] <;> ring

theorem lamM_mul_lamI : g.lamM * g.lamI = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lamM, lamI, mul_apply, Fin.sum_univ_three] <;> ring

theorem lamI_mul_lamM : g.lamI * g.lamM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lamM, lamI, mul_apply, Fin.sum_univ_three] <;> ring

theorem det_lamM : g.lamM.det = -1 := by
  rw [det_fin_three]; simp [lamM]

theorem det_gram (s : Vec3 R) : (g.gram s).det = g.nrm s := by
  rw [gram, det_neg, det_mul, det_lamM, det_mulM]; simp; ring

theorem gram_transpose (s : Vec3 R) : (g.gram s)ᵀ = g.gram s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gram, lamM, mulM, mul_apply, Fin.sum_univ_three] <;> ring

@[simp] theorem map_a (φ : R →+* S) : (g.map φ).a = φ g.a := rfl
@[simp] theorem map_b (φ : R →+* S) : (g.map φ).b = φ g.b := rfl
@[simp] theorem map_c (φ : R →+* S) : (g.map φ).c = φ g.c := rfl

theorem mul_zero_apply (x y : Vec3 R) :
    g.mul x y 0 = x 0 * y 0 - g.c * x 2 * y 1 - g.c * (x 1 - g.a * x 2) * y 2 := by
  simp [mul, mulM, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem mul_one_apply (x y : Vec3 R) :
    g.mul x y 1 = x 1 * y 0 + (x 0 - g.b * x 2) * y 1 +
      (-g.c * x 2 - g.b * (x 1 - g.a * x 2)) * y 2 := by
  simp [mul, mulM, mulVec, dotProduct, Fin.sum_univ_three]

theorem mul_two_apply (x y : Vec3 R) :
    g.mul x y 2 = x 2 * y 0 + (x 1 - g.a * x 2) * y 1 +
      (x 0 - g.b * x 2 - g.a * (x 1 - g.a * x 2)) * y 2 := by
  simp [mul, mulM, mulVec, dotProduct, Fin.sum_univ_three]

theorem mul_assoc (x y z : Vec3 R) : g.mul (g.mul x y) z = g.mul x (g.mul y z) := by
  change g.mulM (g.mul x y) *ᵥ z = g.mulM x *ᵥ (g.mulM y *ᵥ z)
  rw [mulM_mul, mulVec_mulVec]

theorem mul_left_comm (x y z : Vec3 R) : g.mul x (g.mul y z) = g.mul y (g.mul x z) := by
  rw [← mul_assoc, g.mul_comm x y, mul_assoc]

@[simp] theorem one_mul (x : Vec3 R) : g.mul one x = x := by
  rw [mul, mulM_one, one_mulVec]

@[simp] theorem mul_one (x : Vec3 R) : g.mul x one = x := by rw [mul_comm, one_mul]

theorem nrm_mul (x y : Vec3 R) : g.nrm (g.mul x y) = g.nrm x * g.nrm y := by
  rw [← det_mulM, mulM_mul, det_mul, det_mulM, det_mulM]

@[simp] theorem nrm_one : g.nrm one = 1 := by rw [← det_mulM, mulM_one, det_one]

theorem nrm_smul (r : R) (x : Vec3 R) : g.nrm (r • x) = r ^ 3 * g.nrm x := by
  simp [nrm]; ring

theorem mulM_smul (r : R) (x : Vec3 R) : g.mulM (r • x) = r • g.mulM x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mulM] <;> ring

theorem mulM_add (x y : Vec3 R) : g.mulM (x + y) = g.mulM x + g.mulM y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mulM] <;> ring

theorem mulM_sub (x y : Vec3 R) : g.mulM (x - y) = g.mulM x - g.mulM y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mulM] <;> ring

theorem mul_smul_left (r : R) (x y : Vec3 R) : g.mul (r • x) y = r • g.mul x y := by
  rw [mul, mulM_smul, smul_mulVec]; rfl

theorem mul_smul_right (r : R) (x y : Vec3 R) : g.mul x (r • y) = r • g.mul x y :=
  mulVec_smul _ _ _

theorem mul_add_right (x y z : Vec3 R) : g.mul x (y + z) = g.mul x y + g.mul x z :=
  mulVec_add _ _ _

theorem mul_add_left (x y z : Vec3 R) : g.mul (x + y) z = g.mul x z + g.mul y z := by
  rw [mul, mulM_add, add_mulVec]; rfl

theorem mulM_injective : Function.Injective g.mulM := fun x y h => by
  rw [← g.mul_one x, ← g.mul_one y, mul, mul, h]

theorem adj_mul (x y : Vec3 R) : g.adj (g.mul x y) = g.mul (g.adj x) (g.adj y) := by
  apply g.mulM_injective
  rw [mulM_adj, mulM_mul, adjugate_mul_distrib, ← mulM_adj, ← mulM_adj, ← mulM_mul,
    g.mul_comm]

theorem nrm_adj (x : Vec3 R) : g.nrm (g.adj x) = g.nrm x ^ 2 := by
  rw [← det_mulM, mulM_adj, det_adjugate, det_mulM]; simp

theorem mul_adj' (x : Vec3 R) : g.mul x (g.adj x) = g.nrm x • one := by
  rw [mul_adj]; ext i; fin_cases i <;> simp [one]

theorem nrm_scalar (r : R) : g.nrm (r • one) = r ^ 3 := by rw [nrm_smul, nrm_one, _root_.mul_one]

theorem adj_mul_self {x : Vec3 R} (hx : g.nrm x = 1) : g.mul x (g.adj x) = one := by
  rw [mul_adj', hx, one_smul]

/-! ### Gram matrices -/

theorem gram_mul (x s : Vec3 R) : g.gram (g.mul x s) = g.gram s * g.mulM x := by
  rw [g.mul_comm, gram, gram, mulM_mul, neg_mul, Matrix.mul_assoc]

theorem gram_add (x y : Vec3 R) : g.gram (x + y) = g.gram x + g.gram y := by
  rw [gram, gram, gram, mulM_add, Matrix.mul_add, neg_add]

theorem gram_sub (x y : Vec3 R) : g.gram (x - y) = g.gram x - g.gram y := by
  rw [gram, gram, gram, mulM_sub, Matrix.mul_sub, neg_sub, neg_sub_neg]

theorem gram_smul (r : R) (x : Vec3 R) : g.gram (r • x) = r • g.gram x := by
  rw [gram, gram, mulM_smul, Matrix.mul_smul, smul_neg]

/-- `det (x A_s - B_s)`. -/
theorem det_pencil (r : R) (t s : Vec3 R) :
    (r • g.gram s - g.gram (g.mul t s)).det = g.nrm (r • one - t) * g.nrm s := by
  have : r • g.gram s = g.gram (g.mul (r • one) s) := by
    rw [mul_smul_left, one_mul, gram_smul]
  rw [this, ← gram_sub, det_gram, ← nrm_mul]
  congr 1
  rw [mul, mul, mul, mulM_sub, sub_mulVec]

theorem qf_gram (s v : Vec3 R) : qf (g.gram s) v = -(g.mul s (g.mul v v)) 2 := by
  simp [qf, gram, lamM, mul, mulM, mul_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem lamM_transpose : g.lamMᵀ = g.lamM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lamM]

theorem transpose_mulM_mul_lamM (w : Vec3 R) : (g.mulM w)ᵀ * g.lamM = g.lamM * g.mulM w := by
  have := g.gram_transpose w
  rw [gram, transpose_neg, neg_inj, transpose_mul, lamM_transpose] at this
  exact this

/-- Rescaling the identification by `w` multiplies `s` by `w²`. -/
theorem gram_congr (w s : Vec3 R) :
    (g.mulM w)ᵀ * g.gram s * g.mulM w = g.gram (g.mul (g.mul w w) s) := by
  have h := g.transpose_mulM_mul_lamM w
  rw [gram, gram, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
    Matrix.mul_assoc, ← mulM_mul, ← mulM_mul, mul_assoc, g.mul_comm s w]

theorem adjugate_gram (s : Vec3 R) :
    (g.gram s).adjugate = g.lamIᵀ * g.gram (g.adj s) * g.lamI := by
  have h : g.lamM.adjugate = -g.lamI := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamM, lamI, adjugate_fin_three] <;> ring
  have hI : g.lamIᵀ = g.lamI := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamI]
  have h3 : (-(g.lamM * g.mulM s)).adjugate = (g.lamM * g.mulM s).adjugate := by
    rw [← neg_one_smul R, adjugate_smul]; simp
  rw [gram, h3, adjugate_mul_distrib, h, ← mulM_adj, gram, hI]
  simp only [Matrix.mul_neg, Matrix.neg_mul]
  rw [← Matrix.mul_assoc, lamI_mul_lamM, Matrix.one_mul]

theorem qf_adjugate_gram (s v : Vec3 R) :
    qf (g.gram s).adjugate v = qf (g.gram (g.adj s)) (g.lamI *ᵥ v) := by
  rw [adjugate_gram, qf_congr]

/-- An element on which `lam` and `lam (u ·)` vanish is a scalar. -/
theorem eq_scalar {w : Vec3 R} (h2 : w 2 = 0) (h1 : g.mul gen w 2 = 0) : w = w 0 • one := by
  rw [mul_two_apply] at h1
  simp [gen, h2] at h1
  ext i; fin_cases i <;> simp [one, h1, h2]

/-! ### Change of coefficients -/

theorem mul_map (φ : R →+* S) (x y : Vec3 R) :
    (g.map φ).mul (vmap φ x) (vmap φ y) = vmap φ (g.mul x y) := by
  ext i; fin_cases i <;> simp [mul_zero_apply, mul_one_apply, mul_two_apply]

theorem nrm_map (φ : R →+* S) (x : Vec3 R) : (g.map φ).nrm (vmap φ x) = φ (g.nrm x) := by
  simp [nrm, map_ofNat]

theorem adj_map (φ : R →+* S) (x : Vec3 R) : (g.map φ).adj (vmap φ x) = vmap φ (g.adj x) := by
  ext i; fin_cases i <;> simp [adj, map_ofNat]

theorem mulM_map (φ : R →+* S) (x : Vec3 R) :
    (g.map φ).mulM (vmap φ x) = mmap φ (g.mulM x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mulM]

theorem gram_map (φ : R →+* S) (x : Vec3 R) :
    (g.map φ).gram (vmap φ x) = mmap φ (g.gram x) := by
  have : (g.map φ).lamM = mmap φ g.lamM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lamM]
  rw [gram, gram, this, mulM_map, ← mmap_mul]
  ext i j; simp

theorem one_map (φ : R →+* S) : vmap φ (one : Vec3 R) = one := by
  ext i; fin_cases i <;> simp [one]

theorem gen_map (φ : R →+* S) : vmap φ (gen : Vec3 R) = gen := by
  ext i; fin_cases i <;> simp [gen]

/-! ### Evaluation at a root -/

/-- The value `x₀ + x₁ r + x₂ r²`. -/
def val (r : R) (x : Vec3 R) : R := x 0 + x 1 * r + x 2 * r ^ 2

@[simp] theorem val_one (r : R) : val r (one : Vec3 R) = 1 := by simp [val, one]
@[simp] theorem val_gen (r : R) : val r (gen : Vec3 R) = r := by simp [val, gen]
theorem val_add (r : R) (x y : Vec3 R) : val r (x + y) = val r x + val r y := by
  simp [val]; ring
theorem val_sub (r : R) (x y : Vec3 R) : val r (x - y) = val r x - val r y := by
  simp [val]; ring
theorem val_smul (r k : R) (x : Vec3 R) : val r (k • x) = k * val r x := by
  simp [val]; ring
@[simp] theorem val_zero (r : R) : val r (0 : Vec3 R) = 0 := by simp [val]

theorem val_mul {r : R} (hr : g.ev r = 0) (x y : Vec3 R) :
    val r (g.mul x y) = val r x * val r y := by
  simp only [val, mul_zero_apply, mul_one_apply, mul_two_apply]
  unfold ev at hr
  linear_combination (-(x 1 * y 2 + x 2 * y 1 + x 2 * y 2 * (r - g.a))) * hr

theorem val_map (φ : R →+* S) (r : R) (x : Vec3 R) : val (φ r) (vmap φ x) = φ (val r x) := by
  simp [val]

theorem ev_map (φ : R →+* S) (r : R) : (g.map φ).ev (φ r) = φ (g.ev r) := by simp [ev]

end Cb

namespace Cb

variable {K : Type*} [Field K] (g : Cb K)

/-- `x` is a square in the algebra. -/
def Sq (x : Vec3 K) : Prop := ∃ w, g.mul w w = x

/-- The algebra has no zero divisors. -/
def Dom : Prop := ∀ x, g.nrm x = 0 → x = 0

variable {g}

theorem Sq.mul {x y : Vec3 K} (hx : g.Sq x) (hy : g.Sq y) : g.Sq (g.mul x y) := by
  obtain ⟨w, rfl⟩ := hx; obtain ⟨w', rfl⟩ := hy
  refine ⟨g.mul w w', ?_⟩
  rw [mul_assoc, g.mul_left_comm w', ← mul_assoc]

theorem Sq.adj {x : Vec3 K} (hx : g.Sq x) : g.Sq (g.adj x) := by
  obtain ⟨w, rfl⟩ := hx; exact ⟨g.adj w, (g.adj_mul w w).symm⟩

theorem adj_adj {x : Vec3 K} (hx : g.nrm x = 1) : g.adj (g.adj x) = x := by
  have h1 := g.adj_mul_self hx
  have h2 := g.adj_mul_self (x := g.adj x) (by rw [nrm_adj, hx, one_pow])
  calc g.adj (g.adj x) = g.mul (g.mul x (g.adj x)) (g.adj (g.adj x)) := by rw [h1, one_mul]
    _ = x := by rw [mul_assoc, h2, mul_one]

theorem Sq.of_adj {x : Vec3 K} (hx : g.nrm x = 1) (h : g.Sq (g.adj x)) : g.Sq x :=
  adj_adj hx ▸ h.adj

theorem sq_of_mul_sq (hd : g.Dom) {s v : Vec3 K} (hs : g.nrm s = 1) (hv : v ≠ 0)
    (h2 : g.mul s (g.mul v v) 2 = 0) (h1 : g.mul gen (g.mul s (g.mul v v)) 2 = 0) : g.Sq s := by
  have hk := g.eq_scalar h2 h1
  generalize g.mul s (g.mul v v) 0 = k at hk
  have hn : g.nrm v ≠ 0 := fun h => hv (hd v h)
  have hk3 : k ^ 3 = g.nrm v ^ 2 := by
    have := congrArg g.nrm hk
    rw [nrm_scalar, nrm_mul, nrm_mul, hs, _root_.one_mul] at this
    rw [← this]; ring
  refine ⟨(k ^ 2 / g.nrm v ^ 2) • g.adj v, ?_⟩
  rw [mul_smul_left, mul_smul_right, smul_smul]
  have : k ^ 2 / g.nrm v ^ 2 * (k ^ 2 / g.nrm v ^ 2) = k / g.nrm v ^ 2 := by
    field_simp; linear_combination k * hk3
  rw [this]
  have e : g.mul (g.mul s (g.mul v v)) (g.mul (g.adj v) (g.adj v)) = (g.nrm v ^ 2) • s := by
    rw [← adj_mul, mul_assoc, mul_adj', nrm_mul, mul_smul_right, mul_one, sq]
  rw [hk, mul_smul_left, one_mul] at e
  rw [div_eq_inv_mul, mul_smul, e, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_smul]

/-- A common zero of `gram s` and `gram (u s)` makes `s` a square. -/
theorem sq_of_common_zero (hd : g.Dom) {s v : Vec3 K} (hs : g.nrm s = 1) (hv : v ≠ 0)
    (hA : qf (g.gram s) v = 0) (hB : qf (g.gram (g.mul gen s)) v = 0) : g.Sq s := by
  rw [qf_gram, neg_eq_zero] at hA hB
  rw [mul_assoc] at hB
  exact sq_of_mul_sq hd hs hv hA hB
end Cb

end CountCover.En
end
