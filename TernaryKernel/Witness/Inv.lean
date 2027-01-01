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

public import Mathlib

/-!
# Invariants of Section 2 for the diagonal form `⟨1, b₁, b₂⟩`

Everything is stated over a commutative ring `R` with an involution `τ`, so that it applies
both over `K` and over `ℚ_v ⊗ K`. The form is `h(x, y) = xᵀ J τ(y)`, `J = diag(1, b₁, b₂)`.

For a vector `u = (z, a, b)` of norm 1 with `n = 1 - z τ(z)` invertible, `B = frame a b` has
columns `e₀`, `w = (0, a, b)` and `w⊥`. In this basis `t` and `s` have a fixed shape.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace OrbitLib

open Matrix

/-- A diagonal ternary hermitian form `⟨1, b₁, b₂⟩` over a ring with involution. -/
structure Form (R : Type*) [CommRing R] where
  τ : R →+* R
  τ_τ : ∀ x, τ (τ x) = x
  b₁ : R
  b₂ : R
  τ_b₁ : τ b₁ = b₁
  τ_b₂ : τ b₂ = b₂

/-- The half-turn `c`. -/
def half {R : Type*} [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-- A block matrix `diag(1, X)`. -/
def blk {R : Type*} [CommRing R] (p q r s : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, p, q; 0, r, s]

/-- A block matrix `diag(X, e)`. -/
def top {R : Type*} [CommRing R] (p q r s e : R) : Matrix (Fin 3) (Fin 3) R :=
  !![p, q, 0; r, s, 0; 0, 0, e]

/-- The first column `g e₀`. -/
def col {R : Type*} (g : Matrix (Fin 3) (Fin 3) R) : Fin 3 → R := fun i => g i 0

section Basic

variable {R : Type*} [CommRing R]

theorem det_blk (p q r s : R) : (blk p q r s).det = p * s - q * r := by
  rw [det_fin_three]; simp [blk]

theorem det_top (p q r s e : R) : (top p q r s e).det = (p * s - q * r) * e := by
  rw [det_fin_three]; simp [top]; ring

theorem det_half : (half : Matrix (Fin 3) (Fin 3) R).det = 1 := by
  rw [det_fin_three]; simp [half]

theorem half_mul_half : (half : Matrix (Fin 3) (Fin 3) R) * half = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [half, Matrix.mul_apply, Fin.sum_univ_three]

theorem blk_mul_blk (p q r s p' q' r' s' : R) :
    blk p q r s * blk p' q' r' s' =
      blk (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk, Matrix.mul_apply, Fin.sum_univ_three]

theorem top_mul_top (p q r s e p' q' r' s' e' : R) :
    top p q r s e * top p' q' r' s' e' =
      top (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') (e * e') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [top, Matrix.mul_apply, Fin.sum_univ_three]

theorem top_one : top (1 : R) 0 0 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [top]

theorem blk_one : blk (1 : R) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk]

theorem half_eq_top : (half : Matrix (Fin 3) (Fin 3) R) = top 1 0 0 (-1) (-1) := rfl

theorem half_comm_blk (p q r s : R) : half * blk p q r s = blk p q r s * half := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [half, blk, Matrix.mul_apply, Fin.sum_univ_three]

theorem col_mul (x g : Matrix (Fin 3) (Fin 3) R) : col (x * g) = x *ᵥ col g := by
  ext i; simp [col, Matrix.mul_apply, mulVec, dotProduct]

theorem col_mul_blk (g : Matrix (Fin 3) (Fin 3) R) (p q r s : R) :
    col (g * blk p q r s) = col g := by
  ext i; simp [col, blk, Matrix.mul_apply, Fin.sum_univ_three]

theorem blk_mulVec (p q r s : R) (u : Fin 3 → R) :
    blk p q r s *ᵥ u = ![u 0, p * u 1 + q * u 2, r * u 1 + s * u 2] := by
  ext i; fin_cases i <;> simp [blk, mulVec, dotProduct, Fin.sum_univ_three]

theorem eq_of_mul_eq {B X Y : Matrix (Fin 3) (Fin 3) R} (hB : IsUnit B.det)
    (h : X * B = Y * B) : X = Y :=
  ((isUnit_iff_isUnit_det B).2 hB).mul_right_cancel h

theorem det_of_conj {B X Y : Matrix (Fin 3) (Fin 3) R} (hB : IsUnit B.det)
    (h : X * B = B * Y) : X.det = Y.det := by
  have := congrArg det h
  rw [det_mul, det_mul, mul_comm] at this
  exact hB.mul_left_cancel this

end Basic

namespace Form

variable {R : Type*} [CommRing R] (F : Form R)

attribute [simp] τ_τ τ_b₁ τ_b₂

/-- The Gram matrix. -/
def J : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, F.b₁, 0; 0, 0, F.b₂]

theorem J_eq : F.J = diagonal ![1, F.b₁, F.b₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J]

/-- The norm `x τ(x)`. -/
def nm (x : R) : R := x * F.τ x

@[simp] theorem τ_nm (x : R) : F.τ (F.nm x) = F.nm x := by simp [nm, mul_comm]

/-- `g` preserves the form. -/
def Iso (g : Matrix (Fin 3) (Fin 3) R) : Prop := gᵀ * F.J * g.map F.τ = F.J

/-- `g` lies in `SU`. -/
def InSU (g : Matrix (Fin 3) (Fin 3) R) : Prop := g.det = 1 ∧ F.Iso g

/-- The hermitian form. -/
def h (x y : Fin 3 → R) : R :=
  x 0 * F.τ (y 0) + F.b₁ * (x 1 * F.τ (y 1)) + F.b₂ * (x 2 * F.τ (y 2))

/-- The form on `P = ⟨e₁, e₂⟩`. -/
def n2 (a b : R) : R := F.b₁ * F.nm a + F.b₂ * F.nm b

@[simp] theorem τ_n2 (a b : R) : F.τ (F.n2 a b) = F.n2 a b := by simp [n2]

theorem h_eq (x y : Fin 3 → R) : F.h x y = x ⬝ᵥ (F.J *ᵥ fun i => F.τ (y i)) := by
  simp [h, J, dotProduct, mulVec, Fin.sum_univ_three]; ring

theorem h_self (u : Fin 3 → R) : F.h u u = F.nm (u 0) + F.n2 (u 1) (u 2) := by
  simp [h, nm, n2]; ring

/-! ### Isometries -/

variable {F}

theorem gram_apply (g : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    (gᵀ * F.J * g.map F.τ) i j = F.h (fun k => g k i) (fun k => g k j) := by
  simp [J, h, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem Iso.entry {g : Matrix (Fin 3) (Fin 3) R} (hg : F.Iso g) (i j : Fin 3) :
    F.h (fun k => g k i) (fun k => g k j) = F.J i j := by
  rw [← gram_apply, hg]

theorem iso_of_entry {g : Matrix (Fin 3) (Fin 3) R}
    (H : ∀ i j, F.h (fun k => g k i) (fun k => g k j) = F.J i j) : F.Iso g := by
  ext i j; rw [gram_apply, H]

theorem Iso.h_mulVec {g : Matrix (Fin 3) (Fin 3) R} (hg : F.Iso g) (x y : Fin 3 → R) :
    F.h (g *ᵥ x) (g *ᵥ y) = F.h x y := by
  rw [h_eq, h_eq]
  have : (fun i => F.τ ((g *ᵥ y) i)) = g.map F.τ *ᵥ fun i => F.τ (y i) := by
    ext i; exact RingHom.map_mulVec F.τ g y i
  rw [this, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hg]

theorem Iso.col_norm {g : Matrix (Fin 3) (Fin 3) R} (hg : F.Iso g) :
    F.n2 (g 1 0) (g 2 0) = 1 - F.nm (g 0 0) := by
  have := hg.entry 0 0
  rw [h_self] at this
  simp [J] at this
  linear_combination this

theorem Iso.mul {g k : Matrix (Fin 3) (Fin 3) R} (hg : F.Iso g) (hk : F.Iso k) :
    F.Iso (g * k) := by
  unfold Iso
  rw [transpose_mul, Matrix.map_mul]
  calc kᵀ * gᵀ * F.J * (g.map F.τ * k.map F.τ) = kᵀ * (gᵀ * F.J * g.map F.τ) * k.map F.τ := by
        simp only [mul_assoc]
    _ = F.J := by rw [hg, hk]

theorem InSU.mul {g k : Matrix (Fin 3) (Fin 3) R} (hg : F.InSU g) (hk : F.InSU k) :
    F.InSU (g * k) := ⟨by rw [det_mul, hg.1, hk.1, one_mul], hg.2.mul hk.2⟩

theorem InSU.of_mul_left {g k : Matrix (Fin 3) (Fin 3) R} (hg : F.InSU g)
    (hk : F.InSU (g * k)) : F.InSU k := by
  refine ⟨by simpa [hg.1] using hk.1, ?_⟩
  have := hk.2
  unfold Iso at this ⊢
  rw [transpose_mul, Matrix.map_mul] at this
  calc kᵀ * F.J * k.map F.τ = kᵀ * (gᵀ * F.J * g.map F.τ) * k.map F.τ := by rw [hg.2]
    _ = kᵀ * gᵀ * F.J * (g.map F.τ * k.map F.τ) := by simp only [mul_assoc]
    _ = F.J := this

theorem inSU_half : F.InSU half := by
  refine ⟨det_half, iso_of_entry fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [half, J, h]

/-- The first row of the inverse. -/
theorem Iso.inv_row {g k : Matrix (Fin 3) (Fin 3) R} (hg : F.Iso g) (hk : g * k = 1) :
    k 0 0 = F.τ (g 0 0) ∧ k 0 1 = F.b₁ * F.τ (g 1 0) ∧ k 0 2 = F.b₂ * F.τ (g 2 0) := by
  have e : gᵀ * F.J = F.J * k.map F.τ := by
    calc gᵀ * F.J = gᵀ * F.J * (g * k).map F.τ := by rw [hk]; simp
      _ = F.J * k.map F.τ := by rw [Matrix.map_mul, ← mul_assoc, hg]
  have e0 := congrFun (congrFun e 0) 0
  have e1 := congrFun (congrFun e 0) 1
  have e2 := congrFun (congrFun e 0) 2
  simp [J, Matrix.mul_apply, Fin.sum_univ_three] at e0 e1 e2
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, τ_τ]
  · rw [← F.τ_τ (k 0 1), ← e1]; simp [mul_comm]
  · rw [← F.τ_τ (k 0 2), ← e2]; simp [mul_comm]

/-! ### The group `H` -/

/-- `x` lies in `H = SU(P)`. -/
def IsH (F : Form R) (x : Matrix (Fin 3) (Fin 3) R) : Prop :=
  F.InSU x ∧ x 0 0 = 1 ∧ x 1 0 = 0 ∧ x 2 0 = 0

theorem IsH.eq_blk {x : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) :
    x = blk (x 1 1) (x 1 2) (x 2 1) (x 2 2) := by
  obtain ⟨⟨-, hi⟩, h0, h1, h2⟩ := hx
  have e1 := hi.entry 1 0
  have e2 := hi.entry 2 0
  simp [h, J, h0, h1, h2] at e1 e2
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk, h0, h1, h2, e1, e2]

theorem inH_blk {p q r s : R} (hx : F.InSU (blk p q r s)) : F.IsH (blk p q r s) :=
  ⟨hx, rfl, rfl, rfl⟩

theorem IsH.comm_half {x : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) : half * x = x * half := by
  rw [hx.eq_blk]; exact half_comm_blk _ _ _ _

theorem IsH.col_mul {x : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x)
    (g : Matrix (Fin 3) (Fin 3) R) : col (g * x) = col g := by
  rw [hx.eq_blk]; exact col_mul_blk _ _ _ _ _

theorem IsH.mulVec_zero {x : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) (u : Fin 3 → R) :
    (x *ᵥ u) 0 = u 0 := by
  rw [hx.eq_blk, blk_mulVec]; rfl

/-- The shape of the elements of `H`. -/
theorem IsH.shape {x : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) :
    F.b₂ * x 2 2 = F.b₂ * F.τ (x 1 1) ∧ F.b₁ * x 1 2 = -(F.b₂ * F.τ (x 2 1)) ∧
      F.b₂ * x 2 1 = -(F.b₁ * F.τ (x 1 2)) ∧ F.b₁ * x 1 1 = F.b₁ * F.τ (x 2 2) := by
  have hd := hx.1.1
  have hi := hx.1.2
  rw [hx.eq_blk] at hd hi
  set p := x 1 1
  set q := x 1 2
  set r := x 2 1
  set s := x 2 2
  rw [det_blk] at hd
  have hinv : blk p q r s * blk s (-q) (-r) p = 1 := by
    rw [blk_mul_blk, ← blk_one]; congr 1 <;> first | ring1 | linear_combination hd
  have e : (blk p q r s)ᵀ * F.J = F.J * (blk s (-q) (-r) p).map F.τ := by
    calc (blk p q r s)ᵀ * F.J = (blk p q r s)ᵀ * F.J * (blk p q r s * blk s (-q) (-r) p).map F.τ := by
          rw [hinv]; simp
      _ = _ := by rw [Matrix.map_mul, ← mul_assoc, hi]
  have e11 := congrFun (congrFun e 1) 1
  have e12 := congrFun (congrFun e 1) 2
  have e21 := congrFun (congrFun e 2) 1
  have e22 := congrFun (congrFun e 2) 2
  simp [J, blk, Matrix.mul_apply, Fin.sum_univ_three] at e11 e12 e21 e22
  refine ⟨by linear_combination e22, by linear_combination e21, by linear_combination e12,
    by linear_combination e11⟩

variable (F)

/-- The element of `H` sending `(a, b)` to `(a', b')`, where `m = 1/n`. -/
def move (m a b a' b' : R) : Matrix (Fin 3) (Fin 3) R :=
  blk (m * (F.b₁ * (a' * F.τ a) + F.b₂ * (b * F.τ b')))
    (m * (F.b₂ * (a' * F.τ b - a * F.τ b')))
    (m * (F.b₁ * (b' * F.τ a - b * F.τ a')))
    (m * (F.b₁ * (a * F.τ a') + F.b₂ * (b' * F.τ b)))

/-- The basis `e₀, w, w⊥` for `w = (0, a, b)`. -/
def frame (a b : R) : Matrix (Fin 3) (Fin 3) R :=
  blk a (-(F.b₂ * F.τ b)) b (F.b₁ * F.τ a)

theorem det_frame (a b : R) : (F.frame a b).det = F.n2 a b := by
  rw [frame, det_blk, n2, nm, nm]; ring

theorem gram_frame (a b : R) :
    (F.frame a b)ᵀ * F.J * (F.frame a b).map F.τ =
      !![1, 0, 0; 0, F.n2 a b, 0; 0, 0, F.b₁ * F.b₂ * F.n2 a b] := by
  ext i j
  rw [gram_apply]
  fin_cases i <;> fin_cases j <;> simp [frame, blk, h, n2, nm] <;> ring

variable {F} {a b a' b' m : R}

theorem τ_inv (hm : m * F.n2 a b = 1) : F.τ m = m := by
  have := congrArg F.τ hm
  rw [map_mul, τ_n2, map_one] at this
  linear_combination m * this - F.τ m * hm

theorem isUnit_det_frame (hm : m * F.n2 a b = 1) : IsUnit (F.frame a b).det := by
  rw [det_frame]; exact IsUnit.of_mul_eq_one_right _ hm

theorem move_mul_frame (hm : m * F.n2 a b = 1) (a' b' : R) :
    F.move m a b a' b' * F.frame a b = F.frame a' b' := by
  unfold n2 nm at hm
  rw [move, frame, frame, blk_mul_blk]
  congr 1
  · linear_combination a' * hm
  · linear_combination (-(F.b₂ * F.τ b')) * hm
  · linear_combination b' * hm
  · linear_combination (F.b₁ * F.τ a') * hm

theorem iso_of_frame (hm : m * F.n2 a b = 1) {X Y : Matrix (Fin 3) (Fin 3) R}
    (hX : X * F.frame a b = F.frame a' b' * Y)
    (hY : Yᵀ * !![1, 0, 0; 0, F.n2 a' b', 0; 0, 0, F.b₁ * F.b₂ * F.n2 a' b'] * Y.map F.τ =
      !![1, 0, 0; 0, F.n2 a b, 0; 0, 0, F.b₁ * F.b₂ * F.n2 a b]) : F.Iso X := by
  have hB := isUnit_det_frame hm
  have hB' : IsUnit ((F.frame a b).map F.τ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hB.map _
  have key : (F.frame a b)ᵀ * (Xᵀ * F.J * X.map F.τ) * (F.frame a b).map F.τ =
      (F.frame a b)ᵀ * F.J * (F.frame a b).map F.τ := by
    rw [gram_frame, ← hY, ← gram_frame]
    calc (F.frame a b)ᵀ * (Xᵀ * F.J * X.map F.τ) * (F.frame a b).map F.τ
        = (X * F.frame a b)ᵀ * F.J * (X * F.frame a b).map F.τ := by
          simp only [transpose_mul, Matrix.map_mul, mul_assoc]
      _ = _ := by rw [hX]; simp only [transpose_mul, Matrix.map_mul, mul_assoc]
  have k1 := ((isUnit_iff_isUnit_det _).2 hB').mul_right_cancel key
  have hT : IsUnit (F.frame a b)ᵀ.det := by rwa [det_transpose]
  exact ((isUnit_iff_isUnit_det _).2 hT).mul_left_cancel k1

theorem inH_move (hm : m * F.n2 a b = 1) (he : F.n2 a' b' = F.n2 a b) :
    F.IsH (F.move m a b a' b') := by
  refine inH_blk ⟨?_, ?_⟩
  · have := congrArg det (move_mul_frame hm a' b')
    rw [det_mul, det_frame, det_frame, he] at this
    have hu := isUnit_det_frame hm
    rw [det_frame] at hu
    exact hu.mul_right_cancel (this.trans (one_mul _).symm)
  · refine iso_of_frame hm (a' := a') (b' := b') (Y := 1) ?_ ?_
    · rw [mul_one]; exact move_mul_frame hm a' b'
    · simp [he]

theorem frame_mulVec (F : Form R) (a b z : R) : F.frame a b *ᵥ ![z, 1, 0] = ![z, a, b] := by
  rw [frame, blk_mulVec]; simp

theorem move_mulVec (hm : m * F.n2 a b = 1) (a' b' z : R) :
    F.move m a b a' b' *ᵥ ![z, a, b] = ![z, a', b'] := by
  rw [← frame_mulVec F, mulVec_mulVec, move_mul_frame hm, frame_mulVec]

/-- An element of `H` is determined by the image of one vector of invertible norm. -/
theorem IsH.ext_frame {x : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) :
    x * F.frame a b = F.frame (x 1 1 * a + x 1 2 * b) (x 2 1 * a + x 2 2 * b) := by
  obtain ⟨e1, e2, e3, e4⟩ := hx.shape
  conv_lhs => rw [hx.eq_blk]
  rw [frame, frame, blk_mul_blk]
  have e5 := congrArg F.τ e1
  have e6 := congrArg F.τ e4
  simp only [map_mul, τ_τ, τ_b₁, τ_b₂] at e5 e6
  congr 1 <;> simp
  · linear_combination F.τ a * e2 + F.τ b * e5
  · linear_combination (-F.τ b) * e3 - F.τ a * e6

theorem IsH.unique {x y : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) (hy : F.IsH y)
    (hm : m * F.n2 a b = 1) {z : R} (h1 : (x *ᵥ ![z, a, b]) 1 = (y *ᵥ ![z, a, b]) 1)
    (h2 : (x *ᵥ ![z, a, b]) 2 = (y *ᵥ ![z, a, b]) 2) : x = y := by
  apply eq_of_mul_eq (isUnit_det_frame hm)
  rw [hx.ext_frame, hy.ext_frame]
  rw [hx.eq_blk, hy.eq_blk, blk_mulVec, blk_mulVec] at h1 h2
  simp at h1 h2
  rw [h1, h2]

theorem IsH.n2_mulVec {x : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) (u : Fin 3 → R) :
    F.n2 ((x *ᵥ u) 1) ((x *ᵥ u) 2) = F.n2 (u 1) (u 2) := by
  have := hx.1.2.h_mulVec u u
  rwa [h_self, h_self, hx.mulVec_zero, add_right_inj] at this

/-! ### `H × H` acts simply transitively on the fibres of `ζ` -/

omit [CommRing R] in
theorem vec_eta (u : Fin 3 → R) : ![u 0, u 1, u 2] = u := by
  ext i; fin_cases i <;> rfl

theorem exists_unique_pair {g g' : Matrix (Fin 3) (Fin 3) R} (hg : F.InSU g) (hg' : F.InSU g')
    (hz : g 0 0 = g' 0 0) (hm : m * (1 - F.nm (g 0 0)) = 1) :
    ∃! p : Matrix (Fin 3) (Fin 3) R × Matrix (Fin 3) (Fin 3) R,
      F.IsH p.1 ∧ F.IsH p.2 ∧ g' = p.1 * g * p.2 := by
  rw [← hg.2.col_norm] at hm
  have he : F.n2 (g' 1 0) (g' 2 0) = F.n2 (g 1 0) (g 2 0) := by
    rw [hg.2.col_norm, hg'.2.col_norm, hz]
  set x := F.move m (g 1 0) (g 2 0) (g' 1 0) (g' 2 0)
  have hx : F.IsH x := inH_move hm he
  have hc : x *ᵥ col g = col g' := by
    rw [← vec_eta (col g), ← vec_eta (col g')]
    simp only [col]
    rw [move_mulVec hm, hz]
  have hxg := hx.1.mul hg
  have hu : IsUnit (x * g).det := by rw [hxg.1]; exact isUnit_one
  have hy : x * g * ((x * g)⁻¹ * g') = g' := mul_nonsing_inv_cancel_left _ _ hu
  have hyS : F.InSU ((x * g)⁻¹ * g') := hxg.of_mul_left (by rwa [hy])
  have hyc : col ((x * g)⁻¹ * g') = ![1, 0, 0] := by
    rw [col_mul, ← hc, ← col_mul, ← col_mul, nonsing_inv_mul _ hu]
    ext i; fin_cases i <;> rfl
  have hyH : F.IsH ((x * g)⁻¹ * g') :=
    ⟨hyS, congrFun hyc 0, congrFun hyc 1, congrFun hyc 2⟩
  refine ⟨(x, _), ⟨hx, hyH, hy.symm⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hx', hy', e⟩
  simp only at hx' hy' e
  have hc' : x' *ᵥ col g = x *ᵥ col g := by rw [hc, e, hy'.col_mul, col_mul]
  have : x' = x := by
    rw [← vec_eta (col g)] at hc'
    exact hx'.unique hx hm (congrFun hc' 1) (congrFun hc' 2)
  subst this
  rw [((isUnit_iff_isUnit_det _).2 hu).mul_left_cancel (e.symm.trans hy.symm)]

/-! ### The commutator `t(g)` -/

variable (F)

/-- `t = (2 u h(·, u) - 1) c` for `u = (z, a, b)`. -/
def tOf (z a b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![2 * F.nm z - 1, -(2 * (F.b₁ * (z * F.τ a))), -(2 * (F.b₂ * (z * F.τ b)));
     2 * (a * F.τ z), 1 - 2 * (F.b₁ * F.nm a), -(2 * (F.b₂ * (a * F.τ b)));
     2 * (b * F.τ z), -(2 * (F.b₁ * (b * F.τ a))), 1 - 2 * (F.b₂ * F.nm b)]

/-- `s = d² + κ n (1 - pr)` for `w = (0, a, b)`. With `κ n = τ(d) - d²` this is `s_g(d)`. -/
def sOf (a b d κ : R) : Matrix (Fin 3) (Fin 3) R :=
  !![d ^ 2 + κ * F.n2 a b, 0, 0;
     0, d ^ 2 + κ * (F.b₁ * F.nm a), κ * (F.b₂ * (a * F.τ b));
     0, κ * (F.b₁ * (b * F.τ a)), d ^ 2 + κ * (F.b₂ * F.nm b)]

/-- An element of `SU` with first column `(z, a, b)`, where `m = 1/n`. -/
def lift (m z a b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![z, -(F.b₁ * F.τ a), -(F.b₂ * F.τ b);
     a, 1 + m * (F.τ z - 1) * (F.b₁ * F.nm a), m * (F.τ z - 1) * (F.b₂ * (a * F.τ b));
     b, m * (F.τ z - 1) * (F.b₁ * (b * F.τ a)), 1 + m * (F.τ z - 1) * (F.b₂ * F.nm b)]

variable {F} {z d κ : R}

/-- `g c g⁻¹ c` depends only on the first column of `g`. -/
theorem Iso.comm_eq {g k : Matrix (Fin 3) (Fin 3) R} (hg : F.Iso g) (hk : g * k = 1) :
    g * half * k * half = F.tOf (g 0 0) (g 1 0) (g 2 0) := by
  obtain ⟨e0, e1, e2⟩ := hg.inv_row hk
  have hh : half = (2 : R) • vecMulVec (![1, 0, 0] : Fin 3 → R) ![1, 0, 0] - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [half]; norm_num
  have : g * half * k = (2 : R) • vecMulVec (col g) (k 0) - 1 := by
    rw [hh, mul_sub, sub_mul, mul_one, hk, mul_smul_comm, smul_mul_assoc, mul_vecMulVec,
      vecMulVec_mul]
    ext i j
    simp [col, mulVec, vecMul, dotProduct, Fin.sum_univ_three, vecMulVec_apply]
  rw [this]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [half, tOf, col, nm, vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_three, e0, e1, e2] <;>
    ring

theorem tOf_mul_frame (hn : F.n2 a b = 1 - F.nm z) :
    F.tOf z a b * F.frame a b =
      F.frame a b * top (2 * F.nm z - 1) (-(2 * z * F.n2 a b)) (2 * F.τ z) (2 * F.nm z - 1) 1 := by
  rw [hn]
  unfold n2 nm at hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tOf, frame, blk, top, nm, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
    | ring1
    | linear_combination (-2 * z) * hn
    | linear_combination (-2 * a) * hn
    | linear_combination (-2 * b) * hn

theorem sOf_mul_frame (F : Form R) (a b d κ : R) :
    F.sOf a b d κ * F.frame a b =
      F.frame a b * top (d ^ 2 + κ * F.n2 a b) 0 0 (d ^ 2 + κ * F.n2 a b) (d ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sOf, frame, blk, top, nm, n2, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem lift_mul_frame (hm : m * F.n2 a b = 1) (z : R) :
    F.lift m z a b * F.frame a b = F.frame a b * top z (-F.n2 a b) 1 (F.τ z) 1 := by
  have H := hm
  unfold n2 nm at H
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lift, frame, blk, top, nm, n2, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
    | ring1
    | linear_combination (a * (F.τ z - 1)) * H
    | linear_combination (b * (F.τ z - 1)) * H

theorem col_lift (F : Form R) (m z a b : R) : col (F.lift m z a b) = ![z, a, b] := by
  ext i; fin_cases i <;> rfl

theorem inSU_of_top (hm : m * F.n2 a b = 1) {X : Matrix (Fin 3) (Fin 3) R} {p q r s e : R}
    (hX : X * F.frame a b = F.frame a b * top p q r s e) (hdet : (p * s - q * r) * e = 1)
    (h1 : p * F.τ p + F.n2 a b * (r * F.τ r) = 1) (h2 : p * F.τ q + F.n2 a b * (r * F.τ s) = 0)
    (h3 : q * F.τ p + F.n2 a b * (s * F.τ r) = 0)
    (h4 : q * F.τ q + F.n2 a b * (s * F.τ s) = F.n2 a b) (h5 : e * F.τ e = 1) : F.InSU X := by
  refine ⟨by rw [det_of_conj (isUnit_det_frame hm) hX, det_top, hdet], iso_of_frame hm hX ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [top, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination (F.b₁ * F.b₂ * F.n2 a b) * h5

theorem inSU_lift (hn : F.n2 a b = 1 - F.nm z) (hm : m * F.n2 a b = 1) :
    F.InSU (F.lift m z a b) := by
  refine inSU_of_top hm (lift_mul_frame hm z) ?_ ?_ ?_ ?_ ?_ (by simp) <;>
    simp only [hn, map_one, map_neg, map_sub, τ_nm, τ_τ] <;> unfold nm
  · ring
  · ring
  · ring
  · ring
  · ring

theorem inSU_sOf (hm : m * F.n2 a b = 1) (hd : d * F.τ d = 1)
    (hκ : κ * F.n2 a b = F.τ d - d ^ 2) : F.InSU (F.sOf a b d κ) := by
  have hX := sOf_mul_frame F a b d κ
  rw [hκ, add_sub_cancel] at hX
  refine inSU_of_top hm hX ?_ ?_ (by simp) (by simp) ?_ ?_ <;> try simp only [τ_τ, map_pow]
  · linear_combination (d * F.τ d + 1) * hd
  · linear_combination hd
  · linear_combination F.n2 a b * hd
  · linear_combination (d * F.τ d + 1) * hd

theorem sOf_comm_half (F : Form R) (a b d κ : R) : F.sOf a b d κ * half = half * F.sOf a b d κ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sOf, half, Matrix.mul_apply, Fin.sum_univ_three]

theorem sOf_comm_tOf (hn : F.n2 a b = 1 - F.nm z) (hm : m * F.n2 a b = 1) (d κ : R) :
    F.sOf a b d κ * F.tOf z a b = F.tOf z a b * F.sOf a b d κ := by
  apply eq_of_mul_eq (isUnit_det_frame hm)
  simp only [mul_assoc, tOf_mul_frame hn, sOf_mul_frame]
  simp only [← mul_assoc, tOf_mul_frame hn, sOf_mul_frame]
  simp only [mul_assoc, top_mul_top]
  congr 2 <;> ring

/-- `s` is multiplicative in `d`. -/
theorem sOf_mul_sOf (hm : m * F.n2 a b = 1) {d' κ' κ'' : R}
    (hκ : κ * F.n2 a b = F.τ d - d ^ 2) (hκ' : κ' * F.n2 a b = F.τ d' - d' ^ 2)
    (hκ'' : κ'' * F.n2 a b = F.τ (d * d') - (d * d') ^ 2) :
    F.sOf a b d κ * F.sOf a b d' κ' = F.sOf a b (d * d') κ'' := by
  apply eq_of_mul_eq (isUnit_det_frame hm)
  rw [mul_assoc, sOf_mul_frame, ← mul_assoc, sOf_mul_frame, mul_assoc, top_mul_top,
    sOf_mul_frame, hκ, hκ', hκ'']
  simp only [add_sub_cancel, map_mul]
  congr 2 <;> ring

theorem sOf_one (F : Form R) (a b : R) : F.sOf a b 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sOf]

/-! ### Equivariance -/

theorem IsH.tOf_mul {x : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) (hn : F.n2 a b = 1 - F.nm z)
    (hm : m * F.n2 a b = 1) :
    F.tOf z (x 1 1 * a + x 1 2 * b) (x 2 1 * a + x 2 2 * b) * x = x * F.tOf z a b := by
  have hn' := (hx.n2_mulVec ![z, a, b]).trans (by simpa using hn)
  rw [hx.eq_blk, blk_mulVec] at hn'
  simp at hn'
  apply eq_of_mul_eq (isUnit_det_frame hm)
  rw [mul_assoc, hx.ext_frame, tOf_mul_frame hn', mul_assoc x, tOf_mul_frame hn, ← mul_assoc,
    hx.ext_frame, hn, hn']

theorem IsH.sOf_mul {x : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) (hm : m * F.n2 a b = 1)
    (d κ : R) :
    F.sOf (x 1 1 * a + x 1 2 * b) (x 2 1 * a + x 2 2 * b) d κ * x = x * F.sOf a b d κ := by
  have hn' : F.n2 (x 1 1 * a + x 1 2 * b) (x 2 1 * a + x 2 2 * b) = F.n2 a b := by
    have := hx.n2_mulVec ![0, a, b]
    rw [hx.eq_blk, blk_mulVec] at this
    simpa using this
  apply eq_of_mul_eq (isUnit_det_frame hm)
  rw [mul_assoc, hx.ext_frame, sOf_mul_frame, mul_assoc x, sOf_mul_frame, ← mul_assoc,
    hx.ext_frame, hn']

/-- `t(x g y) x = x t(g)`. -/
theorem tOf_pair {x g y : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) (hg : F.Iso g)
    (hy : F.IsH y) (hm : m * (1 - F.nm (g 0 0)) = 1) :
    F.tOf ((x * g * y) 0 0) ((x * g * y) 1 0) ((x * g * y) 2 0) * x =
      x * F.tOf (g 0 0) (g 1 0) (g 2 0) := by
  have hc : col (x * g * y) = x *ᵥ col g := by rw [hy.col_mul, col_mul]
  have e : ∀ i, (x * g * y) i 0 = (x *ᵥ col g) i := congrFun hc
  rw [e, e, e, hx.mulVec_zero]
  have e1 : (x *ᵥ col g) 1 = x 1 1 * g 1 0 + x 1 2 * g 2 0 := by
    conv_lhs => rw [hx.eq_blk, blk_mulVec]
    rfl
  have e2 : (x *ᵥ col g) 2 = x 2 1 * g 1 0 + x 2 2 * g 2 0 := by
    conv_lhs => rw [hx.eq_blk, blk_mulVec]
    rfl
  rw [e1, e2]
  exact hx.tOf_mul hg.col_norm (by rwa [hg.col_norm])

/-- `s_{x g y}(d) x = x s_g(d)`. -/
theorem sOf_pair {x g y : Matrix (Fin 3) (Fin 3) R} (hx : F.IsH x) (hg : F.Iso g)
    (hy : F.IsH y) (hm : m * (1 - F.nm (g 0 0)) = 1) (d κ : R) :
    F.sOf ((x * g * y) 1 0) ((x * g * y) 2 0) d κ * x = x * F.sOf (g 1 0) (g 2 0) d κ := by
  have hc : col (x * g * y) = x *ᵥ col g := by rw [hy.col_mul, col_mul]
  have e : ∀ i, (x * g * y) i 0 = (x *ᵥ col g) i := congrFun hc
  have e1 : (x *ᵥ col g) 1 = x 1 1 * g 1 0 + x 1 2 * g 2 0 := by
    conv_lhs => rw [hx.eq_blk, blk_mulVec]
    rfl
  have e2 : (x *ᵥ col g) 2 = x 2 1 * g 1 0 + x 2 2 * g 2 0 := by
    conv_lhs => rw [hx.eq_blk, blk_mulVec]
    rfl
  rw [e, e, e1, e2]
  exact hx.sOf_mul (by rwa [hg.col_norm]) d κ

end Form

end OrbitLib
