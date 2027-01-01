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

public import TernaryKernel.Witness.Inv

/-! # The frame spanned by two vectors and their hermitian cross product -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open OrbitLib Matrix

variable {R : Type*} [CommRing R]

/-- The matrix with columns `u`, `v`, `w`. -/
def cols (u v w : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![u 0, v 0, w 0; u 1, v 1, w 1; u 2, v 2, w 2]

theorem mul_cols (g : Matrix (Fin 3) (Fin 3) R) (u v w : Fin 3 → R) :
    g * cols u v w = cols (g *ᵥ u) (g *ᵥ v) (g *ᵥ w) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem cols_mulVec (u v w c : Fin 3 → R) : cols u v w *ᵥ c = c 0 • u + c 1 • v + c 2 • w := by
  ext i; fin_cases i <;> simp [cols, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

variable (F : Form R)

/-- The Gram matrix of the columns of `A`. -/
def gm (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R := Aᵀ * F.J * A.map F.τ

/-- The hermitian cross product. -/
def crs (u v : Fin 3 → R) : Fin 3 → R :=
  ![F.b₁ * F.b₂ * F.τ (u 1 * v 2 - u 2 * v 1), F.b₂ * F.τ (u 2 * v 0 - u 0 * v 2),
    F.b₁ * F.τ (u 0 * v 1 - u 1 * v 0)]

/-- The frame `(u, v, crs u v)`. -/
def frm (u v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R := cols u v (crs F u v)

/-- The Gram determinant of `u`, `v`. -/
def gd (u v : Fin 3 → R) : R := F.h u u * F.h v v - F.h u v * F.h v u

theorem h_crs (t u v : Fin 3 → R) : F.h t (crs F u v) = F.b₁ * F.b₂ * (cols u v t).det := by
  simp [Form.h, crs, cols, det_fin_three]; ring

theorem τ_h (u v : Fin 3 → R) : F.τ (F.h u v) = F.h v u := by simp [Form.h]; ring

theorem det_frm (u v : Fin 3 → R) : (frm F u v).det = gd F u v := by
  simp [frm, cols, crs, gd, Form.h, det_fin_three]; ring

theorem gm_frm (u v : Fin 3 → R) : gm F (frm F u v) =
    !![F.h u u, F.h u v, 0; F.h v u, F.h v v, 0; 0, 0, F.b₁ * F.b₂ * gd F u v] := by
  ext i j
  rw [gm, Form.gram_apply]
  fin_cases i <;> fin_cases j <;> simp [frm, cols, crs, gd, Form.h] <;> ring

/-- If `u`, `v` are dependent, `v` is determined by `h v u`. -/
theorem dep_eq {u v : Fin 3 → R} (h0 : u 1 * v 2 - u 2 * v 1 = 0)
    (h1 : u 2 * v 0 - u 0 * v 2 = 0) (h2 : u 0 * v 1 - u 1 * v 0 = 0) (i : Fin 3) :
    F.h u u * v i = F.h v u * u i := by
  simp only [Form.h]
  fin_cases i <;> simp
  · linear_combination F.b₂ * F.τ (u 2) * h1 - F.b₁ * F.τ (u 1) * h2
  · linear_combination F.τ (u 0) * h2 - F.b₂ * F.τ (u 2) * h0
  · linear_combination F.b₁ * F.τ (u 1) * h0 - F.τ (u 0) * h1

theorem gd_eq (u v : Fin 3 → R) : gd F u v = F.b₁ * F.b₂ * F.nm (u 1 * v 2 - u 2 * v 1) +
    F.b₂ * F.nm (u 2 * v 0 - u 0 * v 2) + F.b₁ * F.nm (u 0 * v 1 - u 1 * v 0) := by
  simp [gd, Form.h, Form.nm]; ring

variable {F}

theorem gm_mul (g A : Matrix (Fin 3) (Fin 3) R) : gm F (g * A) = Aᵀ * gm F g * A.map F.τ := by
  simp only [gm, transpose_mul, Matrix.map_mul, mul_assoc]

theorem gm_mul_left {g : Matrix (Fin 3) (Fin 3) R} (hg : F.Iso g) (A : Matrix (Fin 3) (Fin 3) R) :
    gm F (g * A) = gm F A := by
  rw [gm_mul, show gm F g = F.J from hg, gm]

/-- Equivariance of the hermitian cross product. -/
theorem crs_mulVec (hreg : ∀ x y : R, F.b₁ * F.b₂ * x = F.b₁ * F.b₂ * y → x = y)
    {g k : Matrix (Fin 3) (Fin 3) R} (hg : F.InSU g) (hk : g * k = 1) (u v : Fin 3 → R) :
    g *ᵥ crs F u v = crs F (g *ᵥ u) (g *ᵥ v) := by
  have key : ∀ t, F.h t (g *ᵥ crs F u v) = F.h t (crs F (g *ᵥ u) (g *ᵥ v)) := fun t ↦ by
    obtain ⟨s, rfl⟩ : ∃ s, g *ᵥ s = t := ⟨k *ᵥ t, by rw [mulVec_mulVec, hk, one_mulVec]⟩
    rw [hg.2.h_mulVec, h_crs, h_crs, ← mul_cols, det_mul, hg.1, one_mul]
  have e0 := key ![1, 0, 0]
  have e1 := key ![0, 1, 0]
  have e2 := key ![0, 0, 1]
  simp only [Form.h] at e0 e1 e2
  simp at e0 e1 e2
  have inj : ∀ {a b : R}, F.τ a = F.τ b → a = b := fun {a b} h ↦ by rw [← F.τ_τ a, h, F.τ_τ]
  have f1 := inj (a := (g *ᵥ crs F u v) 1) (b := crs F (g *ᵥ u) (g *ᵥ v) 1)
    (hreg _ _ (by linear_combination F.b₂ * e1))
  have f2 := inj (a := (g *ᵥ crs F u v) 2) (b := crs F (g *ᵥ u) (g *ᵥ v) 2)
    (hreg _ _ (by linear_combination F.b₁ * e2))
  ext i; fin_cases i
  exacts [inj e0, f1, f2]

theorem frm_mul {g k : Matrix (Fin 3) (Fin 3) R}
    (hreg : ∀ x y : R, F.b₁ * F.b₂ * x = F.b₁ * F.b₂ * y → x = y)
    (hg : F.InSU g) (hk : g * k = 1) (u v : Fin 3 → R) :
    g * frm F u v = frm F (g *ᵥ u) (g *ᵥ v) := by
  rw [frm, mul_cols, crs_mulVec hreg hg hk, frm]

/-- Two frames with the same Gram matrix and the same invertible determinant differ by an
element of `SU`. -/
theorem inSU_of_frm {U V W : Matrix (Fin 3) (Fin 3) R} (hW : IsUnit W.det) (hU : U * W = V)
    (hd : V.det = W.det) (hg : gm F V = gm F W) : F.InSU U := by
  subst hU
  refine ⟨hW.mul_right_cancel (by rw [one_mul, ← det_mul, hd]), ?_⟩
  rw [gm_mul] at hg
  have hW' : IsUnit (W.map F.τ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hW.map _
  have hT : IsUnit Wᵀ.det := by rwa [det_transpose]
  exact ((isUnit_iff_isUnit_det _).2 hT).mul_left_cancel
    (((isUnit_iff_isUnit_det _).2 hW').mul_right_cancel hg)

end ShellLib
