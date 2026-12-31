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

public import Fried.Full.Geo

/-! Right and left positive eigenvectors of `K(x)`. -/

@[expose] public section


namespace Fried.Full.Homology

open Finset

noncomputable section

variable (d : Datum)

/-- `∑ j, ∑ l, n i j l * x^(ε l) * v j`. -/
def rowSum (x : ℝ) (ε : ℤ) (v : Bool → ℝ) (i : Bool) : ℝ :=
  ∑ j : Bool, ∑ l ∈ d.D, (d.n i j l : ℝ) * x ^ (ε * l) * v j

/-- `∑ i, ∑ l, n i j l * x^(ε l) * v i`. -/
def colSum (x : ℝ) (ε : ℤ) (v : Bool → ℝ) (j : Bool) : ℝ :=
  ∑ i : Bool, ∑ l ∈ d.D, (d.n i j l : ℝ) * x ^ (ε * l) * v i

/-- Two positive eigenvector pairs of `K(x)` for the eigenvalue `κ`, one for each coordinate. -/
structure Eig4 (x κ : ℝ) where
  α : Bool → ℝ
  β : Bool → ℝ
  α' : Bool → ℝ
  β' : Bool → ℝ
  pos : ∀ i, 0 < α i ∧ 0 < β i ∧ 0 < α' i ∧ 0 < β' i
  r1 : ∀ i, rowSum d x 1 β i = κ * α i
  c1 : ∀ j, colSum d x (-1) α j = κ * β j
  r2 : ∀ i, rowSum d x (-1) β' i = κ * α' i
  c2 : ∀ j, colSum d x 1 α' j = κ * β' j

variable {d} {x κ : ℝ}

lemma rowSum_eq (v : Bool → ℝ) (i : Bool) : rowSum d x 1 v i = (d.M x).mulVec v i := by
  simp [rowSum, Datum.M, Matrix.mulVec, dotProduct, sum_mul]

lemma colSum_eq (v : Bool → ℝ) (j : Bool) : colSum d x (-1) v j = (d.Ms x).mulVec v j := by
  simp [colSum, Datum.Ms, Datum.M, Matrix.mulVec, dotProduct, sum_mul]

lemma rowSum_neg (v : Bool → ℝ) (i : Bool) : rowSum d x (-1) v i = (d.M x⁻¹).mulVec v i := by
  simp [rowSum, Datum.M, Matrix.mulVec, dotProduct, sum_mul]

lemma colSum_pos (v : Bool → ℝ) (j : Bool) : colSum d x 1 v j = (d.M x).transpose.mulVec v j := by
  simp [colSum, Datum.M, Matrix.mulVec, dotProduct, sum_mul]

lemma M_pos (hx : 0 < x) (i j : Bool) : 0 < d.M x i j := by
  simp only [Datum.M, Matrix.of_apply]
  refine sum_pos (fun l hl => ?_) ⟨0, d.zero_mem⟩
  have : (0 : ℝ) < d.n i j l := by exact_mod_cast (show 0 < d.n i j l by have := d.two_le i j l hl; omega)
  positivity

lemma mv (A : Matrix Bool Bool ℝ) (v : Bool → ℝ) (i : Bool) :
    A.mulVec v i = A i false * v false + A i true * v true := by
  simp [Matrix.mulVec, dotProduct, add_comm]

lemma mm (A B : Matrix Bool Bool ℝ) (i j : Bool) :
    (A * B) i j = A i false * B false j + A i true * B true j := by
  simp [Matrix.mul_apply, add_comm]

/-- The eigenvectors attached to a solution of (1). -/
def eig4 {p : Bool → ℝ} (hx : 0 < x) (hκ : 0 < κ) (hp : ∀ i, 0 < p i)
    (h1 : (d.M x).mulVec p = κ • p) (h2 : (d.Ms x).mulVec p = κ • p) : Eig4 d x κ :=
  let H := d.H x
  let α' : Bool → ℝ := fun i => H (!i) i * p i
  let β' : Bool → ℝ := fun j => (d.M x).transpose.mulVec α' j / κ
  have hH : ∀ i j, 0 < H i j := fun i j => by
    simp only [H, Datum.H, mm, Datum.Ms, Matrix.transpose_apply]
    have := M_pos (d := d) hx i false; have := M_pos (d := d) hx i true
    have := M_pos (d := d) (inv_pos.2 hx) j false; have := M_pos (d := d) (inv_pos.2 hx) j true
    positivity
  have hα : ∀ i, 0 < α' i := fun i => mul_pos (hH _ _) (hp i)
  have hβ : ∀ j, 0 < β' j := fun j => by
    have := M_pos (d := d) hx false j; have := M_pos (d := d) hx true j
    have := hα false; have := hα true
    simp only [β', mv, Matrix.transpose_apply]; positivity
  have e : ∀ i, H.mulVec p i = κ * (κ * p i) := fun i => by
    simp only [H, Datum.H, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h1]
    simp
  have e' : ∀ i, H.transpose.mulVec α' i = κ * (κ * α' i) := fun i => by
    have f := e false; have t := e true
    rw [mv] at f t ⊢
    cases i <;> simp only [α', Matrix.transpose_apply, Bool.not_false, Bool.not_true]
    · linear_combination H true false * f
    · linear_combination H false true * t
  { α := p, β := p, α' := α', β' := β'
    pos := fun i => ⟨hp i, hp i, hα i, hβ i⟩
    r1 := fun i => by rw [rowSum_eq, h1]; rfl
    c1 := fun j => by rw [colSum_eq, h2]; rfl
    c2 := fun j => by rw [colSum_pos]; simp only [β']; field_simp
    r2 := fun i => by
      have : β' = κ⁻¹ • (d.M x).transpose.mulVec α' := by ext j; simp [β', div_eq_inv_mul]
      have hT : H.transpose = d.M x⁻¹ * (d.M x).transpose := by
        simp [H, Datum.H, Datum.Ms, Matrix.transpose_mul]
      have := e' i
      rw [hT, ← Matrix.mulVec_mulVec] at this
      rw [rowSum_neg, ‹β' = _›, Matrix.mulVec_smul, Pi.smul_apply, this, smul_eq_mul]
      field_simp }

end
end Fried.Full.Homology
