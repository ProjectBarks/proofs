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

@[expose] public section

set_option linter.all false

/-!
# The Laplacian of a family of matrices acting by conjugation

For a family `t` in a group with a matrix representation `ρ`, `lap ρ t` is the operator
`X ↦ ∑ i, (t i X (t i)⁻¹ + (t i)⁻¹ X (t i) - 2 X)` on matrices. `lapMat ρ t` is the matrix of
`X ↦ lap ρ t X + trace X • 1` and `lapDet ρ t` its determinant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LevelTheory

open Matrix Finset

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The vector of entries of a matrix. -/
def mvec (X : Matrix (Fin n) (Fin n) R) : Fin n × Fin n → R := fun a => X a.1 a.2

/-- The matrix with given vector of entries. -/
def unvec (v : Fin n × Fin n → R) : Matrix (Fin n) (Fin n) R := Matrix.of fun a b => v (a, b)

@[simp] theorem mvec_unvec (v : Fin n × Fin n → R) : mvec (unvec v) = v := rfl
@[simp] theorem unvec_mvec (X : Matrix (Fin n) (Fin n) R) : unvec (mvec X) = X := rfl

/-- The matrix of `X ↦ g X h`. -/
def sand (g h : Matrix (Fin n) (Fin n) R) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun a b => g a.1 b.1 * h b.2 a.2

theorem sand_mulVec (g h X : Matrix (Fin n) (Fin n) R) : sand g h *ᵥ mvec X = mvec (g * X * h) := by
  ext ⟨a, b⟩
  simp only [sand, mvec, mulVec, dotProduct, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (R n) in
/-- The matrix of `X ↦ trace X • 1`. -/
def trOp : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun a b => (if a.1 = a.2 then 1 else 0) * (if b.1 = b.2 then 1 else 0)

theorem trOp_mulVec (X : Matrix (Fin n) (Fin n) R) : trOp R n *ᵥ mvec X = mvec (X.trace • 1) := by
  ext ⟨a, b⟩
  simp only [trOp, mvec, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : a = b <;> simp [h, trace]

variable {G ι : Type*} [Group G] [Fintype ι] (ρ : G →* Matrix (Fin n) (Fin n) R)

/-- Conjugation by `g`. -/
def cj (g : G) (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := ρ g * X * ρ g⁻¹

/-- The Laplacian of one element. -/
def lap1 (g : G) (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (cj ρ g X - X) + (cj ρ g⁻¹ X - X)

/-- The matrix of `lap1`. -/
def lap1Mat (g : G) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  (sand (ρ g) (ρ g⁻¹) - 1) + (sand (ρ g⁻¹) (ρ g) - 1)

theorem lap1Mat_mulVec (g : G) (X : Matrix (Fin n) (Fin n) R) :
    lap1Mat ρ g *ᵥ mvec X = mvec (lap1 ρ g X) := by
  rw [lap1Mat, add_mulVec, sub_mulVec, sub_mulVec, sand_mulVec, sand_mulVec, one_mulVec]
  simp only [lap1, cj, inv_inv]; rfl

/-- The Laplacian of a family. -/
def lap (t : ι → G) (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, lap1 ρ (t i) X

/-- The matrix of `X ↦ lap ρ t X + trace X • 1`. -/
def lapMat (t : ι → G) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  (∑ i, lap1Mat ρ (t i)) + trOp R n

/-- The determinant of the Laplacian, corrected on scalars. -/
def lapDet (t : ι → G) : R := (lapMat ρ t).det

theorem lapMat_mulVec (t : ι → G) (X : Matrix (Fin n) (Fin n) R) :
    lapMat ρ t *ᵥ mvec X = mvec (lap ρ t X + X.trace • 1) := by
  rw [lapMat, add_mulVec, sum_mulVec, trOp_mulVec]
  simp only [lap1Mat_mulVec]
  ext a; simp [mvec, lap, Matrix.sum_apply]

theorem cj_one (g : G) : cj ρ g 1 = 1 := by
  rw [cj, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem trace_cj (g : G) (X : Matrix (Fin n) (Fin n) R) : (cj ρ g X).trace = X.trace := by
  rw [cj, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem cj_add (g : G) (X Y : Matrix (Fin n) (Fin n) R) : cj ρ g (X + Y) = cj ρ g X + cj ρ g Y := by
  simp [cj, mul_add, add_mul]

theorem cj_smul (g : G) (r : R) (X : Matrix (Fin n) (Fin n) R) : cj ρ g (r • X) = r • cj ρ g X := by
  simp [cj]

theorem lap_smul_one (t : ι → G) (r : R) : lap ρ t (r • 1) = 0 := by
  simp [lap, lap1, cj_smul, cj_one]

theorem trace_lap (t : ι → G) (X : Matrix (Fin n) (Fin n) R) : (lap ρ t X).trace = 0 := by
  simp [lap, lap1, trace_sum, trace_cj]

theorem lap_add (t : ι → G) (X Y : Matrix (Fin n) (Fin n) R) :
    lap ρ t (X + Y) = lap ρ t X + lap ρ t Y := by
  rw [lap, lap, lap, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [lap1, cj_add]; abel

/-! ### Base change -/

variable {R' : Type*} [CommRing R']

theorem lapMat_map (f : R →+* R') (ρ' : G →* Matrix (Fin n) (Fin n) R')
    (h : ∀ g, ρ' g = (ρ g).map f) (t : ι → G) : lapMat ρ' t = (lapMat ρ t).map f := by
  have hs : ∀ g h', sand (ρ' g) (ρ' h') = f.mapMatrix (sand (ρ g) (ρ h')) := fun g h' => by
    ext a b; simp [sand, h]
  have ht : trOp R' n = f.mapMatrix (trOp R n) := by
    ext a b; simp only [trOp, of_apply, RingHom.mapMatrix_apply, map_apply, map_mul]
    congr 1 <;> split_ifs <;> simp
  change _ = f.mapMatrix _
  simp only [lapMat, lap1Mat, map_add, map_sub, map_sum, map_one, hs, ht]

theorem lapDet_map (f : R →+* R') (ρ' : G →* Matrix (Fin n) (Fin n) R')
    (h : ∀ g, ρ' g = (ρ g).map f) (t : ι → G) : lapDet ρ' t = f (lapDet ρ t) := by
  rw [lapDet, lapDet, lapMat_map ρ f ρ' h, RingHom.map_det]; rfl

theorem lapDet_comp {G' : Type*} [Group G'] (φ : G' →* G) (t : ι → G') :
    lapDet (ρ.comp φ) t = lapDet ρ (fun i => φ (t i)) := by
  simp [lapDet, lapMat, lap1Mat]

/-! ### Nonvanishing -/

variable {F : Type*} [Field F] [CharZero F] (σ : G →* Matrix (Fin n) (Fin n) F)

/-- The determinant is nonzero when only scalars are killed by the Laplacian. -/
theorem lapDet_ne_zero (t : ι → G)
    (h : ∀ X, lap σ t X = 0 → ∃ r : F, X = r • 1) : lapDet σ t ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [← mvec_unvec v, lapMat_mulVec] at hv0
  set X := unvec v
  have hX : lap σ t X + X.trace • 1 = 0 := congrArg unvec hv0
  have htr : X.trace * n = 0 := by
    simpa [trace_lap] using congrArg trace hX
  have hn : (n : F) ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (funext fun a => a.1.elim0) hv
    · exact_mod_cast hn.ne'
  have htr0 : X.trace = 0 := (mul_eq_zero.1 htr).resolve_right hn
  rw [htr0, zero_smul, add_zero] at hX
  obtain ⟨r, hr⟩ := h X hX
  rw [hr] at htr0
  have : r = 0 := by simpa [hn] using htr0
  apply hv
  rw [← mvec_unvec v]
  change mvec X = 0
  rw [hr, this, zero_smul]; rfl

end

end LevelTheory
