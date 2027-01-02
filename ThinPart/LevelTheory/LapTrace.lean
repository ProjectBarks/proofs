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

public import ThinPart.LevelTheory.LapOp

@[expose] public section

set_option linter.all false

/-!
# Invariance and size of `lapDet`

`lapDet` does not change when the representation is conjugated. Its size at a complex
embedding is controlled by traces of words of length at most four in the family and in an
auxiliary basis of the matrix algebra.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LevelTheory

open Matrix Finset

noncomputable section

section Alg

variable {R : Type*} [CommRing R] {n : ℕ}

theorem sand_mul (g h g' h' : Matrix (Fin n) (Fin n) R) :
    sand g h * sand g' h' = sand (g * g') (h' * h) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [sand, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sand_one : sand (1 : Matrix (Fin n) (Fin n) R) 1 = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [sand, of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2, eq_comm]

/-- Extensionality for operators on matrices. -/
theorem op_ext {S T : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (h : ∀ X, S *ᵥ mvec X = T *ᵥ mvec X) : S = T :=
  Matrix.ext_of_mulVec_single fun i => h (unvec (Pi.single i 1))

variable {G ι : Type*} [Group G] [Fintype ι] (ρ : G →* Matrix (Fin n) (Fin n) R)

/-- The conjugate representation `g ↦ B⁻¹ ρ(g) B`. -/
def rebaseRep (B : (Matrix (Fin n) (Fin n) R)ˣ) : G →* Matrix (Fin n) (Fin n) R where
  toFun g := (B⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) * ρ g * B
  map_one' := by simp
  map_mul' g h := by simp [Matrix.mul_assoc]

theorem rebaseRep_apply (B : (Matrix (Fin n) (Fin n) R)ˣ) (g : G) :
    rebaseRep ρ B g = (B⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) * ρ g * B := rfl

theorem det_rebaseRep (B : (Matrix (Fin n) (Fin n) R)ˣ) (g : G) :
    (rebaseRep ρ B g).det = (ρ g).det := by
  rw [rebaseRep_apply, det_units_conj']

theorem lapMat_rebaseRep (B : (Matrix (Fin n) (Fin n) R)ˣ) (t : ι → G) :
    lapMat (rebaseRep ρ B) t =
      sand ((B⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) B * lapMat ρ t *
        sand (B : Matrix (Fin n) (Fin n) R) ((B⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) :
          Matrix (Fin n) (Fin n) R) := by
  refine op_ext fun X => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, sand_mulVec, lapMat_mulVec, lapMat_mulVec, sand_mulVec]
  have htr : ((B : Matrix (Fin n) (Fin n) R) * X *
      ((B⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)).trace = X.trace := by
    rw [trace_mul_cycle, Units.inv_mul, one_mul]
  have hc : ∀ g, cj (rebaseRep ρ B) g X = ((B⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) :
      Matrix (Fin n) (Fin n) R) * cj ρ g ((B : Matrix (Fin n) (Fin n) R) * X *
      ((B⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) * B := fun g => by
    simp only [cj, rebaseRep_apply, Matrix.mul_assoc]
  have hX : ((B⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) *
      ((B : Matrix (Fin n) (Fin n) R) * X *
      ((B⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) * B = X := by
    simp [Matrix.mul_assoc]
  rw [htr, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    Units.inv_mul]
  simp only [lap, lap1, hc, mul_sum, sum_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, hX]

/-- `lapDet` is invariant under conjugation. -/
theorem lapDet_rebaseRep (B : (Matrix (Fin n) (Fin n) R)ˣ) (t : ι → G) :
    lapDet (rebaseRep ρ B) t = lapDet ρ t := by
  rw [lapDet, lapDet, lapMat_rebaseRep, mul_assoc, det_mul_comm, mul_assoc, sand_mul]
  simp [sand_one]

/-! ### Pairings against a basis -/

/-- The matrix with columns the vectors `b j`. -/
def colOp (b : Fin n × Fin n → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R := Matrix.of fun a j => mvec (b j) a

/-- The matrix with rows the forms `X ↦ trace (b i X)`. -/
def rowOp (b : Fin n × Fin n → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R := Matrix.of fun i a => b i a.2 a.1

theorem rowOp_mul_apply (b : Fin n × Fin n → Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R) (i j : Fin n × Fin n) :
    (rowOp b * T) i j = (b i * unvec fun a => T a j).trace := by
  simp only [Matrix.mul_apply, rowOp, of_apply, trace, Matrix.diag, unvec, Fintype.sum_prod_type]
  rw [sum_comm]

/-- The Gram matrix of a family under the trace form. -/
def gramT (b : Fin n × Fin n → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R := Matrix.of fun i j => (b i * b j).trace

theorem gramT_eq (b : Fin n × Fin n → Matrix (Fin n) (Fin n) R) :
    gramT b = rowOp b * colOp b := by
  ext i j; rw [rowOp_mul_apply]; rfl

/-- The pairings of the Laplacian against a family. -/
def lapGram (b : Fin n × Fin n → Matrix (Fin n) (Fin n) R) (t : ι → G) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun i j => (b i * (lap ρ t (b j) + (b j).trace • 1)).trace

theorem det_lapGram (b : Fin n × Fin n → Matrix (Fin n) (Fin n) R) (t : ι → G) :
    (lapGram ρ b t).det = (gramT b).det * lapDet ρ t := by
  have : lapGram ρ b t = rowOp b * (lapMat ρ t * colOp b) := by
    ext i j
    rw [rowOp_mul_apply]
    change _ = (b i * unvec (lapMat ρ t *ᵥ mvec (b j))).trace
    rw [lapMat_mulVec]; rfl
  rw [this, gramT_eq, det_mul, det_mul, det_mul, lapDet]; ring

end Alg

/-! ### Size -/

/-- A crude bound for the determinant. -/
theorem norm_det_le {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} {B : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Fintype.card m).factorial * B ^ Fintype.card m := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm m, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∑ _σ : Equiv.Perm m,
        B ^ Fintype.card m := sum_le_sum fun σ _ => by
        rw [norm_units_zsmul, norm_prod]
        exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _).trans (by simp)
    _ = _ := by simp [Fintype.card_perm]

variable {K : Type*} [Field K] {n : ℕ} {G ι : Type*} [Group G] [Fintype ι]
  (ρ : G →* Matrix (Fin n) (Fin n) K)

/-- The words whose traces control `lapDet`. -/
def lapWords (b : Fin n × Fin n → G) (t : ι → G) : Set G :=
  {w | (∃ i, w = b i) ∨ (∃ i j, w = b i * b j) ∨
    ∃ i j l, w = b i * (t l * b j * (t l)⁻¹) ∨ w = b i * ((t l)⁻¹ * b j * t l)}

theorem norm_lapGram_le (b : Fin n × Fin n → G) (t : ι → G) (σ : K →+* ℂ) {B : ℝ}
    (hB : 1 ≤ B) (h : ∀ w ∈ lapWords b t, ‖σ (ρ w).trace‖ ≤ B) (i j : Fin n × Fin n) :
    ‖σ (lapGram ρ (fun i => ρ (b i)) t i j)‖ ≤ (4 * Fintype.card ι + 1) * B ^ 2 := by
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have h1 : ∀ i, ‖σ (ρ (b i)).trace‖ ≤ B := fun i => h _ (Or.inl ⟨i, rfl⟩)
  have h2 : ‖σ (ρ (b i) * ρ (b j)).trace‖ ≤ B ^ 2 := by
    rw [← map_mul]; exact (h _ (Or.inr (Or.inl ⟨i, j, rfl⟩))).trans hB2
  have h3 : ∀ l, ‖σ (ρ (b i) * cj ρ (t l) (ρ (b j))).trace‖ ≤ B ^ 2 := fun l => by
    rw [cj, ← map_mul, ← map_mul, ← map_mul]
    exact (h _ (Or.inr (Or.inr ⟨i, j, l, Or.inl rfl⟩))).trans hB2
  have h4 : ∀ l, ‖σ (ρ (b i) * cj ρ (t l)⁻¹ (ρ (b j))).trace‖ ≤ B ^ 2 := fun l => by
    rw [cj, inv_inv, ← map_mul, ← map_mul, ← map_mul]
    exact (h _ (Or.inr (Or.inr ⟨i, j, l, Or.inr rfl⟩))).trans hB2
  simp only [lapGram, of_apply, lap, lap1, Matrix.mul_add, Matrix.mul_sub, mul_sum, trace_add,
    trace_sub, trace_sum, map_add, map_sub, map_sum, Matrix.mul_smul, mul_one, trace_smul,
    smul_eq_mul, map_mul]
  refine (norm_add_le _ _).trans ?_
  have hs : ‖∑ l, (σ (ρ (b i) * cj ρ (t l) (ρ (b j))).trace - σ (ρ (b i) * ρ (b j)).trace +
      (σ (ρ (b i) * cj ρ (t l)⁻¹ (ρ (b j))).trace - σ (ρ (b i) * ρ (b j)).trace))‖ ≤
      4 * Fintype.card ι * B ^ 2 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 4 * B ^ 2) fun l _ => ?_).trans
      (le_of_eq (by simp; ring)))
    have := norm_sub_le (σ (ρ (b i) * cj ρ (t l) (ρ (b j))).trace) (σ (ρ (b i) * ρ (b j)).trace)
    have := norm_sub_le (σ (ρ (b i) * cj ρ (t l)⁻¹ (ρ (b j))).trace) (σ (ρ (b i) * ρ (b j)).trace)
    refine (norm_add_le _ _).trans ?_
    linarith [h3 l, h4 l]
  have hp : ‖σ (ρ (b j)).trace * σ (ρ (b i)).trace‖ ≤ B ^ 2 := by
    rw [norm_mul, sq]; exact mul_le_mul (h1 j) (h1 i) (norm_nonneg _) (by linarith)
  linarith

/-- The constant in the size bound. -/
def lapConst (n m : ℕ) : ℝ := (n * n : ℕ) * (n * n + (4 * m + 1) : ℕ)

/-- **Size of `lapDet`.** -/
theorem norm_lapDet_mul_le (b : Fin n × Fin n → G) (t : ι → G) (σ : K →+* ℂ) {s : ℝ}
    (hs : 0 ≤ s) (h : ∀ w ∈ lapWords b t, ‖σ (ρ w).trace‖ ≤ Real.exp s) :
    ‖σ (gramT fun i => ρ (b i)).det‖ * ‖σ (lapDet ρ t)‖ ≤
      Real.exp (lapConst n (Fintype.card ι) + (n * n * 2 : ℕ) * s) := by
  rw [← norm_mul, ← map_mul, ← det_lapGram, RingHom.map_det]
  set m := Fintype.card ι
  have hB : 1 ≤ Real.exp s := Real.one_le_exp hs
  refine (norm_det_le (B := (4 * m + 1) * Real.exp s ^ 2)
    (norm_lapGram_le ρ b t σ hB h)).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hexp : ∀ k : ℕ, (k : ℝ) ≤ Real.exp k := fun k => by
    linarith [Real.add_one_le_exp (k : ℝ)]
  have e : Real.exp (lapConst n m + (n * n * 2 : ℕ) * s) =
      Real.exp (n * n : ℕ) ^ (n * n) * (Real.exp (4 * m + 1 : ℕ) * Real.exp s ^ 2) ^ (n * n) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    unfold lapConst
    congr 1; push_cast; ring
  rw [e]
  have hf : ((n * n).factorial : ℝ) ≤ Real.exp (n * n : ℕ) ^ (n * n) :=
    (Nat.cast_le.2 (Nat.factorial_le_pow _)).trans (by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hexp _) _)
  have hm : (4 * m + 1 : ℝ) ≤ Real.exp (4 * m + 1 : ℕ) := by simpa using hexp (4 * m + 1)
  exact mul_le_mul hf (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hm (by positivity)) _) (by positivity) (by positivity)

end

end LevelTheory
