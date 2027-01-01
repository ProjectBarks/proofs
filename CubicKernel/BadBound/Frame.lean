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

public import CubicKernel.Base
public import CubicKernel.BadBound.Base
public import CubicKernel.Sieve.Roots

@[expose] public section

/-! # Eigenframes of pairs of forms -/

set_option linter.all false

namespace CubicKernel.Forms.B

open Matrix CubicKernel.Layers
open CubicKernel.Arith.Sv (Loc exists_loc)
open CubicKernel.Core (cub fB fC InRegion)
open CubicKernel.Core.BB hiding pb qf

noncomputable section

/-! ### Pencils -/

/-- The determinant of the pencil. -/
def pen {R : Type*} [CommRing R] (A B : Mat3 R) (x : R) : R := (x • A - B).det

theorem pen_pb {R : Type*} [CommRing R] (g : SL3 R) (A B : Mat3 R) (x : R) :
    pen (pb (mat g) A) (pb (mat g) B) x = pen A B x := by
  rw [pen, pen, ← det_pb g (x • A - B)]
  simp only [pb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The dual pencil. -/
theorem pen_adj {R : Type*} [CommRing R] {A B : Mat3 R} (hA : A.det = 1) (hB : B.det = 1)
    (x : R) : pen B.adjugate A.adjugate x = pen A B x := by
  have h1 : A * A.adjugate = 1 := by rw [mul_adjugate, hA, one_smul]
  have h2 : B.adjugate * B = 1 := by rw [adjugate_mul, hB, one_smul]
  have : A * (x • B.adjugate - A.adjugate) * B = x • A - B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [pen, pen, ← this, det_mul, det_mul, hA, hB, one_mul, mul_one]

theorem pen_zm (A B : Mat3 ℤ) (x : ℤ) : pen (zm A) (zm B) x = pen A B x := by
  simp only [pen, det_fin_three, zm_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

theorem pen_interp (A B : Mat3 ℝ) (x : ℝ) :
    6 * pen A B x = -pen A B 0 * ((x - 1) * (x - 2) * (x - 3)) +
      3 * pen A B 1 * (x * (x - 2) * (x - 3)) - 3 * pen A B 2 * (x * (x - 1) * (x - 3)) +
      pen A B 3 * (x * (x - 1) * (x - 2)) := by
  simp only [pen, det_fin_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem pen_real {A B : Mat3 ℤ} {b c : ℤ} (h : ∀ x : ℤ, pen A B x = cub b c (-1) x) (x : ℝ) :
    pen (zm A) (zm B) x = cub (b : ℝ) c (-1) x := by
  have e : ∀ n : ℤ, pen (zm A) (zm B) n = cub (b : ℝ) c (-1) n := fun n => by
    rw [pen_zm, h]; simp [cub]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  push_cast at e0 e1 e2 e3
  have := pen_interp (zm A) (zm B) x
  rw [e0, e1, e2, e3] at this
  simp only [cub] at this ⊢
  linear_combination this / 6

theorem pen_diag (ε r : Vec3 ℝ) (x : ℝ) :
    pen (diagonal ε) (diagonal fun i => ε i * r i) x =
      ε 0 * ε 1 * ε 2 * ((x - r 0) * (x - r 1) * (x - r 2)) := by
  rw [pen, ← diagonal_smul, diagonal_sub, det_diag3]; simp; ring

/-! ### Signs -/

theorem Sg.sq {ε : Vec3 ℝ} (h : Sg ε) (i : Fin 3) : ε i * ε i = 1 := by
  rcases h i with e | e <;> simp [e]

theorem Sg.mul {ε σ : Vec3 ℝ} (h : Sg ε) (h' : Sg σ) : Sg fun i => ε i * σ i := fun i => by
  rcases h i with e | e <;> rcases h' i with f | f <;> simp [e, f]

theorem Sg.abs_mul {ε : Vec3 ℝ} (h : Sg ε) (i : Fin 3) (x : ℝ) : |ε i * x| = |x| := by
  rcases h i with e | e <;> simp [e]

theorem adj_diag {ε : Vec3 ℝ} (h : Sg ε) (hp : ε 0 * ε 1 * ε 2 = 1) :
    (diagonal ε).adjugate = diagonal ε := by
  have h1 : diagonal ε * diagonal ε = 1 := by rw [diagonal_mul_diagonal]; simp [h.sq]
  have h2 : (diagonal ε).adjugate * diagonal ε = 1 := by
    rw [adjugate_mul, det_diag3, hp, one_smul]
  rw [← Matrix.mul_one (diagonal ε).adjugate, ← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-! ### Eigenframes -/

theorem exists_eig {A B : Mat3 ℝ} {t : ℝ} (h : pen A B t = 0) :
    ∃ v : Vec3 ℝ, v ≠ 0 ∧ B *ᵥ v = t • A *ᵥ v := by
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  rw [sub_mulVec, smul_mulVec, sub_eq_zero] at h0
  exact ⟨v, hv, h0.symm⟩

theorem exists_scale {d : ℝ} (hd : d ≠ 0) :
    ∃ c ε : ℝ, (ε = 1 ∨ ε = -1) ∧ d * c ^ 2 = ε := by
  have hp : 0 < |d| := abs_pos.2 hd
  have hs : (√|d|)⁻¹ ^ 2 * |d| = 1 := by
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  rcases lt_or_gt_of_ne hd with l | l
  · rw [abs_of_neg l] at hs; exact ⟨(√(-d))⁻¹, -1, Or.inr rfl, by linarith⟩
  · rw [abs_of_pos l] at hs; exact ⟨(√d)⁻¹, 1, Or.inl rfl, by linarith⟩

/-- Existence of an eigenframe. -/
theorem exists_frame {A B : Mat3 ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) (hA1 : A.det = 1)
    {r : Vec3 ℝ} (hr : Function.Injective r) (h : ∀ i, pen A B (r i) = 0) :
    ∃ (F : SL) (ε : Vec3 ℝ), Sg ε ∧ pb (mat F) A = diagonal ε ∧
      pb (mat F) B = diagonal fun i => ε i * r i := by
  choose v hv hBv using fun i => exists_eig (h i)
  have hAA : A.adjugate * A = 1 := by rw [adjugate_mul, hA1, one_smul]
  let F₀ : Mat3 ℝ := of fun k i => v i k
  have hF₀ : F₀.det ≠ 0 := by
    have hli : LinearIndependent ℝ v :=
      Module.End.eigenvectors_linearIndependent' (toLin' (A.adjugate * B)) r hr v fun i =>
        ⟨Module.End.mem_eigenspace_iff.2 (by
          rw [toLin'_apply, ← mulVec_mulVec, hBv, mulVec_smul, mulVec_mulVec, hAA, one_mulVec]),
          hv i⟩
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_col_iff_isUnit (A := F₀) |>.1 hli)).ne_zero
  have hBF : B * F₀ = A * F₀ * diagonal r := by
    ext k i
    rw [mul_diagonal, mul_comm]
    exact congrFun (hBv i) k
  have key : ∀ M : Mat3 ℝ, B * M = A * M * diagonal r → pb M B = pb M A * diagonal r :=
    fun M hM => by simp only [pb, Matrix.mul_assoc, hM]
  set d : Vec3 ℝ := fun i => pb F₀ A i i with hd
  have hdiag : pb F₀ A = diagonal d := by
    ext i j
    rw [diagonal_apply]
    split_ifs with e
    · subst e; rfl
    · have e1 := symm_apply (pb_tr hB F₀) i j
      rw [key F₀ hBF, mul_diagonal, mul_diagonal, symm_apply (pb_tr hA F₀) i j] at e1
      exact (mul_eq_mul_left_iff.1 e1).resolve_left (hr.ne e)
  have hne : ∀ i, d i ≠ 0 := by
    have := congrArg det hdiag
    rw [det_diagonal] at this
    have h0 : (pb F₀ A).det ≠ 0 := by simp [pb, hF₀, hA1]
    rw [this, Finset.prod_ne_zero_iff] at h0
    exact fun i => h0 i (Finset.mem_univ i)
  choose c ε hε hc using fun i => exists_scale (hne i)
  set F₁ := F₀ * diagonal c with hF₁
  have h1 : pb F₁ A = diagonal ε := by rw [hF₁, ← pb_pb, hdiag, pb_diag_diag]; simp [hc]
  have h2 : pb F₁ B = diagonal fun i => ε i * r i := by
    rw [key F₁ (by rw [hF₁, ← Matrix.mul_assoc, hBF, ← Matrix.mul_assoc A,
      Matrix.mul_assoc _ (diagonal r), Matrix.mul_assoc _ (diagonal c), diagonal_mul_diagonal,
      diagonal_mul_diagonal]; simp [mul_comm]),
      h1, diagonal_mul_diagonal]
  have hdet : F₁.det ^ 2 = ε 0 * ε 1 * ε 2 := by
    have := congrArg det h1
    rw [det_diag3] at this; rw [← this]; simp [pb, hA1]; ring
  have hdet1 : F₁.det ^ 2 = 1 := by
    rw [hdet]
    have := sq_nonneg F₁.det
    rw [hdet] at this
    rcases hε 0 with e0 | e0 <;> rcases hε 1 with e1 | e1 <;> rcases hε 2 with e2 | e2 <;>
      simp [e0, e1, e2] at this ⊢ <;> linarith
  have h3 : (F₁.det • F₁).det = 1 := by
    rw [det_smul, Fintype.card_fin, ← pow_succ, show 3 + 1 = 2 * 2 from rfl, pow_mul, hdet1,
      one_pow]
  have h4 : ∀ M, pb (F₁.det • F₁) M = pb F₁ M := fun M => by
    simp only [pb, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hdet1,
      one_smul]
  exact ⟨⟨_, h3⟩, ε, hε, (h4 A).trans h1, (h4 B).trans h2⟩

/-! ### Roots in the region -/

/-- The entries of `dref`. -/
def dr (X : ℝ) : Vec3 ℝ := ![-√X, -3 * √X, (3 * √X ^ 2)⁻¹]

theorem dref_eq (X : ℝ) : dref X = diagonal (dr X) := rfl

/-- The roots of a member, with their square roots `s` and signs `σ`. -/
structure Roots (X : ℝ) (r s σ : Vec3 ℝ) : Prop where
  inj : Function.Injective r
  sg : Sg σ
  sq : ∀ i, s i ^ 2 = σ i * r i
  prod : s 0 * s 1 * s 2 = 1
  le : ∀ i, |r i| ≤ 4 * X
  ratio : ∃ q : Vec3 ℝ, q 0 * q 1 * q 2 = 1 ∧ (∀ i, |q i| ≤ 4) ∧ ∀ i, dr X i * q i = s i

theorem sqrt_bounds {y l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (h1 : l ^ 2 ≤ y) (h2 : y ≤ u ^ 2) :
    l ≤ √y ∧ √y ≤ u :=
  ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.2 ⟨hu, h2⟩⟩

theorem exists_roots {X : ℝ} (hX : 100 ≤ X) {b c : ℝ} (h : InRegion X b c) :
    ∃ r s σ, Roots X r s σ ∧ ∀ x, cub b c (-1) x = (x - r 0) * (x - r 1) * (x - r 2) := by
  obtain ⟨r₁, r₂, r₃, ⟨a1, a2, b1, b2, c1, c2⟩, rfl, rfl, hd⟩ := exists_loc hX h
  have hX0 : 0 < X := by linarith
  have hp : (-r₂) * (-r₁) * r₃ = 1 := by linarith
  have p0 : 0 < -r₂ := by linarith
  have p1 : 0 < -r₁ := by linarith
  have hx : √X ^ 2 = X := Real.sq_sqrt hX0.le
  have hx0 : 0 < √X := Real.sqrt_pos.2 hX0
  set s0 := √(-r₂); set s1 := √(-r₁); set s2 := √r₃
  have q0 : s0 ^ 2 = -r₂ := Real.sq_sqrt p0.le
  have q1 : s1 ^ 2 = -r₁ := Real.sq_sqrt p1.le
  have q2 : s2 ^ 2 = r₃ := Real.sq_sqrt c1.le
  have hs : s0 * s1 * s2 = 1 := by
    have : (s0 * s1 * s2) ^ 2 = 1 ^ 2 := by rw [mul_pow, mul_pow, q0, q1, q2, hp, one_pow]
    exact (pow_left_inj₀ (by positivity) zero_le_one two_ne_zero).1 this
  obtain ⟨l0, u0⟩ := sqrt_bounds (y := -r₂) (l := 0.7 * √X) (u := 1.3 * √X) (by positivity)
    (by positivity) (by rw [mul_pow, hx]; linarith) (by rw [mul_pow, hx]; linarith)
  obtain ⟨l1, u1⟩ := sqrt_bounds (y := -r₁) (l := 1.5 * √X) (u := 2 * √X) (by positivity)
    (by positivity) (by rw [mul_pow, hx]; linarith) (by rw [mul_pow, hx]; linarith)
  have c3 : r₃ ≤ 1 := by nlinarith
  have h01 : X ≤ s0 * s1 := by
    have := mul_le_mul l0 l1 (by positivity) (Real.sqrt_nonneg _)
    nlinarith
  have h2 : s2 * X ≤ 1 := by
    have : 0 ≤ s2 := Real.sqrt_nonneg _
    nlinarith
  refine ⟨![r₂, r₁, r₃], ![s0, s1, s2], ![-1, -1, 1], ⟨?_, ?_, ?_, hs, ?_,
    ![-s0 / √X, -s1 / (3 * √X), s2 * (3 * √X ^ 2)], ?_, ?_, ?_⟩, fun x => ?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> linarith
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp [q0, q1, q2]
  · intro i; fin_cases i <;> simp [abs_le] <;> constructor <;> linarith
  · simp; field_simp; linear_combination hs
  · have n0 : 0 ≤ s0 := Real.sqrt_nonneg _
    have n1 : 0 ≤ s1 := Real.sqrt_nonneg _
    have n2 : 0 ≤ s2 := Real.sqrt_nonneg _
    intro i; fin_cases i
    · simp [abs_div, abs_of_nonneg n0, abs_of_pos hx0, div_le_iff₀ hx0]; linarith
    · simp [abs_div, abs_of_nonneg n1, abs_of_pos hx0]
      rw [div_le_iff₀ (by positivity)]; linarith
    · simp [abs_mul, abs_of_nonneg n2, hx, abs_of_pos hX0]; linarith
  · intro i; fin_cases i <;> simp [dr, hx] <;> field_simp
  · simp [cub]; linear_combination hd

end

end CubicKernel.Forms.B
