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

public import HomologyGrowth.ReductionTheory.Mink

@[expose] public section

/-!
# Positive definite quadratic forms and spectral clamping
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ReductionTheory

open Matrix

noncomputable section

abbrev VR (n : ℕ) := Fin n → ℝ
abbrev MR (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

/-- An invertible real matrix, standing for the quadratic form `x ↦ nsq (A x)`. -/
structure Fr (n : ℕ) where
  A : MR n
  B : MR n
  AB : A * B = 1
  BA : B * A = 1

/-- The bilinear form of a matrix. -/
def bil {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (x y : Fin n → R) : R :=
  x ⬝ᵥ M *ᵥ y

/-- `M` is bounded by `K` relative to `q`. -/
def Bnd (K : ℝ) (M : MR n) (q : VR n → ℝ) : Prop :=
  ∀ x y, bil M x y ^ 2 ≤ K * q x * q y

theorem Bnd.mono {K K' : ℝ} {M : MR n} {q : VR n → ℝ} (h : Bnd K M q) (hK : K ≤ K')
    (hq : ∀ x, 0 ≤ q x) : Bnd K' M q := fun x y =>
  (h x y).trans (by have := hq x; have := hq y; gcongr)

theorem dot_sq_le (x y : VR n) : (x ⬝ᵥ y) ^ 2 ≤ nsq x * nsq y := by
  rw [nsq_eq, nsq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem bil_mul (M P Q : MR n) (x y : VR n) : bil (Pᵀ * M * Q) x y = bil M (P *ᵥ x) (Q *ᵥ y) := by
  simp only [bil, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose]

theorem dot_tmul (P : MR n) (x y : VR n) : (Pᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ P *ᵥ y := by
  rw [mulVec_transpose, dotProduct_mulVec]

theorem nsq_single (i : Fin n) : nsq (Pi.single i (1 : ℝ)) = 1 := by simp [nsq]

theorem bil_single (M : MR n) (i j : Fin n) : bil M (Pi.single i 1) (Pi.single j 1) = M i j := by
  simp [bil]

theorem abs_det_le {M : MR n} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i j, M i j ^ 2 ≤ K) :
    |M.det| ≤ n.factorial * (K + 1) ^ n := by
  have := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := K + 1) fun i j => by
    change |M i j| ≤ K + 1
    exact abs_le_of_sq_le_sq (by nlinarith [h i j]) (by linarith)
  simpa using this

namespace Fr

def q (F : Fr n) (x : VR n) : ℝ := nsq (F.A *ᵥ x)

/-- The dual form on covectors. -/
def d (F : Fr n) (ξ : VR n) : ℝ := nsq (F.Bᵀ *ᵥ ξ)

def one : Fr n := ⟨1, 1, mul_one _, mul_one _⟩

theorem q_one (x : VR n) : (one : Fr n).q x = nsq x := by simp [q, one]
theorem d_one (x : VR n) : (one : Fr n).d x = nsq x := by simp [d, one]

def mul (F G : Fr n) : Fr n :=
  ⟨F.A * G.A, G.B * F.B, by rw [mul_assoc, ← mul_assoc G.A, G.AB, one_mul, F.AB],
    by rw [mul_assoc, ← mul_assoc F.B, F.BA, one_mul, G.BA]⟩

def inv (F : Fr n) : Fr n := ⟨F.B, F.A, F.BA, F.AB⟩

theorem q_mul (F G : Fr n) (x : VR n) : (F.mul G).q x = F.q (G.A *ᵥ x) := by
  simp [q, mul, mulVec_mulVec]

theorem d_mul (F G : Fr n) (x : VR n) : (F.mul G).d x = F.d (G.Bᵀ *ᵥ x) := by
  simp [d, mul, mulVec_mulVec]

theorem q_nonneg (F : Fr n) (x : VR n) : 0 ≤ F.q x := nsq_nonneg _
theorem d_nonneg (F : Fr n) (x : VR n) : 0 ≤ F.d x := nsq_nonneg _

theorem A_B (F : Fr n) (x : VR n) : F.A *ᵥ (F.B *ᵥ x) = x := by rw [mulVec_mulVec, F.AB, one_mulVec]
theorem B_A (F : Fr n) (x : VR n) : F.B *ᵥ (F.A *ᵥ x) = x := by rw [mulVec_mulVec, F.BA, one_mulVec]

theorem det_ne (F : Fr n) : F.A.det ≠ 0 := fun h => by
  have := congrArg det F.AB; simp [h] at this

theorem det_B (F : Fr n) : F.B.det = F.A.det⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← det_mul, F.AB, det_one])

theorem dot_le (F : Fr n) (ξ x : VR n) : (ξ ⬝ᵥ x) ^ 2 ≤ F.d ξ * F.q x := by
  have := dot_sq_le (F.Bᵀ *ᵥ ξ) (F.A *ᵥ x)
  rwa [dot_tmul, B_A] at this

theorem d_dual (F : Fr n) (x : VR n) : F.d (F.Aᵀ *ᵥ F.A *ᵥ x) = F.q x := by
  rw [d, mulVec_mulVec, ← transpose_mul, F.AB, transpose_one, one_mulVec, q]

theorem dot_dual (F : Fr n) (x : VR n) : (F.Aᵀ *ᵥ F.A *ᵥ x) ⬝ᵥ x = F.q x := by
  rw [dot_tmul, q, nsq]

theorem q_smul (F : Fr n) (c : ℝ) (x : VR n) : F.q (c • x) = c ^ 2 * F.q x := by
  simp [q, nsq, mulVec_smul]; ring

/-- Every form is comparable with the standard one. -/
theorem exists_le (M : MR n) : ∃ C : ℝ, 0 < C ∧ ∀ x, nsq (M *ᵥ x) ≤ C * nsq x := by
  refine ⟨∑ i, nsq (M i) + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => nsq_nonneg _) one_pos, fun x => ?_⟩
  rw [add_mul, Finset.sum_mul]
  refine le_add_of_le_of_nonneg ?_ (by simpa using nsq_nonneg x)
  rw [nsq_eq]
  exact Finset.sum_le_sum fun i _ => dot_sq_le (M i) x

theorem exists_cmp (F G : Fr n) : ∃ C : ℝ, 0 < C ∧ ∀ x, F.q x ≤ C * G.q x := by
  obtain ⟨C, hC, h⟩ := exists_le (F.A * G.B)
  exact ⟨C, hC, fun x => by simpa [q, mulVec_mulVec, mul_assoc, G.BA] using h (G.A *ᵥ x)⟩

/-- A bound for a bilinear form in the coordinates of a frame. -/
theorem exists_bnd (M : MR n) : ∃ K : ℝ, 0 < K ∧ Bnd K M nsq := by
  obtain ⟨C, hC, h⟩ := exists_le M
  refine ⟨C, hC, fun x y => (dot_sq_le _ _).trans ?_⟩
  rw [mul_right_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y) (nsq_nonneg x) |>.trans_eq (by ring)

/-- The determinant of a frame whose dual controls `J⁻¹`. -/
theorem det_sq_le {F : Fr n} {J Ji : MR n} (hJ : J * Ji = 1) {K : ℝ} (hK : 0 ≤ K)
    (h : Bnd K Ji F.d) : F.A.det ^ 2 ≤ n.factorial * (K + 1) ^ n * |J.det| := by
  have h1 : |(F.A * Ji * F.Aᵀ).det| ≤ n.factorial * (K + 1) ^ n := abs_det_le hK fun i j => by
    have := h (F.Aᵀ *ᵥ Pi.single i 1) (F.Aᵀ *ᵥ Pi.single j 1)
    have e : ∀ i, F.d (F.Aᵀ *ᵥ Pi.single i 1) = 1 := fun i => by
      rw [d, mulVec_mulVec, ← transpose_mul, F.AB, transpose_one, one_mulVec, nsq_single]
    rwa [e, e, ← bil_mul, transpose_transpose, bil_single, mul_one, mul_one] at this
  have h2 : (F.A * Ji * F.Aᵀ).det * J.det = F.A.det ^ 2 := by
    have : Ji.det * J.det = 1 := by rw [mul_comm, ← det_mul, hJ, det_one]
    rw [det_mul, det_mul, det_transpose]
    linear_combination F.A.det ^ 2 * this
  rw [← abs_of_nonneg (sq_nonneg F.A.det), ← h2, abs_mul]
  gcongr

end Fr

/-! ### Weighted forms -/

def wq (l : VR n) (x : VR n) : ℝ := ∑ i, l i * x i ^ 2

theorem wq_one (x : VR n) : wq (fun _ => 1) x = nsq x := by simp [wq, nsq_eq]

theorem wq_nonneg {l : VR n} (hl : ∀ i, 0 ≤ l i) (x : VR n) : 0 ≤ wq l x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (sq_nonneg _)

theorem wq_le {l m : VR n} {c : ℝ} (h : ∀ i, l i ≤ c * m i) (x : VR n) : wq l x ≤ c * wq m x := by
  rw [wq, wq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem wq_single (l : VR n) (i : Fin n) : wq l (Pi.single i 1) = l i := by
  simp [wq, Pi.single_apply]

theorem Bnd.entry {K : ℝ} {M : MR n} {l : VR n} (h : Bnd K M (wq l)) (i j : Fin n) :
    M i j ^ 2 ≤ K * (l i * l j) := by
  simpa [bil_single, wq_single, mul_assoc] using h (Pi.single i 1) (Pi.single j 1)

theorem bnd_of_entry {K : ℝ} {M : MR n} {l : VR n} (h : ∀ i j, M i j ^ 2 ≤ K * (l i * l j)) : Bnd (n ^ 2 * K) M (wq l) := by
  intro x y
  have e : bil M x y = ∑ p : Fin n × Fin n, x p.1 * M p.1 p.2 * y p.2 := by
    simp [bil, mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  rw [e]
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  have : ∑ p : Fin n × Fin n, (x p.1 * M p.1 p.2 * y p.2) ^ 2 ≤ K * wq l x * wq l y := by
    rw [mul_assoc, wq, wq, Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc (x i * M i j * y j) ^ 2 = M i j ^ 2 * (x i ^ 2 * y j ^ 2) := by ring
      _ ≤ K * (l i * l j) * (x i ^ 2 * y j ^ 2) := by gcongr; exact h i j
      _ = _ := by ring
  calc _ ≤ ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) * (K * wq l x * wq l y) := by gcongr
    _ = _ := by simp; ring

/-! ### Clamping -/

/-- Clamp `a` to `[T⁻¹, T]`. -/
def clp (T a : ℝ) : ℝ := max T⁻¹ (min T a)

section clp
variable {T a b : ℝ} (hT : 1 ≤ T)
include hT

theorem clp_pos : 0 < clp T a := lt_max_of_lt_left (inv_pos.2 (by linarith))

theorem le_clp : T⁻¹ ≤ clp T a := le_max_left _ _

theorem inv_le_self' : T⁻¹ ≤ T := (inv_le_one_of_one_le₀ hT).trans hT

theorem clp_le : clp T a ≤ T := max_le (inv_le_self' hT) (min_le_left _ _)

theorem clp_eq (h1 : T⁻¹ ≤ a) (h2 : a ≤ T) : clp T a = a := by
  rw [clp, min_eq_right h2, max_eq_right h1]

theorem clp_inv (ha : 0 < a) : clp T a⁻¹ = (clp T a)⁻¹ := by
  have hT0 : 0 < T := by linarith
  rcases le_total a T⁻¹ with h | h
  · have : T ≤ a⁻¹ := (le_inv_comm₀ ha hT0).1 h
    rw [clp, clp, min_eq_left this, max_eq_right (inv_le_self' hT),
      min_eq_right (h.trans (inv_le_self' hT)), max_eq_left h, inv_inv]
  rcases le_total T a with h' | h'
  · have : a⁻¹ ≤ T⁻¹ := inv_anti₀ hT0 h'
    rw [clp, clp, min_eq_right (this.trans (inv_le_self' hT)), max_eq_left this,
      min_eq_left h', max_eq_right (inv_le_self' hT)]
  · rw [clp_eq hT h h', clp_eq hT (inv_anti₀ ha h') ((inv_le_comm₀ hT0 ha).1 h)]

theorem min_le_clp_mul (ha : 0 < a) (hb : 0 < b) : min 1 (a * b) ≤ clp T a * clp T b := by
  have hT0 : 0 < T := by linarith
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → T ≤ b → 1 ≤ clp T a * clp T b := fun {a b} _ _ hb => by
    rw [show clp T b = T by rw [clp, min_eq_left hb, max_eq_right (inv_le_self' hT)],
      ← inv_mul_cancel₀ hT0.ne']
    exact mul_le_mul_of_nonneg_right (le_clp hT) hT0.le
  rcases le_total T a with h | h
  · rw [mul_comm (clp T a)]; exact min_le_of_left_le (key hb ha h)
  rcases le_total T b with h' | h'
  · exact min_le_of_left_le (key ha hb h')
  refine min_le_of_right_le (mul_le_mul ?_ ?_ hb.le (clp_pos hT).le)
  · rw [clp, min_eq_right h]; exact le_max_right _ _
  · rw [clp, min_eq_right h']; exact le_max_right _ _

theorem clp_le_add (ha : 0 < a) : clp T a ≤ a + T⁻¹ := by
  have : 0 < T⁻¹ := inv_pos.2 (by linarith)
  exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))

end clp

theorem clp_step {T a : ℝ} (hT : 1 ≤ T) :
    clp (4 * T) a ≤ 4 * clp T a ∧ clp T a ≤ 4 * clp (4 * T) a := by
  have hT0 : 0 < T := by linarith
  have h4 : (4 * T)⁻¹ = T⁻¹ / 4 := by field_simp
  have i1 := inv_le_self' hT
  have i0 : 0 < T⁻¹ := inv_pos.2 hT0
  unfold clp
  rw [h4]
  constructor
  · refine max_le ?_ ?_
    · have := le_max_left T⁻¹ (min T a); linarith
    · rcases le_total a T with h | h
      · rw [min_eq_right h, min_eq_right (by linarith)]
        rcases le_total a 0 with h' | h'
        · have := le_max_left T⁻¹ a; linarith
        · have := le_max_right T⁻¹ a; linarith
      · rw [min_eq_left h, max_eq_right i1]; exact min_le_left _ _
  · refine max_le ?_ ?_
    · have := le_max_left (T⁻¹ / 4) (min (4 * T) a); linarith
    · have h5 : min T a ≤ max (T⁻¹ / 4) (min (4 * T) a) :=
        le_max_of_le_right (min_le_min (by linarith) le_rfl)
      have := le_max_left (T⁻¹ / 4) (min (4 * T) a)
      linarith

/-- Clamping preserves bounds on bilinear forms. -/
theorem bnd_clp {K T : ℝ} {M : MR n} {l : VR n} (hK : 0 ≤ K) (hT : 1 ≤ T) (hl : ∀ i, 0 < l i)
    (h0 : Bnd K M nsq) (h1 : Bnd K M (wq l)) : Bnd (n ^ 2 * K) M (wq fun i => clp T (l i)) := by
  refine bnd_of_entry fun i j => ?_
  rw [← show wq (fun _ : Fin n => (1 : ℝ)) = nsq from funext wq_one] at h0
  have a0 := h0.entry i j
  have a1 := h1.entry i j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_le_clp_mul hT (hl i) (hl j)) hK)
  rw [mul_min_of_nonneg _ _ hK]
  exact le_min (by simpa using a0) a1

/-! ### Eigenbases -/

/-- An orthogonal change of coordinates diagonalizing a frame. -/
structure Eig (F : Fr n) where
  U : MR n
  l : VR n
  UU : Uᵀ * U = 1
  UU' : U * Uᵀ = 1
  pos : ∀ i, 0 < l i
  eq : ∀ x, F.q x = wq l (U *ᵥ x)

theorem nsq_orth {U : MR n} (h : Uᵀ * U = 1) (x : VR n) : nsq (U *ᵥ x) = nsq x := by
  rw [nsq, ← dot_tmul, mulVec_mulVec, h, one_mulVec, nsq]

theorem exists_eig (F : Fr n) : Nonempty (Eig F) := by
  have hH := isHermitian_conjTranspose_mul_self F.A
  set V : MR n := (hH.eigenvectorUnitary : MR n) with hV
  have h1 : Vᵀ * V = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h2 : V * Vᵀ = 1 := mul_eq_one_comm.1 h1
  have h3 : F.Aᵀ * F.A = V * diagonal hH.eigenvalues * Vᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    have e : ∀ M : MR n, Mᴴ = Mᵀ := conjTranspose_eq_transpose_of_trivial
    rw [← e, ← e V]
    exact this
  have eq : ∀ x, F.q x = wq hH.eigenvalues (Vᵀ *ᵥ x) := fun x => by
    rw [Fr.q, nsq, ← dot_tmul, mulVec_mulVec, h3, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_comm, ← dot_tmul]
    simp only [wq, dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨⟨Vᵀ, hH.eigenvalues, by simpa using h2, by simpa using h1, fun i => ?_, eq⟩⟩
  have e : Vᵀ *ᵥ (V *ᵥ Pi.single i 1) = Pi.single i 1 := by rw [mulVec_mulVec, h1, one_mulVec]
  rw [← wq_single hH.eigenvalues i, ← e, ← eq]
  refine (F.q_nonneg _).lt_of_ne fun h => ?_
  have h0 : F.A *ᵥ (V *ᵥ Pi.single i 1) = 0 := dotProduct_self_eq_zero.1 h.symm
  have := congrArg (fun v => nsq (Vᵀ *ᵥ (F.B *ᵥ v))) h0
  simp only [F.B_A, e, nsq_single, mulVec_zero] at this
  simp [nsq] at this

namespace Eig
variable {F : Fr n} (E : Eig F)

/-- The frame with the same eigenbasis and weights `m`. -/
def fr (m : VR n) (hm : ∀ i, 0 < m i) : Fr n where
  A := diagonal (fun i => √(m i)) * E.U
  B := E.Uᵀ * diagonal (fun i => (√(m i))⁻¹)
  AB := by
    rw [mul_assoc, ← mul_assoc E.U, E.UU', one_mul, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hm i)).ne'
  BA := by
    rw [mul_assoc, ← mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => (√(m i))⁻¹ * √(m i)) = fun _ => 1 :=
      funext fun i => inv_mul_cancel₀ (Real.sqrt_pos.2 (hm i)).ne'
    rw [this, diagonal_one, one_mul, E.UU]

theorem nsq_diag (m : VR n) (x : VR n) :
    nsq (diagonal m *ᵥ x) = wq (fun i => m i ^ 2) x := by
  simp [nsq_eq, wq, mulVec_diagonal, mul_pow]

theorem q_fr (m : VR n) (hm : ∀ i, 0 < m i) (x : VR n) : (E.fr m hm).q x = wq m (E.U *ᵥ x) := by
  simp only [Fr.q, fr, ← mulVec_mulVec, nsq_diag]
  congr 1; ext i; exact Real.sq_sqrt (hm i).le

theorem d_fr (m : VR n) (hm : ∀ i, 0 < m i) (x : VR n) :
    (E.fr m hm).d x = wq (fun i => (m i)⁻¹) (E.U *ᵥ x) := by
  simp only [Fr.d, fr, transpose_mul, transpose_transpose, diagonal_transpose, ← mulVec_mulVec,
    nsq_diag]
  congr 1; ext i; rw [inv_pow, Real.sq_sqrt (hm i).le]

end Eig

/-- The dual form depends only on the form. -/
theorem Fr.d_eq_of_q_eq {F G : Fr n} (h : ∀ x, F.q x = G.q x) (ξ : VR n) : F.d ξ = G.d ξ := by
  have key : ∀ {F G : Fr n}, (∀ x, F.q x = G.q x) → G.d ξ ≤ F.d ξ := fun {F G} h => by
    set y := G.B *ᵥ (G.Bᵀ *ᵥ ξ)
    have hy : G.Aᵀ *ᵥ G.A *ᵥ y = ξ := by
      rw [G.A_B, mulVec_mulVec, ← transpose_mul, G.BA, transpose_one, one_mulVec]
    have h1 := F.dot_le ξ y
    have h2 := G.dot_dual y
    have h3 := G.d_dual y
    rw [hy] at h2 h3
    rw [h2, h y] at h1
    rw [h3]
    nlinarith [G.q_nonneg y, F.d_nonneg ξ]
  exact le_antisymm (key fun x => (h x).symm) (key h)

namespace Eig
variable {F : Fr n} (E : Eig F)

theorem U_Ut (x : VR n) : E.U *ᵥ E.Uᵀ *ᵥ x = x := by rw [mulVec_mulVec, E.UU', one_mulVec]
theorem Ut_U (x : VR n) : E.Uᵀ *ᵥ E.U *ᵥ x = x := by rw [mulVec_mulVec, E.UU, one_mulVec]

theorem d_eq (x : VR n) : F.d x = wq (fun i => (E.l i)⁻¹) (E.U *ᵥ x) := by
  rw [← E.d_fr E.l E.pos]
  exact Fr.d_eq_of_q_eq (fun x => by rw [E.q_fr, E.eq]) x

theorem bnd_iff {K : ℝ} {M : MR n} {m : VR n} :
    Bnd K M (fun x => wq m (E.U *ᵥ x)) ↔ Bnd K (E.U * M * E.Uᵀ) (wq m) := by
  constructor
  · intro h x y
    have := h (E.Uᵀ *ᵥ x) (E.Uᵀ *ᵥ y)
    simp only [E.U_Ut] at this
    rwa [← transpose_transpose E.U, bil_mul, transpose_transpose]
  · intro h x y
    have := h (E.U *ᵥ x) (E.U *ᵥ y)
    rwa [← transpose_transpose E.U, bil_mul, transpose_transpose, E.Ut_U, E.Ut_U] at this

theorem bnd_clp' {K T : ℝ} {M : MR n} {m : VR n} (hK : 0 ≤ K) (hT : 1 ≤ T) (hm : ∀ i, 0 < m i)
    (h0 : Bnd K M nsq) (h1 : Bnd K M fun x => wq m (E.U *ᵥ x)) :
    Bnd (n ^ 2 * K) M fun x => wq (fun i => clp T (m i)) (E.U *ᵥ x) := by
  rw [E.bnd_iff] at h1 ⊢
  have h2 : Bnd K (E.U * M * E.Uᵀ) nsq := by
    rw [← funext wq_one]
    refine E.bnd_iff.1 ?_
    simpa only [wq_one, nsq_orth E.UU] using h0
  exact bnd_clp hK hT hm h2 h1

/-- The scale at time `t`. -/
def sc (t : ℕ) : ℝ := 4 ^ t

theorem one_le_sc (t : ℕ) : 1 ≤ sc t := one_le_pow₀ (by norm_num)

open Classical in
/-- The clamped frame at time `t`. -/
def cl (t : ℕ) : Fr n :=
  if ∀ i, (sc t)⁻¹ ≤ E.l i ∧ E.l i ≤ sc t then F
  else E.fr (fun i => clp (sc t) (E.l i)) fun _ => clp_pos (one_le_sc t)

theorem q_cl (t : ℕ) : (E.cl t).q = fun x => wq (fun i => clp (sc t) (E.l i)) (E.U *ᵥ x) := by
  ext x
  unfold cl
  split_ifs with h
  · rw [E.eq]; congr 1; ext i; exact (clp_eq (one_le_sc t) (h i).1 (h i).2).symm
  · rw [q_fr]

theorem d_cl (t : ℕ) :
    (E.cl t).d = fun x => wq (fun i => clp (sc t) (E.l i)⁻¹) (E.U *ᵥ x) := by
  ext x
  simp only [clp_inv (one_le_sc t) (E.pos _)]
  rw [← E.d_fr _ fun _ => clp_pos (one_le_sc t)]
  exact Fr.d_eq_of_q_eq (fun x => by rw [E.q_fr, E.q_cl]) x

theorem cl_stop : ∃ t, ∀ t' ≥ t, E.cl t' = F := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (∑ i, (E.l i + (E.l i)⁻¹)) (by norm_num : (1 : ℝ) < 4)
  refine ⟨t, fun t' ht' => ite_eq_left fun i => ?_⟩
  have h1 : E.l i + (E.l i)⁻¹ ≤ ∑ i, (E.l i + (E.l i)⁻¹) :=
    Finset.single_le_sum (f := fun i => E.l i + (E.l i)⁻¹)
      (fun i _ => by have := E.pos i; positivity) (Finset.mem_univ i)
  have h2 : (4 : ℝ) ^ t ≤ sc t' := pow_le_pow_right₀ (by norm_num) ht'
  have := E.pos i
  have := inv_pos.2 this
  exact ⟨inv_le_of_inv_le₀ (E.pos i) (by linarith), by linarith⟩

theorem q_cl_zero (x : VR n) : (E.cl 0).q x = nsq x := by
  rw [q_cl]
  simp [sc, clp, wq_one, nsq_orth E.UU]

theorem q_cl_le (t : ℕ) (x : VR n) : (E.cl t).q x ≤ F.q x + nsq x := by
  rw [q_cl, E.eq, ← nsq_orth E.UU, ← wq_one]
  simp only [wq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul]
  gcongr
  have := clp_le_add (one_le_sc t) (E.pos i)
  have := inv_le_one_of_one_le₀ (one_le_sc t)
  linarith

theorem q_cl_step (t : ℕ) (x : VR n) :
    (E.cl (t + 1)).q x ≤ 4 * (E.cl t).q x ∧ (E.cl t).q x ≤ 4 * (E.cl (t + 1)).q x := by
  simp only [q_cl, show sc (t + 1) = 4 * sc t by rw [sc, sc, pow_succ']]
  exact ⟨wq_le (fun i => (clp_step (one_le_sc t)).1) _, wq_le (fun i => (clp_step (one_le_sc t)).2) _⟩

theorem bnd_cl {K : ℝ} {M : MR n} (hK : 0 ≤ K) (h0 : Bnd K M nsq) (h1 : Bnd K M F.q) (t : ℕ) :
    Bnd (n ^ 2 * K) M (E.cl t).q := by
  rw [q_cl]
  rw [funext E.eq] at h1
  exact E.bnd_clp' hK (one_le_sc t) E.pos h0 h1

theorem bnd_cl_d {K : ℝ} {M : MR n} (hK : 0 ≤ K) (h0 : Bnd K M nsq) (h1 : Bnd K M F.d) (t : ℕ) :
    Bnd (n ^ 2 * K) M (E.cl t).d := by
  rw [d_cl]
  rw [funext E.d_eq] at h1
  exact E.bnd_clp' hK (one_le_sc t) (fun i => inv_pos.2 (E.pos i)) h0 h1

theorem q_cl_upper (t : ℕ) (x y : VR n) :
    (E.cl t).q x ≤ 2 * (F.q y + sc t * nsq (x - y)) + (sc t)⁻¹ * nsq x := by
  have hT := one_le_sc t
  have hT0 : 0 < sc t := by linarith
  rw [q_cl, E.eq, ← nsq_orth E.UU, ← nsq_orth E.UU x, mulVec_sub, ← wq_one, ← wq_one]
  simp only [wq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl := E.pos i
  set u := (E.U *ᵥ x) i
  set v := (E.U *ᵥ y) i
  simp only [Pi.sub_apply]
  change clp (sc t) (E.l i) * u ^ 2 ≤ 2 * (E.l i * v ^ 2 + sc t * (1 * (u - v) ^ 2)) +
    (sc t)⁻¹ * (1 * u ^ 2)
  set m := min (sc t) (E.l i)
  have hm : 0 ≤ m := le_min hT0.le hl.le
  have a1 : clp (sc t) (E.l i) ≤ m + (sc t)⁻¹ :=
    max_le (by linarith) (by have := inv_pos.2 hT0; linarith)
  have a2 : u ^ 2 ≤ 2 * (v ^ 2 + (u - v) ^ 2) := by nlinarith [sq_nonneg (2 * v - u)]
  have a3 : m * u ^ 2 ≤ m * (2 * (v ^ 2 + (u - v) ^ 2)) := by gcongr
  have a4 : m * v ^ 2 ≤ E.l i * v ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have a5 : m * (u - v) ^ 2 ≤ sc t * (u - v) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have a6 := mul_le_mul_of_nonneg_right a1 (sq_nonneg u)
  nlinarith

theorem q_cl_lower (t : ℕ) (x : VR n) :
    (sc t)⁻¹ * nsq x ≤ (E.cl t).q x ∧ ∃ y, F.q y + sc t * nsq (x - y) ≤ (E.cl t).q x := by
  have hT := one_le_sc t
  rw [q_cl]; dsimp only
  constructor
  · rw [← nsq_orth E.UU, nsq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_clp hT) (sq_nonneg _)
  · generalize hu : E.U *ᵥ x = u
    refine ⟨E.Uᵀ *ᵥ fun i => if E.l i ≤ sc t then u i else 0, ?_⟩
    rw [E.eq, ← nsq_orth E.UU, mulVec_sub, E.U_Ut, hu, ← wq_one]
    simp only [wq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply]
    split_ifs with h
    · have : E.l i ≤ clp (sc t) (E.l i) := by rw [clp, min_eq_right h]; exact le_max_right _ _
      simpa using mul_le_mul_of_nonneg_right this (sq_nonneg (u i))
    · have : clp (sc t) (E.l i) = sc t := by
        rw [clp, min_eq_left (le_of_not_ge h), max_eq_right (inv_le_self' hT)]
      simp [this]

/-- Clamping is coarsely Lipschitz. -/
theorem q_cl_lip {G : Fr n} (E' : Eig G) {c : ℝ} (hc : 1 ≤ c) (h : ∀ x, F.q x ≤ c * G.q x)
    (t : ℕ) (x : VR n) : (E.cl t).q x ≤ 3 * c * (E'.cl t).q x := by
  obtain ⟨h1, y, h2⟩ := E'.q_cl_lower t x
  have h3 := E.q_cl_upper t x y
  have h4 := h y
  have h5 : 0 ≤ sc t * nsq (x - y) := mul_nonneg (by linarith [one_le_sc t]) (nsq_nonneg _)
  have h6 := (E'.cl t).q_nonneg x
  nlinarith

end Eig

end

end ReductionTheory
