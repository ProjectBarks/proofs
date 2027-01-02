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

public import HomologyGrowth.ReductionTheory.Comb

@[expose] public section

/-!
# Spectral calculus for symmetric matrices and the self-dual mean
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AcyclicityTheory.Iso

open Matrix ReductionTheory

noncomputable section

variable {n : ℕ}

/-! ### Basic matrix facts -/

theorem ext_mv {M N : MR n} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N :=
  toLin'.injective (LinearMap.ext h)

theorem ext_b {M N : MR n} (h : ∀ x y, bil M x y = bil N x y) : M = N := by
  ext i j; rw [← bil_single M, ← bil_single N, h]

theorem bil_t (M : MR n) (x y : VR n) : bil Mᵀ x y = bil M y x := by
  rw [bil, bil, mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

theorem bil_one (x y : VR n) : bil 1 x y = x ⬝ᵥ y := by rw [bil, one_mulVec]

theorem bil_l (M A : MR n) (x y : VR n) : bil (Aᵀ * M) x y = bil M (A *ᵥ x) y := by
  rw [bil, bil, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec,
    dotProduct_comm]

theorem bil_r (M A : MR n) (x y : VR n) : bil (M * A) x y = bil M x (A *ᵥ y) := by
  rw [bil, bil, mulVec_mulVec]

theorem bil_add (M N : MR n) (x y : VR n) : bil (M + N) x y = bil M x y + bil N x y := by
  rw [bil, add_mulVec, dotProduct_add]; rfl

theorem bil_sub (M N : MR n) (x y : VR n) : bil (M - N) x y = bil M x y - bil N x y := by
  rw [bil, sub_mulVec, dotProduct_sub]; rfl

theorem bil_smul (c : ℝ) (M : MR n) (x y : VR n) : bil (c • M) x y = c * bil M x y := by
  rw [bil, smul_mulVec, dotProduct_smul]; rfl

theorem bil_sum {ι : Type} (s : Finset ι) (M : ι → MR n) (x y : VR n) :
    bil (∑ i ∈ s, M i) x y = ∑ i ∈ s, bil (M i) x y := by
  rw [bil, sum_mulVec, dotProduct_sum]; rfl

/-- The quadratic form of a matrix. -/
def qf (G : MR n) (x : VR n) : ℝ := bil G x x

theorem qf_gram (A : MR n) (x : VR n) : qf (Aᵀ * A) x = nsq (A *ᵥ x) := by
  rw [qf, bil_r, bil, dotProduct_comm, dot_tmul]; rfl

theorem qf_one (x : VR n) : qf 1 x = nsq x := bil_one x x

theorem qf_diag (l : VR n) (x : VR n) : qf (diagonal l) x = wq l x := by
  simp only [qf, bil, wq, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem qf_congr (G P : MR n) (x : VR n) : qf (Pᵀ * G * P) x = qf G (P *ᵥ x) := bil_mul _ _ _ _ _

theorem qf_smul (c : ℝ) (G : MR n) (x : VR n) : qf (c • G) x = c * qf G x := bil_smul _ _ _ _
theorem qf_add (G H : MR n) (x : VR n) : qf (G + H) x = qf G x + qf H x := bil_add _ _ _ _
theorem qf_sub (G H : MR n) (x : VR n) : qf (G - H) x = qf G x - qf H x := bil_sub _ _ _ _

theorem symm_bil {G : MR n} (h : Gᵀ = G) (x y : VR n) : bil G x y = bil G y x := by
  rw [← bil_t, h]

theorem qf_addv {G : MR n} (h : Gᵀ = G) (x y : VR n) :
    qf G (x + y) = qf G x + 2 * bil G x y + qf G y := by
  have := symm_bil h y x
  simp only [qf, bil, mulVec_add, dotProduct_add, add_dotProduct] at *
  linarith

/-- Symmetric matrices are determined by their quadratic forms. -/
theorem ext_qf {G H : MR n} (hG : Gᵀ = G) (hH : Hᵀ = H) (h : ∀ x, qf G x = qf H x) : G = H :=
  ext_b fun x y => by
    have := h (x + y); rw [qf_addv hG, qf_addv hH, h, h] at this; linarith

theorem nsq_pos {x : VR n} (hx : x ≠ 0) : 0 < nsq x :=
  (nsq_nonneg x).lt_of_ne fun h => hx (dotProduct_self_eq_zero.1 h.symm)

theorem nsq_add (x y : VR n) : nsq (x + y) = nsq x + 2 * (x ⬝ᵥ y) + nsq y := by
  simp only [nsq, dotProduct_add, add_dotProduct, dotProduct_comm y x]; ring

theorem nsq_sub (x y : VR n) : nsq (x - y) = nsq x - 2 * (x ⬝ᵥ y) + nsq y := by
  simp only [nsq, dotProduct_sub, sub_dotProduct, dotProduct_comm y x]; ring

theorem nsq_smul (c : ℝ) (x : VR n) : nsq (c • x) = c ^ 2 * nsq x := by
  simp [nsq]; ring

/-! ### Frames and Gram matrices -/

/-- The Gram matrix of a frame. -/
def gr (F : Fr n) : MR n := F.Aᵀ * F.A
/-- The inverse Gram matrix. -/
def gri (F : Fr n) : MR n := F.B * F.Bᵀ

theorem qf_gr (F : Fr n) (x : VR n) : qf (gr F) x = F.q x := qf_gram _ _
theorem qf_gri (F : Fr n) (x : VR n) : qf (gri F) x = F.d x := by
  have := qf_gram F.Bᵀ x
  rwa [transpose_transpose] at this

theorem gr_t (F : Fr n) : (gr F)ᵀ = gr F := by simp [gr]
theorem gri_t (F : Fr n) : (gri F)ᵀ = gri F := by simp [gri]

theorem gr_gri (F : Fr n) : gr F * gri F = 1 := by
  rw [gr, gri, mul_assoc, ← mul_assoc F.A, F.AB, one_mul, ← transpose_mul, F.BA, transpose_one]
theorem gri_gr (F : Fr n) : gri F * gr F = 1 := mul_eq_one_comm.1 (gr_gri F)

theorem gr_eq {F G : Fr n} (h : ∀ x, F.q x = G.q x) : gr F = gr G :=
  ext_qf (gr_t F) (gr_t G) fun x => by rw [qf_gr, qf_gr, h]

theorem gri_eq {F G : Fr n} (h : gr F = gr G) : gri F = gri G := by
  rw [← mul_one (gri F), ← gr_gri G, ← h, ← mul_assoc, gri_gr, one_mul]

theorem q_pos (F : Fr n) {x : VR n} (hx : x ≠ 0) : 0 < F.q x :=
  nsq_pos fun h => hx (by rw [← F.B_A x, h, mulVec_zero])

/-- An operator in the coordinates of a frame. -/
def cj (F : Fr n) (A : MR n) : MR n := F.A * A * F.B
/-- A bilinear form in the coordinates of a frame. -/
def cf (F : Fr n) (G : MR n) : MR n := F.Bᵀ * G * F.B

theorem cj_mul (F : Fr n) (A B : MR n) : cj F (A * B) = cj F A * cj F B := by
  simp only [cj, mul_assoc]; rw [← mul_assoc F.B, F.BA, one_mul]

theorem cj_one (F : Fr n) : cj F 1 = 1 := by rw [cj, mul_one, F.AB]

theorem cj_inj (F : Fr n) {A B : MR n} (h : cj F A = cj F B) : A = B := by
  have e : ∀ A, F.B * cj F A * F.A = A := fun A => by
    simp only [cj, ← mul_assoc, F.BA, one_mul]; rw [mul_assoc, F.BA, mul_one]
  rw [← e A, h, e]

theorem cj_mv (F : Fr n) (A : MR n) (x : VR n) : cj F A *ᵥ F.A *ᵥ x = F.A *ᵥ A *ᵥ x := by
  rw [cj, ← mulVec_mulVec, F.B_A, mulVec_mulVec]

theorem cf_gr (F : Fr n) : cf F (gr F) = 1 := by
  rw [cf, gr, ← mul_assoc, ← transpose_mul, F.AB, transpose_one, one_mul, F.AB]

theorem cf_back (F : Fr n) (G : MR n) : F.Aᵀ * cf F G * F.A = G := by
  rw [cf, ← mul_assoc, ← mul_assoc, ← transpose_mul, F.BA, transpose_one, one_mul, mul_assoc,
    F.BA, mul_one]

theorem back_cf (F : Fr n) (G : MR n) : cf F (F.Aᵀ * G * F.A) = G := cf_back F.inv G

theorem cf_inj (F : Fr n) {G H : MR n} (h : cf F G = cf F H) : G = H := by
  rw [← cf_back F G, h, cf_back]

theorem cf_t (F : Fr n) (G : MR n) : (cf F G)ᵀ = cf F Gᵀ := by simp [cf, mul_assoc]

theorem qf_cf (F : Fr n) (G : MR n) (x : VR n) : qf (cf F G) (F.A *ᵥ x) = qf G x := by
  rw [cf, qf_congr, F.B_A]

theorem bil_cf (F : Fr n) (G : MR n) (x y : VR n) :
    bil (cf F G) (F.A *ᵥ x) (F.A *ᵥ y) = bil G x y := by
  rw [cf, bil_mul, F.B_A, F.B_A]

/-- `B` is the adjoint of `A` for the form `G`. -/
def Adj (G A B : MR n) : Prop := Aᵀ * G = G * B

theorem cf_adj_l (F : Fr n) (G A : MR n) : cf F (Aᵀ * G) = (cj F A)ᵀ * cf F G := by
  simp only [cf, cj, transpose_mul, mul_assoc]
  rw [← mul_assoc F.Aᵀ, ← transpose_mul, F.BA, transpose_one, one_mul]

theorem cf_adj_r (F : Fr n) (G A : MR n) : cf F (G * A) = cf F G * cj F A := by
  simp only [cf, cj, mul_assoc]; rw [← mul_assoc F.B, F.BA, one_mul]

theorem adj_cf (F : Fr n) (G A B : MR n) : Adj (cf F G) (cj F A) (cj F B) ↔ Adj G A B := by
  rw [Adj, Adj, ← cf_adj_l, ← cf_adj_r]; exact ⟨cf_inj F, congrArg _⟩

theorem adj_gr (F : Fr n) (A B : MR n) : Adj (gr F) A B ↔ (cj F A)ᵀ = cj F B := by
  rw [← adj_cf F, cf_gr, Adj, mul_one, one_mul]

theorem Adj.symm {G A B : MR n} (hG : Gᵀ = G) (h : Adj G A B) : Adj G B A := by
  have := congrArg transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, hG] at this
  exact this.symm

theorem Adj.bil {G A B : MR n} (h : Adj G A B) (x y : VR n) :
    bil G (A *ᵥ x) y = bil G x (B *ᵥ y) := by rw [← bil_l, ← bil_r, h]

theorem adj_of_bil {G A B : MR n} (h : ∀ x y, bil G (A *ᵥ x) y = bil G x (B *ᵥ y)) :
    Adj G A B := ext_b fun x y => by rw [bil_l, bil_r, h]

/-! ### Spectral decompositions -/

/-- An orthogonal diagonalization `H = Uᵀ diag(l) U`. -/
structure Spec (H : MR n) where
  U : MR n
  l : VR n
  UU : Uᵀ * U = 1
  UU' : U * Uᵀ = 1
  eq : Uᵀ * diagonal l * U = H

theorem isHerm {H : MR n} (h : Hᵀ = H) : H.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, h]

theorem nonempty_spec {H : MR n} (h : Hᵀ = H) : Nonempty (Spec H) := by
  have hH := isHerm h
  set V : MR n := (hH.eigenvectorUnitary : MR n) with hV
  have h1 : Vᵀ * V = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h2 : V * Vᵀ = 1 := mul_eq_one_comm.1 h1
  refine ⟨⟨Vᵀ, hH.eigenvalues, by simpa using h2, by simpa using h1, ?_⟩⟩
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  have e : ∀ M : MR n, Mᴴ = Mᵀ := conjTranspose_eq_transpose_of_trivial
  rw [transpose_transpose]
  conv_rhs => rw [this]
  rw [star_eq_conjTranspose, e]; rfl

/-- If `X` intertwines `diag l` and `diag m`, it intertwines their images under `f`. -/
theorem intertw {X : MR n} {l m : VR n} (h : diagonal l * X = X * diagonal m) (f : ℝ → ℝ) :
    diagonal (fun i => f (l i)) * X = X * diagonal (fun i => f (m i)) := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [diagonal_mul, mul_diagonal] at *
  by_cases h0 : X i j = 0
  · simp [h0]
  · have : l i = m j := mul_right_cancel₀ h0 (by rw [this, mul_comm])
    rw [this, mul_comm]

namespace Spec
variable {H : MR n} (E : Spec H)

/-- Functional calculus. -/
def dg (m : VR n) : MR n := E.Uᵀ * diagonal m * E.U

def fn (f : ℝ → ℝ) : MR n := E.dg fun i => f (E.l i)

theorem dg_mul (a b : VR n) : E.dg a * E.dg b = E.dg fun i => a i * b i := by
  rw [dg, dg, dg, ← diagonal_mul_diagonal]
  simp only [mul_assoc]; rw [← mul_assoc E.U, E.UU', one_mul]

theorem dg_one : E.dg (fun _ => 1) = 1 := by rw [dg, diagonal_one, mul_one, E.UU]

theorem dg_const (c : ℝ) : E.dg (fun _ => c) = c • (1 : MR n) := by
  rw [← E.dg_one, dg, dg, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  congr 3; ext; simp

theorem dg_add (a b : VR n) : E.dg a + E.dg b = E.dg fun i => a i + b i := by
  rw [dg, dg, dg, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

theorem dg_sub (a b : VR n) : E.dg a - E.dg b = E.dg fun i => a i - b i := by
  rw [dg, dg, dg, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

theorem dg_smul (c : ℝ) (a : VR n) : c • E.dg a = E.dg fun i => c * a i := by
  rw [dg, dg, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl

theorem dg_t (a : VR n) : (E.dg a)ᵀ = E.dg a := by simp [dg, mul_assoc]

theorem self : E.dg E.l = H := E.eq

theorem fn_id : E.fn id = H := E.eq

theorem fn_mul (f g : ℝ → ℝ) : E.fn f * E.fn g = E.fn fun t => f t * g t := E.dg_mul _ _

theorem fn_congr {f g : ℝ → ℝ} (h : ∀ i, f (E.l i) = g (E.l i)) : E.fn f = E.fn g := by
  rw [fn, fn, funext h]

theorem fn_const (c : ℝ) : E.fn (fun _ => c) = c • (1 : MR n) := E.dg_const c

theorem fn_one : E.fn (fun _ => 1) = 1 := E.dg_one

theorem qf_dg (a : VR n) (x : VR n) : qf (E.dg a) x = wq a (E.U *ᵥ x) := by
  rw [dg, qf_congr, qf_diag]

theorem qf_self (x : VR n) : qf H x = wq E.l (E.U *ᵥ x) := by rw [← qf_dg, self]

theorem nsq_U (x : VR n) : nsq (E.U *ᵥ x) = nsq x := nsq_orth E.UU x

theorem U_Ut (x : VR n) : E.U *ᵥ E.Uᵀ *ᵥ x = x := by rw [mulVec_mulVec, E.UU', one_mulVec]

theorem dg_eig (a : VR n) (i : Fin n) :
    E.dg a *ᵥ E.Uᵀ *ᵥ Pi.single i 1 = a i • E.Uᵀ *ᵥ Pi.single i 1 := by
  rw [dg, ← mulVec_mulVec, E.U_Ut, ← mulVec_mulVec, ← mulVec_smul]
  congr 1; ext j; by_cases h : j = i <;> simp [h, mulVec_diagonal]

theorem qf_dg_eig (a : VR n) (i : Fin n) : qf (E.dg a) (E.Uᵀ *ᵥ Pi.single i 1) = a i := by
  rw [qf_dg, E.U_Ut, wq_single]

theorem nsq_eig (i : Fin n) : nsq (E.Uᵀ *ᵥ Pi.single i 1) = 1 := by
  rw [← E.nsq_U, E.U_Ut, nsq_single]

theorem eig_ne (i : Fin n) : E.Uᵀ *ᵥ Pi.single i 1 ≠ 0 := fun h => by
  have := E.nsq_eig i; rw [h] at this; simp [nsq] at this

theorem l_eig (i : Fin n) : qf H (E.Uᵀ *ᵥ Pi.single i 1) = E.l i := by
  rw [← E.qf_dg_eig E.l, self]

theorem eigvec (i : Fin n) : H *ᵥ E.Uᵀ *ᵥ Pi.single i 1 = E.l i • E.Uᵀ *ᵥ Pi.single i 1 := by
  rw [← E.dg_eig, self]

/-- Intertwiners pass to the functional calculus. -/
theorem fn_intertw {H' : MR n} (E' : Spec H') {X : MR n} (h : H * X = X * H') (f : ℝ → ℝ) :
    E.fn f * X = X * E'.fn f := by
  have h1 : diagonal E.l * (E.U * X * E'.Uᵀ) = (E.U * X * E'.Uᵀ) * diagonal E'.l := by
    have h0 : E.dg E.l * X = X * E'.dg E'.l := by rwa [self, self]
    have := congrArg (fun M => E.U * M * E'.Uᵀ) h0
    simp only [dg] at this
    simpa only [mul_assoc, ← mul_assoc E.U E.Uᵀ, E.UU', E'.UU', one_mul, mul_one] using this
  have := congrArg (fun M => E.Uᵀ * M * E'.U) (intertw h1 f)
  simpa only [fn, dg, mul_assoc, ← mul_assoc E.Uᵀ E.U, E.UU, E'.UU, one_mul, mul_one] using this

theorem fn_comm {X : MR n} (h : H * X = X * H) (f : ℝ → ℝ) : E.fn f * X = X * E.fn f :=
  E.fn_intertw E h f

/-- The frame with Gram matrix `dg m`. -/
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

theorem gr_fr (m : VR n) (hm : ∀ i, 0 < m i) : gr (E.fr m hm) = E.dg m := by
  simp only [gr, fr, dg, transpose_mul, diagonal_transpose, mul_assoc]
  rw [← mul_assoc (diagonal _), diagonal_mul_diagonal]
  congr 3; ext i; exact Real.mul_self_sqrt (hm i).le

end Spec

/-! ### Positive definite matrices -/

/-- Positive definiteness. -/
def PD (G : MR n) : Prop := Gᵀ = G ∧ ∀ x, x ≠ 0 → 0 < qf G x

theorem pd_gr (F : Fr n) : PD (gr F) := ⟨gr_t F, fun x hx => qf_gr F x ▸ q_pos F hx⟩

theorem PD.exists_fr {G : MR n} (h : PD G) : ∃ F : Fr n, gr F = G := by
  obtain ⟨E⟩ := nonempty_spec h.1
  exact ⟨E.fr E.l fun i => E.l_eig i ▸ h.2 _ (E.eig_ne i), by rw [Spec.gr_fr, E.self]⟩

/-- Loewner order. -/
def Lo (G H : MR n) : Prop := ∀ x, qf G x ≤ qf H x

/-- If every eigenvalue of a symmetric matrix is nonnegative, so is the form. -/
theorem nonneg_of_eig {H : MR n} (h : Hᵀ = H)
    (H' : ∀ (x : VR n) (μ : ℝ), x ≠ 0 → H *ᵥ x = μ • x → 0 ≤ μ) (x : VR n) : 0 ≤ qf H x := by
  obtain ⟨E⟩ := nonempty_spec h
  rw [E.qf_self]
  exact wq_nonneg (fun i => H' _ _ (E.eig_ne i) (E.eigvec i)) _

/-- Monotonicity of the square root. -/
theorem lo_of_sq {X Y : MR n} (hX : Xᵀ = X) (hY : Yᵀ = Y) (hX0 : ∀ x, 0 ≤ qf X x)
    (hY0 : PD Y) (h : ∀ x, nsq (X *ᵥ x) ≤ nsq (Y *ᵥ x)) : Lo X Y := by
  intro x
  have := nonneg_of_eig (H := Y - X) (by rw [transpose_sub, hX, hY]) (fun v μ hv e => ?_) x
  · rw [qf_sub] at this; linarith
  by_contra hμ
  push Not at hμ
  have h1 := h v
  have h2 : nsq (Y *ᵥ v) - nsq (X *ᵥ v) = ((Y + X) *ᵥ v) ⬝ᵥ ((Y - X) *ᵥ v) := by
    simp only [nsq, add_mulVec, sub_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub,
      sub_dotProduct, dotProduct_comm (X *ᵥ v) (Y *ᵥ v)]; ring
  rw [e, dotProduct_smul, dotProduct_comm, smul_eq_mul] at h2
  change _ = μ * qf (Y + X) v at h2
  rw [qf_add] at h2
  have := hY0.2 v hv
  have := hX0 v
  nlinarith

end

end AcyclicityTheory.Iso
