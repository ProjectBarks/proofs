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
public import DegreeSixKernel.CountCover.Cnt.Frame
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Perturbation of the real eigenvalue

Explicit bounds, in normalized coordinates, replacing the compactness and analyticity
arguments in the proof of Proposition 18.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CountCover.Cnt

open Matrix hiding J
open CountCover.Sg

noncomputable section
/-- The admissible spectra in normalized coordinates. -/
structure Spec (l a b : ℝ) : Prop where
  l1 : -(1 / 10) ≤ l
  l2 : l ≤ 11 / 10
  a1 : 3 / 4 ≤ a - l
  a2 : a - l ≤ 5 / 4
  b1 : 3 / 4 ≤ b
  b2 : b ≤ 5 / 4

theorem Spec.bpos {l a b : ℝ} (h : Spec l a b) : 0 < b := by linarith [h.b1]

theorem Spec.half_le {l a b : ℝ} (h : Spec l a b) (z : ℝ) : 1 / 2 ≤ (z - a) ^ 2 + b ^ 2 := by
  nlinarith [h.b1, sq_nonneg (z - a)]

theorem Spec.abs_l {l a b : ℝ} (h : Spec l a b) : |l| ≤ 2 :=
  abs_le.2 ⟨by linarith [h.l1], by linarith [h.l2]⟩

/-! ### Frames -/

/-- The first column. -/
def c0 (F : Mat3 ℝ) : Vec3 ℝ := fun i => F i 0

/-- The rank one matrix `y yᵀ`. -/
def rk (y : Vec3 ℝ) : Mat3 ℝ := vecMulVec y y

theorem rk_apply (y : Vec3 ℝ) (i j : Fin 3) : rk y i j = y i * y j := rfl

theorem rk_mv (E : Mat3 ℝ) (y : Vec3 ℝ) : rk (E *ᵥ y) = E * rk y * Eᵀ := by
  ext i j
  simp only [rk_apply, mv_eq, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]; ring

theorem c0_mul (E F : Mat3 ℝ) : c0 (E * F) = E *ᵥ c0 F := by
  ext i; rw [mv_eq, c0, Matrix.mul_apply, Fin.sum_univ_three]; rfl

theorem c0_one : c0 1 = ![1, 0, 0] := by ext i; fin_cases i <;> rfl

theorem bnd_rk_iff {u : Vec3 ℝ} {δ : ℝ} : Bnd δ (rk u - rk (c0 1)) ↔
    |u 0 * u 0 - 1| ≤ δ ∧ |u 0 * u 1| ≤ δ ∧ |u 0 * u 2| ≤ δ ∧ |u 1 * u 1| ≤ δ ∧
      |u 1 * u 2| ≤ δ ∧ |u 2 * u 2| ≤ δ := by
  have e : rk u - rk (c0 1) = !![u 0 * u 0 - 1, u 0 * u 1, u 0 * u 2;
      u 0 * u 1, u 1 * u 1, u 1 * u 2; u 0 * u 2, u 1 * u 2, u 2 * u 2] := by
    ext i j; rw [c0_one]; fin_cases i <;> fin_cases j <;> simp [rk_apply] <;> ring
  rw [e]
  constructor
  · intro h; exact ⟨h 0 0, h 0 1, h 0 2, h 1 1, h 1 2, h 2 2⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i j
    fin_cases i <;> fin_cases j <;> assumption

theorem mv_inv (F : SL) (v : Vec3 ℝ) : mat F *ᵥ (mat F⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mat_mul_inv, one_mulVec]

theorem inv_mv (F : SL) (v : Vec3 ℝ) : mat F⁻¹ *ᵥ (mat F *ᵥ v) = v := by
  rw [mulVec_mulVec, mat_inv_mul, one_mulVec]

theorem D_mv (v : Vec3 ℝ) : D *ᵥ v = ![-v 0, v 1, -v 2] := by
  ext i; rw [mv_eq]; fin_cases i <;> simp [D]

theorem bf_D (u v : Vec3 ℝ) : bf D u v = -(u 0 * v 0) + u 1 * v 1 - u 2 * v 2 := by
  rw [bf_eq]; simp [D]; ring

theorem mdl_mv (l a b : ℝ) (v : Vec3 ℝ) :
    mdl l a b *ᵥ v = ![-l * v 0, a * v 1 - b * v 2, -b * v 1 - a * v 2] := by
  ext i; rw [mv_eq]; fin_cases i <;> simp [mdl] <;> ring

theorem det_D_sub (l a b z : ℝ) : (z • D - mdl l a b).det = cub l a b z := by
  simp [D, mdl, det_fin_three, cub]; ring

theorem bnd_mdl {l a b : ℝ} (h : Spec l a b) : Bnd 3 (mdl l a b) := by
  obtain ⟨l1, l2, a1, a2, b1, b2⟩ := h
  intro i j; rw [abs_le]
  fin_cases i <;> fin_cases j <;> simp [mdl] <;> constructor <;> linarith

theorem bnd_pb {c d : ℝ} {E A : Mat3 ℝ} (hE : Bnd c E) (hA : Bnd d A) :
    Bnd (9 * (c ^ 2 * d)) (pb E A) :=
  bnd_mono (bnd_mul (bnd_mul (bnd_tr hE) hA) hE) (le_of_eq (by ring))

theorem bnd_mv {c d : ℝ} {E : Mat3 ℝ} {v : Vec3 ℝ} (hE : Bnd c E) (hv : ∀ i, |v i| ≤ d)
    (i : Fin 3) : |(E *ᵥ v) i| ≤ 3 * (c * d) := by
  rw [mv_eq]
  exact (abs_sum3 (abs_mul_le' (hE i 0) (hv 0)) (abs_mul_le' (hE i 1) (hv 1))
    (abs_mul_le' (hE i 2) (hv 2))).trans (le_of_eq (by ring))

theorem bnd_sub {c d : ℝ} {A B : Mat3 ℝ} (hA : Bnd c A) (hB : Bnd d B) : Bnd (c + d) (A - B) :=
  fun i j => (abs_sub _ _).trans (add_le_add (hA i j) (hB i j))

theorem bf_le {c d : ℝ} {A : Mat3 ℝ} {u v : Vec3 ℝ} (hA : Bnd c A) (hu : ∀ i, |u i| ≤ d)
    (hv : ∀ i, |v i| ≤ d) : |bf A u v| ≤ 9 * (d ^ 2 * c) := by
  rw [bf_eq]
  exact (abs_sum3 (abs_mul_le' (hu 0) (mv_eq A v 0 ▸ bnd_mv hA hv 0))
    (abs_mul_le' (hu 1) (mv_eq A v 1 ▸ bnd_mv hA hv 1))
    (abs_mul_le' (hu 2) (mv_eq A v 2 ▸ bnd_mv hA hv 2))).trans (le_of_eq (by ring))

variable {M M' : Mat3 ℝ} {l a b l' a' b' : ℝ} {F F' : SL}

theorem Frm.chi (h : Frm M l a b F) (z : ℝ) : chi M z = cub l a b z := by
  rw [Cnt.chi, ← det_pb F, pb_sub, pb_smul, h.form, h.model, det_D_sub]

theorem Frm.eq (h : Frm M l a b F) : M = pb (mat F⁻¹) (mdl l a b) := (pb_inv_of h.model).symm

theorem Frm.pull (h : Frm M l a b F) {g : SL} (hg : pb (mat g) J = J) :
    Frm (pb (mat g) M) l a b (g⁻¹ * F) :=
  ⟨by rw [pb_mul, pb_inv_of hg, h.form], by rw [pb_mul, pb_inv_cancel, h.model]⟩

theorem Frm.shift (h : Frm M l a b F) (c : ℝ) : Frm (M + c • J) (l + c) (a + c) b F :=
  ⟨h.form, by
    rw [pb_add, pb_smul, h.form, h.model]; ext i j
    fin_cases i <;> fin_cases j <;> simp [D, mdl] <;> ring⟩

theorem Frm.smul (h : Frm M l a b F) (c : ℝ) : Frm (c • M) (c * l) (c * a) (c * b) F :=
  ⟨h.form, by
    rw [pb_smul, h.model]; ext i j
    fin_cases i <;> fin_cases j <;> simp [mdl]⟩

theorem mv_pb (E A : Mat3 ℝ) (v : Vec3 ℝ) : pb E A *ᵥ v = Eᵀ *ᵥ (A *ᵥ (E *ᵥ v)) := by
  simp only [pb, mulVec_mulVec, Matrix.mul_assoc]

theorem mv_inj (F : SL) {u v : Vec3 ℝ} (h : (mat F)ᵀ *ᵥ u = (mat F)ᵀ *ᵥ v) : u = v := by
  have := congrArg ((mat F⁻¹)ᵀ *ᵥ ·) h
  simpa only [mulVec_mulVec, ← transpose_mul, mat_mul_inv, transpose_one, one_mulVec] using this

theorem c0_eq (F : Mat3 ℝ) : c0 F = F *ᵥ c0 1 := by rw [← c0_mul, Matrix.mul_one]

/-- Eigenvectors in the coordinates of a frame. -/
theorem eig_iff (h : Frm M l a b F) (N : Mat3 ℝ) (u : Vec3 ℝ) (z : ℝ) :
    N *ᵥ (mat F *ᵥ u) = z • J *ᵥ (mat F *ᵥ u) ↔ pb (mat F) N *ᵥ u = z • D *ᵥ u := by
  rw [← h.form, mv_pb, mv_pb, ← mulVec_smul (mat F)ᵀ]
  exact ⟨fun e => congrArg _ e, mv_inj F⟩

theorem Frm.eig (h : Frm M l a b F) : M *ᵥ c0 (mat F) = l • J *ᵥ c0 (mat F) := by
  rw [c0_eq, eig_iff h, h.model, c0_one, D_mv, mdl_mv]; ext i; fin_cases i <;> simp

theorem Frm.norm (h : Frm M l a b F) : bf J (c0 (mat F)) (c0 (mat F)) = -1 := by
  rw [c0_eq, ← bf_pb, h.form, c0_one, bf_D]; simp

theorem Frm.bf00 (h : Frm M l a b F) (N : Mat3 ℝ) :
    bf N (c0 (mat F)) (c0 (mat F)) = pb (mat F) N 0 0 := by
  rw [c0_eq, ← bf_pb, c0_one, bf_eq]; simp

/-- The eigenvector of `F'` in the coordinates of `F`. -/
theorem eig_in (h : Frm M l a b F) (h' : Frm M' l' a' b' F') :
    pb (mat F) M' *ᵥ c0 (mat (F⁻¹ * F')) = l' • D *ᵥ c0 (mat (F⁻¹ * F')) ∧
      bf D (c0 (mat (F⁻¹ * F'))) (c0 (mat (F⁻¹ * F'))) = -1 := by
  have e : mat F *ᵥ c0 (mat (F⁻¹ * F')) = c0 (mat F') := by
    rw [mat_mul, c0_mul, mv_inv]
  rw [← eig_iff h, ← h.form, bf_pb, e]
  exact ⟨h'.eig, h'.norm⟩

theorem rk_in (F F' : SL) :
    rk (c0 (mat F')) = mat F * rk (c0 (mat (F⁻¹ * F'))) * (mat F)ᵀ := by
  rw [← rk_mv, mat_mul, c0_mul, mv_inv]

/-! ### Scalar estimates -/

/-- The determinant of a perturbation of `l D - mdl`. -/
theorem det_pert_le {p b δ v0 v1 v2 v3 v4 v5 : ℝ} (hp : |p| ≤ 2) (hb : |b| ≤ 2) (hδ : δ ≤ 1)
    (h0 : |v0| ≤ δ) (h1 : |v1| ≤ δ) (h2 : |v2| ≤ δ) (h3 : |v3| ≤ δ) (h4 : |v4| ≤ δ)
    (h5 : |v5| ≤ δ) :
    |(-v0) * ((-p - v3) * (p - v5)) - (-v0) * (b - v4) * (b - v4) - (-v1) * (-v1) * (p - v5) +
      (-v1) * (b - v4) * (-v2) + (-v2) * (-v1) * (b - v4) - (-v2) * (-p - v3) * (-v2)| ≤
      40 * δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h0
  have A : |-p - v3| ≤ 3 := (abs_sub _ _).trans (by rw [abs_neg]; linarith)
  have B : |p - v5| ≤ 3 := (abs_sub _ _).trans (by linarith)
  have C : |b - v4| ≤ 3 := (abs_sub _ _).trans (by linarith)
  have n0 : |-v0| ≤ δ := by rwa [abs_neg]
  have n1 : |-v1| ≤ δ := by rwa [abs_neg]
  have n2 : |-v2| ≤ δ := by rwa [abs_neg]
  have m1 : |-v1| ≤ 1 := n1.trans hδ
  have m2 : |-v2| ≤ 1 := n2.trans hδ
  have e1 := abs_mul_le' n0 (abs_mul_le' A B)
  have e2 := abs_mul_le' (abs_mul_le' n0 C) C
  have e3 := abs_mul_le' (abs_mul_le' n1 m1) B
  have e4 := abs_mul_le' (abs_mul_le' n1 C) m2
  have e5 := abs_mul_le' (abs_mul_le' n2 m1) C
  have e6 := abs_mul_le' (abs_mul_le' n2 A) m2
  have := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add e1 e2)) e3)) e4)) e5)) e6)
  linarith

/-- Solving the `2 × 2` block. -/
theorem solve2 {q b x y r s : ℝ} (hq : 1 / 2 ≤ q) (hb : 3 / 4 ≤ b)
    (h1 : q * x - b * y = r) (h2 : -b * x - q * y = s) :
    |x| ≤ 2 * (|r| + |s|) ∧ |y| ≤ 2 * (|r| + |s|) := by
  set n := q ^ 2 + b ^ 2 with hn
  have hn0 : 0 < n := by positivity
  have qn : |q| ≤ 2 * n := by rw [abs_of_pos (by linarith)]; nlinarith
  have bn : |b| ≤ 2 * n := by rw [abs_of_pos (by linarith)]; nlinarith
  have ex : n * x = q * r - b * s := by rw [← h1, ← h2, hn]; ring
  have ey : n * y = -(b * r) - q * s := by rw [← h1, ← h2, hn]; ring
  have key : ∀ {x A B : ℝ}, n * x = A - B → |A| ≤ 2 * n * |r| → |B| ≤ 2 * n * |s| →
      |x| ≤ 2 * (|r| + |s|) := fun {x A B} e hA hB => by
    refine le_of_mul_le_mul_left ?_ hn0
    rw [← abs_of_pos hn0, ← abs_mul, e, abs_of_pos hn0]
    exact (abs_sub _ _).trans (by linarith)
  exact ⟨key ex (abs_mul_le' qn le_rfl) (abs_mul_le' bn le_rfl),
    key ey (by rw [abs_neg]; exact abs_mul_le' bn le_rfl) (abs_mul_le' qn le_rfl)⟩

/-- A priori control of the perturbed eigenvector. -/
theorem pert_aux {u0 u1 u2 δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hn : u0 ^ 2 - u1 ^ 2 + u2 ^ 2 = 1)
    (h1 : |u1| ≤ 4 * (δ * (|u0| + |u1| + |u2|))) (h2 : |u2| ≤ 4 * (δ * (|u0| + |u1| + |u2|))) :
    1 / 2 ≤ |u0| ∧ |u0| ≤ 2 ∧ |u1| ≤ 12 * δ ∧ |u2| ≤ 12 * δ := by
  have s0 : u0 ^ 2 = |u0| ^ 2 := (sq_abs _).symm
  have s1 : u1 ^ 2 = |u1| ^ 2 := (sq_abs _).symm
  have s2 : u2 ^ 2 = |u2| ^ 2 := (sq_abs _).symm
  rw [s0, s1, s2] at hn
  have p0 := abs_nonneg u0; have p1 := abs_nonneg u1; have p2 := abs_nonneg u2
  generalize |u0| = x at *; generalize |u1| = y at *; generalize |u2| = z at *
  have hS := mul_le_mul_of_nonneg_right hδ (show 0 ≤ x + y + z by positivity)
  have y1 : y ≤ x / 100 := by linarith
  have z1 : z ≤ x / 100 := by linarith
  have y2 : y ^ 2 ≤ (x / 100) ^ 2 := pow_le_pow_left₀ p1 y1 2
  have z2 : z ^ 2 ≤ (x / 100) ^ 2 := pow_le_pow_left₀ p2 z1 2
  have x1 : 1 / 2 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg z]
  have x2 : x ≤ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have := mul_le_mul_of_nonneg_left (show x + y + z ≤ 3 by linarith) hδ0
  exact ⟨x1, x2, by linarith, by linarith⟩

theorem row_le {δ a b c x y z : ℝ} (ha : |a| ≤ δ) (hb : |b| ≤ δ) (hc : |c| ≤ δ) :
    |a * x + b * y + c * z| ≤ δ * (|x| + |y| + |z|) :=
  (abs_sum3 (abs_mul_le' ha le_rfl) (abs_mul_le' hb le_rfl) (abs_mul_le' hc le_rfl)).trans
    (le_of_eq (by ring))

/-- The perturbation estimate in the frame. -/
theorem pert_core {p b t δ v0 v1 v2 v3 v4 v5 u0 u1 u2 : ℝ} (hp : 3 / 4 ≤ p) (hb : 3 / 4 ≤ b)
    (ht : |t| ≤ 1 / 10) (hδ : δ ≤ 1 / 1000)
    (h0 : |v0| ≤ δ) (h1 : |v1| ≤ δ) (h2 : |v2| ≤ δ) (h3 : |v3| ≤ δ) (h4 : |v4| ≤ δ)
    (h5 : |v5| ≤ δ)
    (e0 : v0 * u0 + v1 * u1 + v2 * u2 = -t * u0)
    (e1 : (p - t) * u1 - b * u2 = -(v1 * u0 + v3 * u1 + v4 * u2))
    (e2 : -b * u1 - (p - t) * u2 = -(v2 * u0 + v4 * u1 + v5 * u2))
    (hn : u0 ^ 2 - u1 ^ 2 + u2 ^ 2 = 1) :
    |t + v0| ≤ 100 * δ ^ 2 ∧ |u0 ^ 2 - 1| ≤ 50 * δ ∧ |u0 * u1| ≤ 50 * δ ∧ |u0 * u2| ≤ 50 * δ ∧
      |u1 * u1| ≤ 50 * δ ∧ |u1 * u2| ≤ 50 * δ ∧ |u2 * u2| ≤ 50 * δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h0
  obtain ⟨s1, s2⟩ := solve2 (by linarith [(abs_le.1 ht).2]) hb e1 e2
  rw [abs_neg, abs_neg] at s1 s2
  have r1 := row_le (x := u0) (y := u1) (z := u2) h1 h3 h4
  have r2 := row_le (x := u0) (y := u1) (z := u2) h2 h4 h5
  obtain ⟨x1, x2, y1, z1⟩ := pert_aux hδ0 hδ hn (by linarith) (by linarith)
  have y2 : |u1| ≤ 1 := by linarith
  have z2 : |u2| ≤ 1 := by linarith
  have f1 := abs_mul_le' y1 y2
  have f2 := abs_mul_le' y1 z2
  have f3 := abs_mul_le' z1 z2
  refine ⟨?_, ?_, (abs_mul_le' x2 y1).trans (by linarith),
    (abs_mul_le' x2 z1).trans (by linarith), by linarith, by linarith, by linarith⟩
  · have e : (t + v0) * u0 = -(v1 * u1 + v2 * u2) := by linarith
    have g : |(t + v0) * u0| ≤ δ * (12 * δ) + δ * (12 * δ) := by
      rw [e, abs_neg]
      exact (abs_add_le _ _).trans (add_le_add (abs_mul_le' h1 y1) (abs_mul_le' h2 z1))
    rw [abs_mul] at g
    have := mul_le_mul_of_nonneg_left x1 (abs_nonneg (t + v0))
    nlinarith
  · rw [show u0 ^ 2 - 1 = u1 * u1 - u2 * u2 by linarith]
    exact (abs_sub _ _).trans (by linarith)

/-! ### The estimates for matrices -/

/-- **Perturbation.** If `M'` is close to `M`, the real eigenvalue moves by about
`-yᵀ (M' - M) y`, with quadratic error, and `y yᵀ` moves little. -/
theorem pert {δ : ℝ} (h : Frm M l a b F) (h' : Frm M' l' a' b' F') (hs : Spec l a b)
    (hs' : Spec l' a' b') (hδ : δ ≤ 1 / 1000) (hV : Bnd δ (pb (mat F) (M' - M))) :
    |l' - (l - bf (M' - M) (c0 (mat F)) (c0 (mat F)))| ≤ 100 * δ ^ 2 ∧
      Bnd (50 * δ) (rk (c0 (mat (F⁻¹ * F'))) - rk (c0 1)) := by
  obtain ⟨he, hn⟩ := eig_in h h'
  rw [h.bf00]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hV 0 0)
  have hc := h'.chi l
  rw [chi, ← det_pb F, pb_sub, pb_smul, h.form] at hc
  have hM' : pb (mat F) M' = mdl l a b + pb (mat F) (M' - M) := by rw [pb_sub, h.model]; abel
  rw [hM'] at he hc
  generalize pb (mat F) (M' - M) = V at *
  generalize c0 (mat (F⁻¹ * F')) = u at *
  -- symmetry of `V`
  have hsym : Vᵀ = V := by
    have : (pb (mat F) M')ᵀ = pb (mat F) M' := by
      rw [h'.eq, pb_pb]; apply pb_tr; ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hM', transpose_add] at this
    have m : (mdl l a b)ᵀ = mdl l a b := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [m] at this; exact add_left_cancel this
  have v10 := symm_apply hsym 0 1; have v20 := symm_apply hsym 0 2
  have v21 := symm_apply hsym 1 2
  -- first order control
  have ht : |l' - l| ≤ 1 / 10 := by
    have d := det_pert_le (p := a - l) (b := b)
      (abs_le.2 ⟨by linarith [hs.a1], by linarith [hs.a2]⟩)
      (abs_le.2 ⟨by linarith [hs.b1], by linarith [hs.b2]⟩) (by linarith)
      (hV 0 0) (hV 0 1) (hV 0 2) (hV 1 1) (hV 1 2) (hV 2 2)
    have e : |cub l' a' b' l| ≤ 40 * δ := by
      rw [← hc]; convert d using 2
      simp [det_fin_three, D, mdl, v10, v20, v21]; ring
    have q := hs'.half_le l
    rw [cub, abs_mul, abs_of_pos (show 0 < (l - a') ^ 2 + b' ^ 2 by linarith), abs_sub_comm] at e
    nlinarith [abs_nonneg (l' - l)]
  have e0 := congrFun he 0; have e1 := congrFun he 1; have e2 := congrFun he 2
  rw [add_mulVec, mdl_mv, D_mv] at e0 e1 e2
  simp [mv_eq, v10, v20, v21] at e0 e1 e2
  rw [bf_D] at hn
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := pert_core (u0 := u 0) (u1 := u 1) (u2 := u 2)
    (p := a - l) (t := l' - l) hs.a1 hs.b1 ht hδ
    (hV 0 0) (hV 0 1) (hV 0 2) (hV 1 1) (hV 1 2) (hV 2 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [sq] at k1
  exact ⟨by convert k0 using 2; ring, bnd_rk_iff.2 ⟨k1, k2, k3, k4, k5, k6⟩⟩

/-- Transport of a bound on `y yᵀ` out of the frame. -/
theorem rk_out {C δ : ℝ} (hF : Bnd C (mat F))
    (h : Bnd δ (rk (c0 (mat (F⁻¹ * F'))) - rk (c0 1))) :
    Bnd (9 * (C ^ 2 * δ)) (rk (c0 (mat F')) - rk (c0 (mat F))) := by
  have e : ∀ A : Mat3 ℝ, mat F * A * (mat F)ᵀ = pb (mat F)ᵀ A := fun A => by
    rw [pb, transpose_transpose]
  rw [rk_in F F', c0_eq (mat F), rk_mv, e, e, ← pb_sub]
  exact bnd_pb (bnd_tr hF) h

/-- Transport of a bound on `y yᵀ` into the frame. -/
theorem rk_into {C δ : ℝ} (hF : Bnd C (mat F⁻¹))
    (h : Bnd δ (rk (c0 (mat F')) - rk (c0 (mat F)))) :
    Bnd (9 * (C ^ 2 * δ)) (rk (c0 (mat (F⁻¹ * F'))) - rk (c0 1)) := by
  have e : ∀ A : Mat3 ℝ, mat F⁻¹ * A * (mat F⁻¹)ᵀ = pb (mat F⁻¹)ᵀ A := fun A => by
    rw [pb, transpose_transpose]
  have e1 : c0 1 = mat F⁻¹ *ᵥ c0 (mat F) := by rw [← c0_mul, mat_inv_mul]
  rw [mat_mul, c0_mul, e1, rk_mv, rk_mv, e, e, ← pb_sub]
  exact bnd_pb (bnd_tr hF) h

theorem slab_core {B η u0 u1 u2 n0 n1 n2 : ℝ} (hη : η ≤ 1 / 2) (h0 : |u0 * u0 - 1| ≤ η)
    (h1 : |u0 * u1| ≤ η) (h2 : |u0 * u2| ≤ η) (m1 : |n1| ≤ B) (m2 : |n2| ≤ B)
    (e : n0 * u0 + n1 * u1 + n2 * u2 = 0) : |n0| ≤ 8 * B * η := by
  have x : 1 / 2 ≤ u0 ^ 2 := by rw [sq]; linarith [(abs_le.1 h0).1]
  have g : |n0 * (u0 ^ 2)| ≤ B * η + B * η := by
    rw [show n0 * u0 ^ 2 = -(n1 * (u0 * u1) + n2 * (u0 * u2)) by linear_combination u0 * e,
      abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (abs_mul_le' m1 h1) (abs_mul_le' m2 h2))
  rw [abs_mul, abs_of_nonneg (sq_nonneg u0)] at g
  have := mul_le_mul_of_nonneg_left x (abs_nonneg n0)
  have : 0 ≤ B * η := (abs_nonneg _).trans (abs_mul_le' m1 h1)
  linarith

/-- **Slab condition.** If the eigenvector of `M'` is close to that of `M`, two entries of `M'`
in the frame of `M` are small. -/
theorem slab {B η : ℝ} (h : Frm M l a b F) (h' : Frm M' l' a' b' F') (hs' : Spec l' a' b')
    (hN : Bnd B (pb (mat F) M')) (hη : η ≤ 1 / 2)
    (hu : Bnd η (rk (c0 (mat (F⁻¹ * F'))) - rk (c0 1))) :
    |pb (mat F) M' 1 0| ≤ 8 * (B + 2) * η ∧ |pb (mat F) M' 2 0| ≤ 8 * (B + 2) * η := by
  obtain ⟨he, -⟩ := eig_in h h'
  generalize pb (mat F) M' = N at *
  generalize c0 (mat (F⁻¹ * F')) = u at *
  obtain ⟨h0, h1, h2, -⟩ := bnd_rk_iff.1 hu
  have e1 := congrFun he 1; have e2 := congrFun he 2
  rw [D_mv, mv_eq] at e1 e2
  simp at e1 e2
  have w : ∀ i j, |N i j| ≤ B + 2 := fun i j => by linarith [hN i j]
  exact ⟨slab_core (n1 := N 1 1 - l') hη h0 h1 h2
      ((abs_sub _ _).trans (add_le_add (hN 1 1) hs'.abs_l)) (w 1 2) (by linarith),
    slab_core (n2 := N 2 2 - -l') hη h0 h1 h2 (w 2 1)
      ((abs_sub _ _).trans (add_le_add (hN 2 2) (by rw [abs_neg]; exact hs'.abs_l)))
      (by linarith)⟩

end

end CountCover.Cnt
end
