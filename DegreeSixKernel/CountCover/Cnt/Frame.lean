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
public import DegreeSixKernel.CountCover.Sg.Cell
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Normal form of a self-adjoint operator for `J` with one real eigenvalue

A symmetric matrix `M` stands for the operator `J * M`, self-adjoint for the form `J`.
If its characteristic polynomial is `(z - l)((z - a)² + b²)` and `J` is negative on the real
eigenline, there is a frame in which the pair `(J, M)` is `(D, mdl l a b)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CountCover.Cnt

open Matrix hiding J
open CountCover.Sg

noncomputable section
/-- The characteristic polynomial of `J * M`. -/
def chi {R : Type*} [CommRing R] (M : Mat3 R) (z : R) : R := (z • (J : Mat3 R) - M).det

/-- The cubic `(z - l)((z - a)² + b²)`. -/
def cub (l a b z : ℝ) : ℝ := (z - l) * ((z - a) ^ 2 + b ^ 2)

/-- The bilinear form `M`. -/
def bf {R : Type*} [CommRing R] (M : Mat3 R) (u v : Vec3 R) : R := u ⬝ᵥ M *ᵥ v

/-- `J` in the normal frame. -/
def D : Mat3 ℝ := diagonal ![-1, 1, -1]

/-- The normal form of `M`. -/
def mdl (l a b : ℝ) : Mat3 ℝ := !![-l, 0, 0; 0, a, -b; 0, -b, -a]

/-- `F` puts `M` in normal form. -/
structure Frm (M : Mat3 ℝ) (l a b : ℝ) (F : SL) : Prop where
  form : pb (mat F) J = D
  model : pb (mat F) M = mdl l a b

/-! ### Generalities -/

section Gen
variable {R : Type*} [CommRing R]

theorem chi_eq (M : Mat3 R) (z : R) :
    chi M z = (0 - M 0 0) * ((-z - M 1 1) * (0 - M 2 2) - (0 - M 1 2) * (0 - M 2 1)) -
      (0 - M 0 1) * ((0 - M 1 0) * (0 - M 2 2) - (0 - M 1 2) * (z - M 2 0)) +
      (z - M 0 2) * ((0 - M 1 0) * (0 - M 2 1) - (-z - M 1 1) * (z - M 2 0)) := by
  simp [chi, det_fin_three, J]; ring

theorem pb_sub (E A B : Mat3 R) : pb E (A - B) = pb E A - pb E B := by
  simp [pb, Matrix.mul_sub, Matrix.sub_mul]

theorem pb_add (E A B : Mat3 R) : pb E (A + B) = pb E A + pb E B := by
  simp [pb, Matrix.mul_add, Matrix.add_mul]

theorem pb_smul (E A : Mat3 R) (c : R) : pb E (c • A) = c • pb E A := by
  simp [pb]

theorem chi_pb {g : SL3 R} (hg : pb (mat g) J = J) (M : Mat3 R) (z : R) :
    chi (pb (mat g) M) z = chi M z := by
  unfold chi
  rw [← det_pb g (z • J - M), pb_sub, pb_smul, hg]

theorem chi_add (M : Mat3 R) (c z : R) : chi (M + c • J) z = chi M (z - c) := by
  unfold chi; congr 1; rw [sub_smul]; abel

theorem bf_eq (M : Mat3 R) (u v : Vec3 R) :
    bf M u v = u 0 * (M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2) +
      u 1 * (M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2) +
      u 2 * (M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2) := by
  simp [bf, mulVec, dotProduct, Fin.sum_univ_three]

theorem bf_pb (E A : Mat3 R) (u v : Vec3 R) : bf (pb E A) u v = bf A (E *ᵥ u) (E *ᵥ v) := by
  rw [bf_eq, bf_eq]; simp only [pb_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem mv_eq (M : Mat3 R) (v : Vec3 R) (i : Fin 3) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

theorem bf_comm {M : Mat3 R} (h : Mᵀ = M) (u v : Vec3 R) : bf M u v = bf M v u := by
  rw [bf_eq, bf_eq, symm_apply h 0 1, symm_apply h 0 2, symm_apply h 1 2]; ring

theorem bf_add_l (M : Mat3 R) (u u' v : Vec3 R) : bf M (u + u') v = bf M u v + bf M u' v := by
  simp [bf]
theorem bf_add_r (M : Mat3 R) (u v v' : Vec3 R) : bf M u (v + v') = bf M u v + bf M u v' := by
  simp [bf, mulVec_add]
theorem bf_smul_l (M : Mat3 R) (c : R) (u v : Vec3 R) : bf M (c • u) v = c * bf M u v := by
  simp [bf]
theorem bf_smul_r (M : Mat3 R) (c : R) (u v : Vec3 R) : bf M u (c • v) = c * bf M u v := by
  simp [bf, mulVec_smul]
theorem bf_sub_l (M : Mat3 R) (u u' v : Vec3 R) : bf M (u - u') v = bf M u v - bf M u' v := by
  simp [bf]
theorem bf_sub_r (M : Mat3 R) (u v v' : Vec3 R) : bf M u (v - v') = bf M u v - bf M u v' := by
  simp [bf, mulVec_sub]

theorem J_J : (J : Mat3 R) * J = 1 := congrArg mat (rv_mul_rv (R := R))
theorem J_tr : (J : Mat3 R)ᵀ = J := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem J_det : (J : Mat3 R).det = 1 := by simp [J, det_fin_three]

theorem bf_J_mul (M : Mat3 R) (u v : Vec3 R) : bf J u ((J * M) *ᵥ v) = bf M u v := by
  simp only [bf, mulVec_mulVec, ← Matrix.mul_assoc, J_J, Matrix.one_mul]

theorem mv_of_eig {M : Mat3 R} {v : Vec3 R} {l : R} (h : M *ᵥ v = l • J *ᵥ v) :
    (J * M) *ᵥ v = l • v := by
  rw [← mulVec_mulVec, h, mulVec_smul, mulVec_mulVec, J_J, one_mulVec]

theorem eig_of_mv {M : Mat3 R} {v : Vec3 R} {l : R} (h : (J * M) *ᵥ v = l • v) :
    M *ᵥ v = l • J *ᵥ v := by
  rw [← mulVec_smul, ← h, mulVec_mulVec, ← Matrix.mul_assoc, J_J, Matrix.one_mul]

end Gen

theorem chi_zm (M : Mat3 ℤ) (z : ℤ) : chi (zm M) z = chi M z := by
  rw [chi_eq, chi_eq]; simp [zm_apply]

theorem zm_add (A B : Mat3 ℤ) : zm (A + B) = zm A + zm B := by
  ext i j; simp [zm_apply]

theorem zm_smul (c : ℤ) (A : Mat3 ℤ) : zm (c • A) = (c : ℝ) • zm A := by
  ext i j; change ((c * A i j : ℤ) : ℝ) = c * A i j; push_cast; rfl

/-! ### The cubic -/

theorem cub_eq_zero {l a b z : ℝ} (hb : 0 < b) : cub l a b z = 0 ↔ z = l := by
  unfold cub
  have : 0 < (z - a) ^ 2 + b ^ 2 := by positivity
  simp [this.ne', sub_eq_zero]

theorem cub_inj {l a b l' a' b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (h : ∀ z, cub l a b z = cub l' a' b' z) : l = l' ∧ a = a' ∧ b = b' := by
  obtain rfl : l = l' := (cub_eq_zero hb').1 (by rw [← h]; simp [cub])
  have h1 := h (l + 1); have h2 := h (l - 1)
  unfold cub at h1 h2
  obtain rfl : a = a' := by linarith
  exact ⟨rfl, rfl, by nlinarith⟩

/-! ### Cayley–Hamilton -/

theorem ch_aux (T : Mat3 ℝ) (l a b : ℝ)
    (h : ∀ z : ℝ, (z • (1 : Mat3 ℝ) - T).det = cub l a b z) :
    (T - l • 1) * ((T - a • 1) * (T - a • 1) + (b ^ 2) • 1) = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h (-1)
  simp [det_fin_three, cub] at h0 h1 h2
  have c2 : T 0 0 + T 1 1 + T 2 2 = l + 2 * a := by linarith
  have c1 : T 0 0 * T 1 1 + T 0 0 * T 2 2 + T 1 1 * T 2 2 - T 0 1 * T 1 0 - T 0 2 * T 2 0 -
      T 1 2 * T 2 1 = a ^ 2 + b ^ 2 + 2 * a * l := by linarith
  have c0 : T 0 0 * T 1 1 * T 2 2 - T 0 0 * T 1 2 * T 2 1 - T 0 1 * T 1 0 * T 2 2 +
      T 0 1 * T 1 2 * T 2 0 + T 0 2 * T 1 0 * T 2 1 - T 0 2 * T 1 1 * T 2 0 =
      l * (a ^ 2 + b ^ 2) := by linarith
  have e : (T - l • 1) * ((T - a • 1) * (T - a • 1) + (b ^ 2) • 1) =
      T * T * T - (l + 2 * a) • (T * T) + (a ^ 2 + b ^ 2 + 2 * a * l) • T -
        (l * (a ^ 2 + b ^ 2)) • 1 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    module
  rw [e, ← c2, ← c1, ← c0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem det_J_mul (M : Mat3 ℝ) (z : ℝ) : (z • (1 : Mat3 ℝ) - J * M).det = chi M z := by
  rw [chi, ← one_mul (z • (J : Mat3 ℝ) - M).det, ← J_det (R := ℝ), ← det_mul, Matrix.mul_sub,
    Matrix.mul_smul, J_J]

/-! ### Construction of the frame -/

/-- A complex square root. -/
theorem exists_csqrt (p q : ℝ) (h : 0 < p ^ 2 + q ^ 2) :
    ∃ c s : ℝ, (c ^ 2 - s ^ 2) * p + 2 * c * s * q = 1 ∧
      (c ^ 2 - s ^ 2) * q - 2 * c * s * p = 0 := by
  set r := √(p ^ 2 + q ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 h
  have hr2 : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt h.le
  have hp1 : 0 ≤ (r + p) / 2 := by nlinarith [sq_nonneg q]
  have hp2 : 0 ≤ (r - p) / 2 := by nlinarith [sq_nonneg q]
  set c := √((r + p) / 2)
  set s := √((r - p) / 2)
  have hc : c ^ 2 = (r + p) / 2 := Real.sq_sqrt hp1
  have hs : s ^ 2 = (r - p) / 2 := Real.sq_sqrt hp2
  have hcs : (2 * c * s) ^ 2 = q ^ 2 := by
    rw [show (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 by ring, hc, hs]; linarith
  obtain ⟨t, ht, hts⟩ : ∃ t : ℝ, t ^ 2 = s ^ 2 ∧ 2 * c * t = q := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcs with e | e
    · exact ⟨s, rfl, e⟩
    · exact ⟨-s, by ring, by linarith⟩
  refine ⟨c / r, t / r, ?_, ?_⟩ <;> field_simp
  · linear_combination p * hc - p * ht - p * hs + q * hts - hr2
  · linear_combination q * hc - q * ht - q * hs - p * hts

/-- The matrix with columns `u, v, w`. -/
def cols (u v w : Vec3 ℝ) : Mat3 ℝ := of fun i j => ![u, v, w] j i

theorem pb_cols (A : Mat3 ℝ) (u v w : Vec3 ℝ) (i j : Fin 3) :
    pb (cols u v w) A i j = bf A (![u, v, w] i) (![u, v, w] j) := by
  rw [pb_apply, bf_eq]; simp [cols, Fin.sum_univ_three]; ring

theorem det_D : D.det = 1 := by rw [D, det_diag3]; simp

theorem exists_frm_of_cols {M : Mat3 ℝ} {l a b : ℝ} (hM : Mᵀ = M) (u v w : Vec3 ℝ)
    (j0 : bf J u u = -1) (j1 : bf J v v = 1) (j2 : bf J w w = -1)
    (j01 : bf J u v = 0) (j02 : bf J u w = 0) (j12 : bf J v w = 0)
    (m0 : bf M u u = -l) (m1 : bf M v v = a) (m2 : bf M w w = -a)
    (m01 : bf M u v = 0) (m02 : bf M u w = 0) (m12 : bf M v w = -b) :
    ∃ F, Frm M l a b F := by
  have key : ∀ u : Vec3 ℝ, bf J u u = -1 → bf J u v = 0 → bf J u w = 0 →
      bf M u u = -l → bf M u v = 0 → bf M u w = 0 →
      pb (cols u v w) J = D ∧ pb (cols u v w) M = mdl l a b := by
    intro u j0 j01 j02 m0 m01 m02
    have a1 := (bf_comm J_tr v u).trans j01
    have a2 := (bf_comm J_tr w u).trans j02
    have a3 := (bf_comm J_tr w v).trans j12
    have a4 := (bf_comm hM v u).trans m01
    have a5 := (bf_comm hM w u).trans m02
    have a6 := (bf_comm hM w v).trans m12
    constructor <;> ext i j <;> rw [pb_cols] <;> fin_cases i <;> fin_cases j <;>
      simp [D, mdl, j0, j1, j2, j01, j02, j12, m0, m1, m2, m01, m02, m12, a1, a2, a3, a4, a5, a6]
  obtain ⟨k1, k2⟩ := key u j0 j01 j02 m0 m01 m02
  have hd : (cols u v w).det ^ 2 = 1 := by
    have := congrArg det k1
    rw [pb, det_mul, det_mul, det_transpose, J_det, det_D] at this; linarith
  rcases sq_eq_one_iff.1 hd with hd | hd
  · exact ⟨⟨_, hd⟩, k1, k2⟩
  · have hd' : (cols ((-1 : ℝ) • u) v w).det = 1 := by
      have : (cols ((-1 : ℝ) • u) v w).det = -(cols u v w).det := by
        simp [cols, det_fin_three]; ring
      rw [this, hd, neg_neg]
    obtain ⟨k1, k2⟩ := key ((-1 : ℝ) • u) (by rw [bf_smul_l, bf_smul_r, j0]; ring)
      (by rw [bf_smul_l, j01]; ring) (by rw [bf_smul_l, j02]; ring) (by rw [bf_smul_l, bf_smul_r, m0]; ring)
      (by rw [bf_smul_l, m01]; ring) (by rw [bf_smul_l, m02]; ring)
    exact ⟨⟨_, hd'⟩, k1, k2⟩

/-- A nonzero self-adjoint operator is not totally isotropic. -/
theorem exists_bf_ne {A : Mat3 ℝ} (hA : Aᵀ = A) (h0 : A ≠ 0) : ∃ x, bf A x x ≠ 0 := by
  by_contra! h
  apply h0
  have e : ∀ i j : Fin 3, bf A (Pi.single i 1) (Pi.single j 1) = A i j := fun i j => by
    simp [bf]
  have d : ∀ i, A i i = 0 := fun i => by rw [← e]; exact h _
  ext i j
  have := h (Pi.single i 1 + Pi.single j 1)
  rw [bf_add_l, bf_add_r, bf_add_r, bf_comm hA (Pi.single j 1) (Pi.single i 1), e, e, e, d, d]
    at this
  simp only [Matrix.zero_apply]; linarith

/-- **Existence of the normal frame.** -/
theorem exists_frm {M : Mat3 ℝ} {l a b : ℝ} (hM : Mᵀ = M) (hb : 0 < b)
    (hc : ∀ z, chi M z = cub l a b z) {v : Vec3 ℝ} (hv : M *ᵥ v = l • J *ᵥ v)
    (hneg : bf J v v < 0) : ∃ F, Frm M l a b F := by
  set T : Mat3 ℝ := J * M with hT
  have hch := ch_aux T l a b fun z => (det_J_mul M z).trans (hc z)
  have adj : ∀ x y, bf J x (T *ᵥ y) = bf J (T *ᵥ x) y := fun x y => by
    rw [bf_comm J_tr (T *ᵥ x), hT, bf_J_mul, bf_J_mul, bf_comm hM]
  set n := (a - l) ^ 2 + b ^ 2 with hn
  have hn0 : 0 < n := by positivity
  -- the operators
  let R : Vec3 ℝ → Vec3 ℝ := fun x => T *ᵥ x - l • x
  let S : Vec3 ℝ → Vec3 ℝ := fun x => T *ᵥ x - a • x
  have hS : ∀ x, S (S (R x)) = -(b ^ 2) • R x := fun x => by
    have h' : ((T - a • 1) * (T - a • 1) + (b ^ 2) • 1) * (T - l • 1) = 0 := by
      rw [← hch]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      module
    have := congrArg (· *ᵥ x) h'
    simp only [← mulVec_mulVec, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
      zero_mulVec] at this
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
  -- a non-isotropic vector in the plane
  obtain ⟨x, hx⟩ : ∃ x, bf J (R x) (R x) ≠ 0 := by
    have hsym : (J * ((T - l • 1) * (T - l • 1)) : Mat3 ℝ)ᵀ =
        J * ((T - l • 1) * (T - l • 1)) := by
      have : (J * ((T - l • 1) * (T - l • 1)) : Mat3 ℝ) =
          (M - l • J) * J * (M - l • J) := by
        have e : T - l • 1 = J * (M - l • J) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, J_J]
        rw [e]; simp only [← Matrix.mul_assoc, J_J, Matrix.one_mul]
      rw [this]; simp [transpose_mul, hM, J_tr, Matrix.mul_assoc]
    have hne : (J * ((T - l • 1) * (T - l • 1)) : Mat3 ℝ) ≠ 0 := by
      intro h0
      have h1 : (T - l • 1) * (T - l • 1) = 0 := by
        have := congrArg (J * ·) h0
        simpa [← Matrix.mul_assoc, J_J] using this
      have h2 : n • (T - l • 1) = 0 := by
        have : n • (T - l • 1) = (T - l • 1) * ((T - a • 1) * (T - a • 1) + (b ^ 2) • 1) -
            (T - l • 1) * (T - l • 1) * (T - (2 * a - l) • 1) := by
          rw [hn]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
          module
        rw [this, hch, h1]; simp
      have h3 : T = l • 1 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hn0.ne')
      have f1 := (det_J_mul M (l + 1)).trans (hc _)
      have f2 := (det_J_mul M (l - 1)).trans (hc _)
      rw [← hT, h3, ← sub_smul, det_smul, det_one] at f1 f2
      simp [cub] at f1 f2
      norm_num at f2
      nlinarith
    obtain ⟨x, hx⟩ := exists_bf_ne hsym hne
    refine ⟨x, ?_⟩
    have e : ∀ y, R y = (T - l • 1) *ᵥ y := fun y => by simp [R, sub_mulVec, smul_mulVec]
    have e2 : bf J (R x) (R x) = bf J x (R (R x)) := by
      simp only [R, bf_sub_l, bf_sub_r, bf_smul_l, bf_smul_r, adj x]
    rw [e2, e, e]
    simpa [bf, mulVec_mulVec, Matrix.mul_assoc] using hx
  set y := R x with hy
  set w := b⁻¹ • S y with hw
  have hSy : S y = b • w := by rw [hw, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have Slin : ∀ (c s : ℝ) (p q : Vec3 ℝ), S (c • p + s • q) = c • S p + s • S q := by
    intro c s p q; simp only [S, mulVec_add, mulVec_smul]; module
  have hSw : S w = -b • y := by
    have e : ∀ (c : ℝ) p, S (c • p) = c • S p := fun c p => by
      simp only [S, mulVec_smul]; module
    rw [hw, e, hy, hS, smul_smul]; congr 1; field_simp
  have Sadj : ∀ p q, bf J p (S q) = bf J (S p) q := fun p q => by
    simp only [S, bf_sub_l, bf_sub_r, bf_smul_l, bf_smul_r, adj p]
  have hww : bf J w w = -bf J y y := by
    have := Sadj y w
    rw [hSw, hSy, bf_smul_r, bf_smul_l] at this
    apply mul_left_cancel₀ hb.ne'; linarith
  obtain ⟨c, s, hcs1, hcs2⟩ := exists_csqrt (bf J y y) (bf J y w)
    (by have := sq_pos_of_ne_zero hx; positivity)
  set e1 := c • y + s • w
  set e2 := (-s) • y + c • w
  have hS1 : S e1 = b • e2 := by rw [Slin, hSy, hSw]; simp only [e2]; module
  have hS2 : S e2 = -b • e1 := by rw [Slin, hSy, hSw]; simp only [e1]; module
  have wy : bf J w y = bf J y w := bf_comm J_tr _ _
  have g11 : bf J e1 e1 = 1 := by
    simp only [e1, bf_add_l, bf_add_r, bf_smul_l, bf_smul_r, hww, wy]; linarith
  have g12 : bf J e1 e2 = 0 := by
    simp only [e1, e2, bf_add_l, bf_add_r, bf_smul_l, bf_smul_r, hww, wy]; linarith
  have g22 : bf J e2 e2 = -1 := by
    simp only [e1, e2, bf_add_l, bf_add_r, bf_smul_l, bf_smul_r, hww, wy]; linarith
  -- the real eigenline
  set r := √(-bf J v v) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = -bf J v v := Real.sq_sqrt (by linarith)
  set e0 := r⁻¹ • v
  have hTv : T *ᵥ e0 = l • e0 := by rw [mulVec_smul, hT, mv_of_eig hv, smul_comm]
  have g00 : bf J e0 e0 = -1 := by
    rw [bf_smul_l, bf_smul_r]; field_simp; linarith
  have oy : bf J e0 y = 0 := by
    simp only [hy, R, bf_sub_r, bf_smul_r, adj e0, hTv, bf_smul_l]; ring
  have ow : bf J e0 w = 0 := by
    simp only [hw, S, bf_sub_r, bf_smul_r, adj e0, hTv, bf_smul_l, oy]; ring
  have o1 : bf J e0 e1 = 0 := by simp [e1, bf_add_r, bf_smul_r, oy, ow]
  have o2 : bf J e0 e2 = 0 := by simp only [e2, bf_add_r, bf_smul_r, oy, ow]; ring
  have mS : ∀ p q, bf M p q = bf J p (S q) + a * bf J p q := fun p q => by
    simp only [S, bf_sub_r, bf_smul_r, hT, bf_J_mul]; ring
  refine exists_frm_of_cols hM e0 e1 e2 g00 g11 g22 o1 o2 g12 ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← bf_J_mul, ← hT, hTv, bf_smul_r, g00]; ring
  · rw [mS, hS1, bf_smul_r, g12, g11]; ring
  · rw [mS, hS2, bf_smul_r, bf_comm J_tr e2 e1, g12, g22]; ring
  · rw [mS, hS1, bf_smul_r, o1, o2]; ring
  · rw [mS, hS2, bf_smul_r, o1, o2]; ring
  · rw [mS, hS2, bf_smul_r, g11, g12]; ring

end

end CountCover.Cnt
end
