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

public import OddDegreeKernel.Reduction.Roots

/-! Eigenframes of pairs of symmetric forms. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

open Polynomial

/-- A sign pattern. -/
def sgn (ε : Fin n → Bool) (i : Fin n) : ℝ := if ε i then 1 else -1

lemma abs_sgn (ε : Fin n → Bool) (i : Fin n) : |sgn ε i| = 1 := by unfold sgn; split_ifs <;> simp

lemma sgn_mul_self (ε : Fin n → Bool) (i : Fin n) : sgn ε i * sgn ε i = 1 := by
  unfold sgn; split_ifs <;> simp

lemma sgn_mul_sgn (ε : Fin n → Bool) : diagonal (sgn ε) * diagonal (sgn ε) = (1 : Mat n ℝ) := by
  rw [diagonal_mul_diagonal]; simp [sgn_mul_self]

/-- `F` is an eigenframe for `(A, B)` with signs `ε` and eigenvalues `r`. -/
def Frame (A B F : Mat n ℝ) (ε : Fin n → Bool) (r : Fin n → ℝ) : Prop :=
  pb F A = diagonal (sgn ε) ∧ pb F B = diagonal fun i => sgn ε i * r i

lemma abs_det_sgn (ε : Fin n → Bool) : |(diagonal (sgn ε)).det| = 1 := by
  simp [abs_prod, abs_sgn]

lemma abs_det_of_pb {P A B : Mat n ℝ} (hA : |A.det| = 1) (hB : |B.det| = 1) (h : pb P A = B) :
    |P.det| = 1 := by
  have := congrArg (fun M => |det M|) h
  simp only [det_pb, abs_mul, abs_pow, hA, hB, mul_one] at this
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 this

lemma Frame.abs_det {A B F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ} (h : Frame A B F ε r)
    (hA : |A.det| = 1) : |F.det| = 1 := abs_det_of_pb hA (abs_det_sgn ε) h.1

lemma pb_inv_pb {P : Mat n ℝ} (h : IsUnit P.det) (B : Mat n ℝ) : pb P⁻¹ (pb P B) = B := by
  rw [pb_pb, mul_nonsing_inv _ h, pb_one]

lemma pb_pb_inv {P : Mat n ℝ} (h : IsUnit P.det) (B : Mat n ℝ) : pb P (pb P⁻¹ B) = B := by
  rw [pb_pb, nonsing_inv_mul _ h, pb_one]

lemma pb_smul {R : Type} [CommRing R] (P B : Mat n R) (c : R) : pb P (c • B) = c • pb P B := by
  simp [pb]

lemma pb_add {R : Type} [CommRing R] (P B C : Mat n R) : pb P (B + C) = pb P B + pb P C := by
  simp [pb, Matrix.mul_add, Matrix.add_mul]

lemma pb_sub {R : Type} [CommRing R] (P B C : Mat n R) : pb P (B - C) = pb P B - pb P C := by
  simp [pb, Matrix.mul_sub, Matrix.sub_mul]

lemma act_eq_pb {R : Type} [CommRing R] (h B : Mat n R) : act h B = pb hᵀ B := by simp [act, pb]

/-- Column of a matrix. -/
def cl {R : Type} (M : Mat n R) (j : Fin n) : Fin n → R := fun i => M i j

lemma pb_cl {R : Type} [CommRing R] (P B : Mat n R) (i j : Fin n) :
    pb P B i j = bf B (cl P i) (cl P j) := pb_apply P B i j

lemma mul_eq_mul_diagonal {R : Type} [CommRing R] {T F : Mat n R} {r : Fin n → R}
    (h : ∀ i, T *ᵥ cl F i = r i • cl F i) : T * F = F * diagonal r := by
  ext k i
  rw [mul_diagonal, mul_comm]
  exact congrFun (h i) k

lemma mulVec_cl {R : Type} [CommRing R] (T F : Mat n R) (i : Fin n) :
    cl (T * F) i = T *ᵥ cl F i := rfl

lemma exists_eigvec {T : Mat n ℝ} {t : ℝ} (h : T.charpoly.eval t = 0) :
    ∃ v, v ≠ 0 ∧ T *ᵥ v = t • v := by
  rw [eval_charpoly] at h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h0
  rw [← h0]; ext i; simp [mulVec_diagonal]

lemma bf_eig {A B T : Mat n ℝ} (hT : A * T = B) {v : Fin n → ℝ} {t : ℝ} (hv : T *ᵥ v = t • v)
    (x : Fin n → ℝ) : bf B x v = t * bf A x v := by
  rw [← hT]; unfold bf; rw [← mulVec_mulVec, hv, mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma eig_orth {A B T : Mat n ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) (hT : A * T = B)
    {v w : Fin n → ℝ} {s t : ℝ} (hv : T *ᵥ v = s • v) (hw : T *ᵥ w = t • w) (hst : s ≠ t) :
    bf A v w = 0 := by
  have : t * bf A v w = s * bf A v w := by
    rw [← bf_eig hT hw, bf_comm hB, bf_eig hT hv, bf_comm hA]
  exact (mul_eq_mul_right_iff.1 this).resolve_left hst.symm

/-- From eigenvectors with the right signs to a frame. -/
lemma frame_of_eig {A B T F : Mat n ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) (hT : A * T = B)
    {ε : Fin n → Bool} {r : Fin n → ℝ} (hr : Function.Injective r)
    (hF : ∀ i, T *ᵥ cl F i = r i • cl F i) (hd : ∀ i, bf A (cl F i) (cl F i) = sgn ε i) :
    Frame A B F ε r := by
  have h1 : pb F A = diagonal (sgn ε) := by
    ext i j
    rw [pb_cl, diagonal_apply]
    split_ifs with e
    · subst e; exact hd i
    · exact eig_orth hA hB hT (hF i) (hF j) (hr.ne e)
  refine ⟨h1, ?_⟩
  ext i j
  rw [pb_cl, bf_eig hT (hF j), ← pb_cl, h1, diagonal_apply, diagonal_apply]
  split_ifs with e
  · subst e; ring
  · simp

lemma det_ne_zero_of_diag {A F : Mat n ℝ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0)
    (h : pb F A = diagonal d) : F.det ≠ 0 := fun e => by
  have := congrArg det h
  rw [det_pb, e, det_diagonal] at this
  exact prod_ne_zero_iff.2 (fun i _ => hd i) (by simpa using this.symm)

/-- Existence of an eigenframe. -/
theorem exists_frame {A B T : Mat n ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) (hA0 : A.det ≠ 0)
    (hT : A * T = B) {r : Fin n → ℝ} (hr : Function.Injective r)
    (hc : T.charpoly = ∏ i, (X - C (r i))) : ∃ F ε, Frame A B F ε r := by
  have : ∀ i, ∃ v, v ≠ 0 ∧ T *ᵥ v = r i • v := fun i => exists_eigvec (by
    rw [hc, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp))
  choose v hv hTv using this
  have hli : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' (toLin' T) r hr v fun i =>
      ⟨Module.End.mem_eigenspace_iff.2 (hTv i), hv i⟩
  let F₀ : Mat n ℝ := Matrix.of fun k i => v i k
  have hF₀ : IsUnit F₀ := linearIndependent_col_iff_isUnit.1 hli
  have hdiag : pb F₀ A = diagonal fun i => bf A (v i) (v i) := by
    ext i j
    rw [pb_apply, diagonal_apply]
    split_ifs with e
    · subst e; rfl
    · exact eig_orth hA hB hT (hTv i) (hTv j) (hr.ne e)
  have hne : ∀ i, bf A (v i) (v i) ≠ 0 := by
    have := congrArg det hdiag
    rw [det_diagonal] at this
    have h0 : (pb F₀ A).det ≠ 0 := by
      rw [det_pb]
      exact mul_ne_zero (pow_ne_zero _ ((isUnit_iff_isUnit_det _).1 hF₀).ne_zero) hA0
    rw [this, prod_ne_zero_iff] at h0
    exact fun i => h0 i (mem_univ i)
  let c : Fin n → ℝ := fun i => 1 / √|bf A (v i) (v i)|
  refine ⟨Matrix.of fun k i => c i * v i k, fun i => decide (0 < bf A (v i) (v i)),
    frame_of_eig hA hB hT hr (fun i => ?_) fun i => ?_⟩
  · change T *ᵥ (c i • v i) = r i • c i • v i
    rw [mulVec_smul, hTv, smul_comm]
  · change bf A (c i • v i) (c i • v i) = _
    rw [bf_smul_left, bf_smul_right, ← mul_assoc]
    have hp : 0 < |bf A (v i) (v i)| := abs_pos.2 (hne i)
    simp only [c]
    rw [div_mul_div_comm, Real.mul_self_sqrt hp.le, one_mul, sgn]
    rcases lt_or_gt_of_ne (hne i) with l | l
    · rw [abs_of_neg l, if_neg (by simpa using l.le)]; field_simp [l.ne]
    · rw [abs_of_pos l, if_pos (by simpa using l)]; field_simp [l.ne']

lemma bf_diagonal (d x y : Fin n → ℝ) : bf (diagonal d) x y = ∑ i, x i * (d i * y i) := by
  simp [bf, dotProduct, mulVec_diagonal]

lemma abs_bf_diagonal_le {d : Fin n → ℝ} {c : ℝ} (hd : ∀ i, |d i| ≤ c) (x y : Fin n → ℝ) :
    |bf (diagonal d) x y| ≤ n * (c * (‖x‖ * ‖y‖)) := by
  rw [bf_diagonal]
  refine abs_sum_le_card fun i => ?_
  rw [abs_mul, abs_mul]
  calc |x i| * (|d i| * |y i|) ≤ ‖x‖ * (c * ‖y‖) := by
        have := (abs_nonneg _).trans (hd i)
        gcongr
        exacts [vbd_norm x i, hd i, vbd_norm y i]
    _ = _ := by ring

lemma bf_eq_inv {F A D : Mat n ℝ} (hF : IsUnit F.det) (h : pb F A = D) (x y : Fin n → ℝ) :
    bf A x y = bf D (F⁻¹ *ᵥ x) (F⁻¹ *ᵥ y) := by
  rw [← h, bf_pb, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hF, one_mulVec, one_mulVec]

lemma det_sgn_ne (ε : Fin n → Bool) : (diagonal (sgn ε)).det ≠ 0 := by
  intro e; have := abs_det_sgn ε; rw [e] at this; simp at this

lemma Frame.isUnit {A B F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ} (h : Frame A B F ε r) :
    IsUnit F.det := by
  rw [isUnit_iff_ne_zero]; intro e; apply det_sgn_ne ε; rw [← h.1, det_pb, e]; simp

lemma mul_left_cancel_of_unit {P M N : Mat n ℝ} (h : IsUnit P.det) (e : P * M = P * N) : M = N := by
  have := congrArg (P⁻¹ * ·) e
  simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.one_mul] using this

/-- The operator `T` with `A T = B` is diagonal in an eigenframe. -/
lemma Frame.conj {A B F T : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ} (h : Frame A B F ε r)
    (hT : A * T = B) : T * F = F * diagonal r := by
  have hu : IsUnit (Fᵀ * A).det := by
    have : IsUnit (pb F A).det := by rw [h.1]; exact (det_sgn_ne ε).isUnit
    rw [pb, det_mul] at this; exact isUnit_of_mul_isUnit_left this
  refine mul_left_cancel_of_unit hu ?_
  rw [← Matrix.mul_assoc, Matrix.mul_assoc Fᵀ A, hT, ← Matrix.mul_assoc _ F]
  change pb F B = pb F A * diagonal r
  rw [h.1, h.2, diagonal_mul_diagonal]

lemma Frame.prod_eq {A B F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ} (h : Frame A B F ε r)
    (hA : A.det = 1) (hB : B.det = 1) : ∏ i, r i = 1 := by
  have h1 := congrArg det h.1; have h2 := congrArg det h.2
  rw [det_pb, hA, det_diagonal] at h1; rw [det_pb, hB, det_diagonal, prod_mul_distrib, ← h1] at h2
  rw [mul_one] at h2
  exact mul_left_cancel₀ (pow_ne_zero 2 h.isUnit.ne_zero) (by rw [← h2, mul_one])

lemma Frame.trans {A B g : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (h : Frame A B g ε r) {F : Mat n ℝ} (hF : IsUnit F.det) :
    Frame (pb F A) (pb F B) (F⁻¹ * g) ε r := by
  unfold Frame; rw [pb_pb, pb_pb, ← Matrix.mul_assoc, mul_nonsing_inv _ hF, Matrix.one_mul]
  exact h

lemma Frame.of_pb {A B g F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (h : Frame (pb F A) (pb F B) g ε r) : Frame A B (F * g) ε r := by
  unfold Frame at *; rwa [pb_pb, pb_pb] at h

lemma Frame.eq {A B F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ} (h : Frame A B F ε r) :
    B = pb F⁻¹ (diagonal fun i => sgn ε i * r i) := by rw [← h.2, pb_inv_pb h.isUnit]

end
end Inputs.BB
