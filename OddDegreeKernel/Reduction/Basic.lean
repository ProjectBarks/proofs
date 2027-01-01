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

public import OddDegreeKernel.Inputs

/-! Elementary matrix bounds shared by the proof of the upper bound. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- Every entry of `M` is at most `c` in absolute value. -/
def Bd (c : ℝ) (M : Mat n ℝ) : Prop := ∀ i j, |M i j| ≤ c

/-- Every coordinate of `x` is at most `c` in absolute value. -/
def VBd (c : ℝ) (x : Fin n → ℝ) : Prop := ∀ i, |x i| ≤ c

/-- Pullback of a form: `Pᵀ B P`. -/
def pb {R : Type} [CommRing R] (P B : Mat n R) : Mat n R := Pᵀ * B * P

/-- The bilinear form of `A`. -/
def bf {R : Type} [CommRing R] (A : Mat n R) (x y : Fin n → R) : R := x ⬝ᵥ A *ᵥ y

/-- Cast a rational matrix to the reals. -/
def qr (M : Mat n ℚ) : Mat n ℝ := M.map (Rat.castHom ℝ)

/-- Cast an integer vector. -/
def cv (R : Type) [CommRing R] (x : Fin n → ℤ) : Fin n → R := fun i => (x i : R)

/-- Cast a rational vector to the reals. -/
def qv (x : Fin n → ℚ) : Fin n → ℝ := fun i => (x i : ℝ)

lemma pb_pb {R : Type} [CommRing R] (P Q B : Mat n R) : pb P (pb Q B) = pb (Q * P) B := by
  simp [pb, Matrix.mul_assoc]

lemma pb_one {R : Type} [CommRing R] (B : Mat n R) : pb 1 B = B := by simp [pb]

lemma det_pb {R : Type} [CommRing R] (P B : Mat n R) : (pb P B).det = P.det ^ 2 * B.det := by
  simp [pb]; ring

lemma pb_apply {R : Type} [CommRing R] (P B : Mat n R) (i j : Fin n) :
    pb P B i j = bf B (fun k => P k i) (fun k => P k j) := by
  rw [pb, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

lemma bf_pb {R : Type} [CommRing R] (P B : Mat n R) (x y : Fin n → R) :
    bf (pb P B) x y = bf B (P *ᵥ x) (P *ᵥ y) := by
  unfold bf pb
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma bf_comm {R : Type} [CommRing R] {A : Mat n R} (hA : Aᵀ = A) (x y : Fin n → R) :
    bf A x y = bf A y x := by
  unfold bf
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

lemma bf_add_left {R : Type} [CommRing R] (A : Mat n R) (x y z : Fin n → R) :
    bf A (x + y) z = bf A x z + bf A y z := by simp [bf]

lemma bf_add_right {R : Type} [CommRing R] (A : Mat n R) (x y z : Fin n → R) :
    bf A x (y + z) = bf A x y + bf A x z := by simp [bf, mulVec_add]

lemma bf_sub_left {R : Type} [CommRing R] (A : Mat n R) (x y z : Fin n → R) :
    bf A (x - y) z = bf A x z - bf A y z := by simp [bf]

lemma bf_sub_right {R : Type} [CommRing R] (A : Mat n R) (x y z : Fin n → R) :
    bf A x (y - z) = bf A x y - bf A x z := by simp [bf, mulVec_sub]

lemma bf_smul_left {R : Type} [CommRing R] (A : Mat n R) (c : R) (x z : Fin n → R) :
    bf A (c • x) z = c * bf A x z := by simp [bf]

lemma bf_smul_right {R : Type} [CommRing R] (A : Mat n R) (c : R) (x z : Fin n → R) :
    bf A x (c • z) = c * bf A x z := by simp [bf, mulVec_smul]

lemma bf_neg_left {R : Type} [CommRing R] (A : Mat n R) (x z : Fin n → R) :
    bf A (-x) z = - bf A x z := by simp [bf]

lemma bf_neg_right {R : Type} [CommRing R] (A : Mat n R) (x z : Fin n → R) :
    bf A x (-z) = - bf A x z := by simp [bf, mulVec_neg]

lemma bf_single {R : Type} [CommRing R] (A : Mat n R) (i j : Fin n) :
    bf A (Pi.single i 1) (Pi.single j 1) = A i j := by simp [bf]

lemma bf_eq_sum {R : Type} [CommRing R] (A : Mat n R) (x y : Fin n → R) :
    bf A x y = ∑ i, ∑ j, x i * A i j * y j := by
  simp only [bf, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma isSymm_pb {R : Type} [CommRing R] (P : Mat n R) {B : Mat n R} (hB : Bᵀ = B) :
    (pb P B)ᵀ = pb P B := by
  simp [pb, hB, Matrix.mul_assoc]

/-! ### Casts -/

lemma castM_mul (R : Type) [CommRing R] (M N : Mat n ℤ) : castM R (M * N) = castM R M * castM R N :=
  Matrix.map_mul

lemma castM_pb (R : Type) [CommRing R] (M N : Mat n ℤ) : castM R (pb M N) = pb (castM R M) (castM R N) := by
  rw [pb, castM_mul, castM_mul]; rfl

lemma castM_det (R : Type) [CommRing R] (M : Mat n ℤ) : (castM R M).det = (M.det : R) :=
  ((Int.castRingHom R).map_det M).symm

lemma castM_one (R : Type) [CommRing R] : castM R (1 : Mat n ℤ) = 1 := by simp [castM]

lemma castM_transpose (R : Type) [CommRing R] (M : Mat n ℤ) : (castM R M)ᵀ = castM R Mᵀ := rfl

@[simp] lemma castM_apply (R : Type) [CommRing R] (M : Mat n ℤ) (i j : Fin n) :
    castM R M i j = (M i j : R) := rfl

lemma qr_castM (M : Mat n ℤ) : qr (castM ℚ M) = castM ℝ M := by ext i j; simp [qr]

lemma qr_mul (M N : Mat n ℚ) : qr (M * N) = qr M * qr N := Matrix.map_mul

lemma qr_pb (M N : Mat n ℚ) : qr (pb M N) = pb (qr M) (qr N) := by
  rw [pb, qr_mul, qr_mul]; rfl

lemma qr_det (M : Mat n ℚ) : (qr M).det = (M.det : ℝ) := ((Rat.castHom ℝ).map_det M).symm

lemma qr_one : qr (1 : Mat n ℚ) = 1 := by simp [qr]

@[simp] lemma qr_apply (M : Mat n ℚ) (i j : Fin n) : qr M i j = (M i j : ℝ) := rfl

lemma bf_cv (R : Type) [CommRing R] (A : Mat n ℤ) (x y : Fin n → ℤ) :
    bf (castM R A) (cv R x) (cv R y) = ((bf A x y : ℤ) : R) := by
  simp [bf_eq_sum, cv]

lemma qv_cv (x : Fin n → ℤ) : qv (cv ℚ x) = cv ℝ x := by ext i; simp [qv, cv]

lemma castM_injective (R : Type) [CommRing R] [CharZero R] :
    Function.Injective (castM R : Mat n ℤ → Mat n R) :=
  Matrix.map_injective Int.cast_injective

/-! ### Bounds -/

lemma Bd.mono {c d : ℝ} {M : Mat n ℝ} (h : Bd c M) (hcd : c ≤ d) : Bd d M :=
  fun i j => (h i j).trans hcd

lemma abs_sum_le_card {f : Fin n → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ n * c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |f i| ≤ ∑ _i : Fin n, c := sum_le_sum fun i _ => h i
    _ = n * c := by simp

lemma abs_mul_le {a b c d : ℝ} (h : |a| ≤ c) (h' : |b| ≤ d) : |a * b| ≤ c * d := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

lemma Bd.mul {c d : ℝ} {M N : Mat n ℝ} (h : Bd c M) (h' : Bd d N) : Bd (n * (c * d)) (M * N) :=
  fun i j => by rw [Matrix.mul_apply]; exact abs_sum_le_card fun k => abs_mul_le (h i k) (h' k j)

lemma Bd.tr {c : ℝ} {M : Mat n ℝ} (h : Bd c M) : Bd c Mᵀ := fun i j => h j i

lemma Bd.add {c d : ℝ} {M N : Mat n ℝ} (h : Bd c M) (h' : Bd d N) : Bd (c + d) (M + N) :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (h' i j))

lemma Bd.sub {c d : ℝ} {M N : Mat n ℝ} (h : Bd c M) (h' : Bd d N) : Bd (c + d) (M - N) :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (h' i j))

lemma Bd.smul {c : ℝ} {M : Mat n ℝ} (h : Bd c M) (a : ℝ) : Bd (|a| * c) (a • M) :=
  fun i j => abs_mul_le le_rfl (h i j)

lemma Bd.pb {c d : ℝ} {P B : Mat n ℝ} (h : Bd c P) (h' : Bd d B) :
    Bd (n * (n * (c * d) * c)) (pb P B) := (h.tr.mul h').mul h

lemma bd_one : Bd 1 (1 : Mat n ℝ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

lemma bd_diagonal {c : ℝ} {d : Fin n → ℝ} (hc : 0 ≤ c) (h : ∀ i, |d i| ≤ c) : Bd c (diagonal d) :=
  fun i j => by rw [diagonal_apply]; split_ifs; exacts [h i, by simpa]

lemma exists_bd (M : Mat n ℝ) : ∃ c, 0 ≤ c ∧ Bd c M :=
  ⟨∑ i, ∑ j, |M i j|, by positivity, fun i j =>
    (single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, |M i j|) (fun _ _ => by positivity) (mem_univ i))⟩

lemma Bd.mulVec {c d : ℝ} {M : Mat n ℝ} {x : Fin n → ℝ} (h : Bd c M) (h' : VBd d x) :
    VBd (n * (c * d)) (M *ᵥ x) := fun i => abs_sum_le_card fun k => abs_mul_le (h i k) (h' k)

lemma Bd.bf {c d e : ℝ} {M : Mat n ℝ} {x y : Fin n → ℝ} (h : Bd c M) (hx : VBd d x)
    (hy : VBd e y) : |bf M x y| ≤ n * (d * (n * (c * e))) :=
  abs_sum_le_card fun k => abs_mul_le (hx k) (h.mulVec hy k)

lemma vbd_norm (x : Fin n → ℝ) : VBd ‖x‖ x := fun i => norm_le_pi_norm x i

lemma VBd.norm_le {c : ℝ} {x : Fin n → ℝ} (hc : 0 ≤ c) (h : VBd c x) : ‖x‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).2 h

lemma abs_det_le {c : ℝ} {M : Mat n ℝ} (h : Bd c M) : |M.det| ≤ n.factorial * c ^ n := by
  have := det_le (abv := AbsoluteValue.abs) h
  simpa using this

lemma Bd.adjugate {c : ℝ} {M : Mat n ℝ} (hc : 0 ≤ c) (h : Bd c M) :
    Bd (n.factorial * (max c 1) ^ n) M.adjugate := fun i j => by
  rw [adjugate_apply]
  refine abs_det_le fun a b => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact (h a b).trans (le_max_left _ _)

lemma inv_eq_of_det {M : Mat n ℝ} (h : |M.det| = 1) : M⁻¹ = M.det • M.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  congr 1
  rcases abs_eq (zero_le_one) |>.1 h with h | h <;> simp [h]

lemma Bd.inv {c : ℝ} {M : Mat n ℝ} (hc : 0 ≤ c) (h : Bd c M) (hd : |M.det| = 1) :
    Bd (n.factorial * (max c 1) ^ n) M⁻¹ := by
  rw [inv_eq_of_det hd]
  simpa [hd] using (h.adjugate hc).smul M.det

lemma isUnit_det_of_abs {M : Mat n ℝ} (h : |M.det| = 1) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]; intro h0; simp [h0] at h

lemma abs_det_inv {M : Mat n ℝ} (h : |M.det| = 1) : |M⁻¹.det| = 1 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, h, inv_one]

/-- A nonzero Leibniz term. -/
lemma exists_perm_of_det_ne_zero {R : Type} [CommRing R] {M : Mat n R} (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, M (σ i) i ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [det_apply]
  refine sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hi⟩ := hc σ
  rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ i) hi, smul_zero]

lemma castM_add (R : Type) [CommRing R] (M N : Mat n ℤ) : castM R (M + N) = castM R M + castM R N :=
  Matrix.map_add _ (map_add _) _ _

lemma castM_sub (R : Type) [CommRing R] (M N : Mat n ℤ) : castM R (M - N) = castM R M - castM R N :=
  Matrix.map_sub _ (map_sub _) _ _

lemma castM_smul (R : Type) [CommRing R] (k : ℤ) (M : Mat n ℤ) :
    castM R (k • M) = (k : R) • castM R M := by
  ext i j; simp only [castM_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

lemma castM_tr' (R : Type) [CommRing R] (M : Mat n ℤ) : castM R Mᵀ = (castM R M)ᵀ := rfl

end
end Inputs.BB
