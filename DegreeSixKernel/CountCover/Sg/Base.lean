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
public import DegreeSixKernel.CountCover.Sg.Red
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Basic matrix lemmas for the upper bound -/

set_option linter.all false

namespace CountCover.Sg

open Matrix

noncomputable section
section Ring
variable {R : Type*} [CommRing R]

theorem pb_mul (g h : SL3 R) (A : Mat3 R) : pb (mat (g * h)) A = pb (mat h) (pb (mat g) A) :=
  (pb_pb _ _ _).symm

theorem pb_inv_cancel (g : SL3 R) (A : Mat3 R) : pb (mat g⁻¹) (pb (mat g) A) = A := by
  rw [← pb_mul, mul_inv_cancel, mat_one, pb_one]

theorem pb_cancel_inv (g : SL3 R) (A : Mat3 R) : pb (mat g) (pb (mat g⁻¹) A) = A := by
  rw [← pb_mul, inv_mul_cancel, mat_one, pb_one]

theorem pb_inv_of {g : SL3 R} {A B : Mat3 R} (h : pb (mat g) A = B) : pb (mat g⁻¹) B = A := by
  rw [← h, pb_inv_cancel]

theorem pb_tr {A : Mat3 R} (h : Aᵀ = A) (E : Mat3 R) : (pb E A)ᵀ = pb E A := by
  simp only [pb, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

theorem symm_apply {A : Mat3 R} (h : Aᵀ = A) (i j : Fin 3) : A j i = A i j := by
  conv_lhs => rw [← h]
  rfl

theorem pb_diag (E : Mat3 R) (d : Vec3 R) (i j : Fin 3) :
    pb E (diagonal d) i j = d 0 * E 0 i * E 0 j + d 1 * E 1 i * E 1 j + d 2 * E 2 i * E 2 j := by
  rw [pb_apply]; simp [Fin.sum_univ_three, diagonal_apply]; ring

theorem pb_diag_diag (c d : Vec3 R) :
    pb (diagonal c) (diagonal d) = diagonal fun i => d i * c i ^ 2 := by
  simp only [pb, diagonal_transpose, diagonal_mul_diagonal]; congr 1; ext i; ring

theorem det_diag3 (d : Vec3 R) : (diagonal d).det = d 0 * d 1 * d 2 := by
  rw [det_diagonal, Fin.prod_univ_three]

theorem adj_pb (g : SL3 R) (A : Mat3 R) : (pb (mat g) A).adjugate = pb (mat g⁻¹)ᵀ A.adjugate := by
  change _ = pb (mat g).adjugateᵀ _
  simp only [pb, adjugate_mul_distrib, transpose_transpose, adjugate_transpose, Matrix.mul_assoc]

/-- The transpose. -/
def tr (g : SL3 R) : SL3 R := ⟨(mat g)ᵀ, by rw [det_transpose, det_mat]⟩

theorem mat_tr (g : SL3 R) : mat (tr g) = (mat g)ᵀ := rfl

theorem tr_mul (g h : SL3 R) : tr (g * h) = tr h * tr g := sl_ext (transpose_mul _ _)

theorem tr_inv (g : SL3 R) : tr g⁻¹ = (tr g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← tr_mul, mul_inv_cancel]; exact sl_ext transpose_one)

/-- The standard indefinite form. -/
def J : Mat3 R := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

/-- Unipotent isometries of `J`. -/
def un3 (t : R) : SL3 R := ut (2 * t) (2 * t) (2 * t ^ 2)

theorem un3_add (s t : R) : un3 (s + t) = un3 s * un3 t := by
  rw [un3, un3, un3, ut_mul]; congr 1 <;> ring

theorem un3_zero : un3 (0 : R) = 1 := by
  apply sl_ext; ext i j; fin_cases i <;> fin_cases j <;> simp [un3, mat_ut]

theorem un3_inv (t : R) : (un3 t)⁻¹ = un3 (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← un3_add, add_neg_cancel, un3_zero])

theorem pb_un3 (t : R) : pb (mat (un3 t)) J = J := by
  ext i j; rw [pb_apply]
  fin_cases i <;> fin_cases j <;> simp [un3, mat_ut, J, Fin.sum_univ_three] <;> ring

/-- The reversal of coordinates. -/
def rv : SL3 R := ⟨J, by simp [J, det_fin_three]⟩

theorem rv_mul_rv : (rv : SL3 R) * rv = 1 := by
  apply sl_ext; change J * J = (1 : Mat3 R); rw [J, mul_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem rv_inv : (rv : SL3 R)⁻¹ = rv := inv_eq_of_mul_eq_one_right rv_mul_rv

theorem pb_rv : pb (mat (rv : SL3 R)) J = J := by
  ext i j; rw [pb_apply]
  fin_cases i <;> fin_cases j <;> simp [rv, J, Fin.sum_univ_three]

theorem rv_un3 (t : R) : rv * tr (un3 t)⁻¹ * rv = un3 t := by
  rw [un3_inv]; apply sl_ext
  change J * (!![1, 2 * -t, 2 * (-t) ^ 2; 0, 1, 2 * -t; 0, 0, 1] : Mat3 R)ᵀ * J =
    !![1, 2 * t, 2 * t ^ 2; 0, 1, 2 * t; 0, 0, 1]
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]

end Ring

/-! ### Casts -/

theorem zm_pb (E A : Mat3 ℤ) : zm (pb E A) = pb (zm E) (zm A) := by
  ext i j; simp [zm_apply, pb_apply, Fin.sum_univ_three]

theorem zm_mul (E A : Mat3 ℤ) : zm (E * A) = zm E * zm A := mmap_mul (Int.castRingHom ℝ) _ _

theorem zm_one : zm 1 = 1 := mmap_one (Int.castRingHom ℝ)

theorem zm_J : zm J = J := by ext i j; fin_cases i <;> fin_cases j <;> simp [zm_apply, J]

theorem det_zm (A : Mat3 ℤ) : (zm A).det = A.det := det_mmap (Int.castRingHom ℝ) A

theorem zm_tr (A : Mat3 ℤ) : zm Aᵀ = (zm A)ᵀ := rfl

theorem zr_un3 (t : ℤ) : zr (un3 t) = un3 (t : ℝ) := by
  unfold un3; rw [zr_ut]; push_cast; rfl

theorem zr_rv : zr rv = rv := sl_ext zm_J

theorem zr_tr (g : GZ) : zr (tr g) = tr (zr g) := rfl

theorem zm_inj : Function.Injective zm := fun A B h => by
  ext i j; have := congrFun (congrFun h i) j; simpa [zm_apply] using this

theorem zr_inj : Function.Injective zr := fun _ _ h => sl_ext (zm_inj (congrArg mat h))

theorem std_true : std true = J := rfl
theorem std_false : std false = 1 := rfl

/-! ### Bounds -/

theorem bnd_mono {c d : ℝ} {M : Mat3 ℝ} (h : Bnd c M) (hcd : c ≤ d) : Bnd d M :=
  fun i j => (h i j).trans hcd

theorem abs_mul_le' {a b c d : ℝ} (h : |a| ≤ c) (h' : |b| ≤ d) : |a * b| ≤ c * d := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

theorem abs_sum3 {a b c x y z : ℝ} (h1 : |a| ≤ x) (h2 : |b| ≤ y) (h3 : |c| ≤ z) :
    |a + b + c| ≤ x + y + z := (abs_add_three _ _ _).trans (by linarith)

theorem bnd_mul {c d : ℝ} {M N : Mat3 ℝ} (h : Bnd c M) (h' : Bnd d N) : Bnd (3 * (c * d)) (M * N) :=
  fun i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact (abs_sum3 (abs_mul_le' (h i 0) (h' 0 j)) (abs_mul_le' (h i 1) (h' 1 j))
      (abs_mul_le' (h i 2) (h' 2 j))).trans (le_of_eq (by ring))

theorem bnd_tr {c : ℝ} {M : Mat3 ℝ} (h : Bnd c M) : Bnd c Mᵀ := fun i j => h j i

theorem bnd_diag {c : ℝ} {d : Vec3 ℝ} (hc : 0 ≤ c) (h : ∀ i, |d i| ≤ c) : Bnd c (diagonal d) :=
  fun i j => by rw [diagonal_apply]; split_ifs; exacts [h i, by simpa]

theorem minor_le {a b c d e : ℝ} (ha : |a| ≤ e) (hb : |b| ≤ e) (hc : |c| ≤ e) (hd : |d| ≤ e) :
    |a * b - c * d| ≤ 2 * e ^ 2 :=
  (abs_sub _ _).trans (by linarith [abs_mul_le' ha hb, abs_mul_le' hc hd])

theorem bnd_inv {c : ℝ} {g : SL} (h : Bnd c (mat g)) : Bnd (2 * c ^ 2) (mat g⁻¹) := by
  change Bnd _ (mat g).adjugate
  generalize mat g = M at h
  intro i j; rw [adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, empty_val',
    cons_val_fin_one, head_fin_const, ← sub_eq_neg_add] <;>
    exact minor_le (h _ _) (h _ _) (h _ _) (h _ _)

theorem exists_bnd (M : Mat3 ℝ) : ∃ c, Bnd c M :=
  ⟨∑ i, ∑ j, |M i j|, fun i j =>
    (Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
      (fun _ _ => by positivity) (Finset.mem_univ i))⟩

/-! ### Diagonal elements -/

/-- A diagonal element of `SL₃(ℝ)`. -/
def dg3 (d : Vec3 ℝ) : SL := if h : d 0 * d 1 * d 2 = 1 then dg d h else 1

theorem mat_dg3 {d : Vec3 ℝ} (h : d 0 * d 1 * d 2 = 1) : mat (dg3 d) = diagonal d := by
  rw [dg3, dif_pos h]; rfl

theorem dg3_mul {c d : Vec3 ℝ} (hc : c 0 * c 1 * c 2 = 1) (hd : d 0 * d 1 * d 2 = 1) :
    dg3 c * dg3 d = dg3 fun i => c i * d i := by
  apply sl_ext
  rw [mat_mul, mat_dg3 hc, mat_dg3 hd, mat_dg3 (by linear_combination (d 0 * d 1 * d 2) * hc + hd),
    diagonal_mul_diagonal]

theorem dg3_inv {c d : Vec3 ℝ} (hc : c 0 * c 1 * c 2 = 1) (h : ∀ i, c i * d i = 1) :
    (dg3 c)⁻¹ = dg3 d := by
  have hd : d 0 * d 1 * d 2 = 1 := by
    linear_combination (c 1 * d 1 * (c 2 * d 2)) * h 0 + (c 2 * d 2) * h 1 + h 2 -
      (d 0 * d 1 * d 2) * hc
  refine inv_eq_of_mul_eq_one_right (sl_ext ?_)
  rw [mat_mul, mat_dg3 hc, mat_dg3 hd, diagonal_mul_diagonal]
  simp [h]

theorem tr_dg3 {d : Vec3 ℝ} (h : d 0 * d 1 * d 2 = 1) : tr (dg3 d) = dg3 d :=
  sl_ext (by rw [mat_tr, mat_dg3 h, diagonal_transpose])

/-- The scales of cell `k`. -/
def sc (k : ℕ) : Vec3 ℝ := ![2 ^ k, 1, (2 ^ k)⁻¹]

theorem sc_prod (k : ℕ) : sc k 0 * sc k 1 * sc k 2 = 1 := by simp [sc]

theorem sc_pos (k : ℕ) (i : Fin 3) : 0 < sc k i := by fin_cases i <;> simp [sc] <;> positivity

/-- The diagonal `diag(2^k, 1, 2^{-k})`. -/
def dk (k : ℕ) : SL := dg3 (sc k)

theorem mat_dk (k : ℕ) : mat (dk k) = diagonal (sc k) := mat_dg3 (sc_prod k)

theorem mat_dk_inv (k : ℕ) : mat (dk k)⁻¹ = diagonal fun i => (sc k i)⁻¹ := by
  have h : ∀ i, sc k i * (sc k i)⁻¹ = 1 := fun i => mul_inv_cancel₀ (sc_pos k i).ne'
  rw [dk, dg3_inv (sc_prod k) h, mat_dg3]
  simp [sc]

theorem dk_zero : dk 0 = 1 := sl_ext (by
  rw [mat_dk]; ext i j; fin_cases i <;> fin_cases j <;> simp [sc])

theorem bnd_dk (k : ℕ) : Bnd (2 ^ k) (mat (dk k)) ∧ Bnd (2 ^ k) (mat (dk k)⁻¹) := by
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h2 : ((2 : ℝ) ^ k)⁻¹ ≤ 2 ^ k := (inv_le_one_of_one_le₀ h1).trans h1
  rw [mat_dk, mat_dk_inv]
  constructor <;> refine bnd_diag (by positivity) fun i => ?_ <;> fin_cases i <;> simp [sc, h1, h2]

theorem rv_dk (k : ℕ) : rv * (dk k)⁻¹ * rv = dk k := by
  apply sl_ext
  rw [mat_mul, mat_mul, mat_dk, mat_dk_inv]
  change J * _ * J = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, sc, Matrix.mul_apply, Fin.sum_univ_three, vecMul, mulVec, dotProduct]

/-! ### Gram diagonals -/

theorem gm_diag_nonneg (W : SL) (j : Fin 3) : 0 ≤ gm W j j := by
  rw [gm_apply]; nlinarith [mul_self_nonneg (mat W 0 j), mul_self_nonneg (mat W 1 j),
    mul_self_nonneg (mat W 2 j)]

theorem sq_le_gm (W : SL) (i j : Fin 3) : mat W i j ^ 2 ≤ gm W j j := by
  rw [gm_apply]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (mat W 0 j), sq_nonneg (mat W 1 j),
    sq_nonneg (mat W 2 j)]

theorem bnd_of_gm {W : SL} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, gm W j j ≤ c ^ 2) : Bnd c (mat W) :=
  fun i j => abs_le_of_sq_le_sq ((sq_le_gm W i j).trans (h j)) hc

theorem gm_le_of_bnd {W : SL} {c : ℝ} (h : Bnd c (mat W)) (j : Fin 3) : gm W j j ≤ 3 * c ^ 2 := by
  rw [gm_apply]
  have := fun i => sq_le_sq' (abs_le.1 (h i j)).1 (abs_le.1 (h i j)).2
  nlinarith [this 0, this 1, this 2]

theorem gm_mul_diag {W D : SL} {d : Vec3 ℝ} (h : mat D = diagonal d) (j : Fin 3) :
    gm (W * D) j j = gm W j j * d j ^ 2 := by
  rw [gm_mul, h]; simp [pb_apply, Fin.sum_univ_three, diagonal_apply]; ring

/-- Entries of a form dominated by the majorant. -/
theorem pb_diag_le {W : SL} {d : Vec3 ℝ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c)
    (i j : Fin 3) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hi : gm W i i ≤ s ^ 2)
    (hj : gm W j j ≤ t ^ 2) : |pb (mat W) (diagonal d) i j| ≤ 3 * (c * s * t) := by
  rw [pb_diag]
  have a : ∀ l, |mat W l i| ≤ s := fun l => abs_le_of_sq_le_sq ((sq_le_gm W l i).trans hi) hs
  have b : ∀ l, |mat W l j| ≤ t := fun l => abs_le_of_sq_le_sq ((sq_le_gm W l j).trans hj) ht
  have e : ∀ l, |d l * mat W l i * mat W l j| ≤ c * s * t := fun l =>
    abs_mul_le' (abs_mul_le' (hd l) (a l)) (b l)
  exact (abs_sum3 (e 0) (e 1) (e 2)).trans (le_of_eq (by ring))

/-- A sign vector. -/
def Sg (ε : Vec3 ℝ) : Prop := ∀ i, ε i = 1 ∨ ε i = -1

theorem Sg.abs {ε : Vec3 ℝ} (h : Sg ε) (i : Fin 3) : |ε i| ≤ 1 := by
  rcases h i with e | e <;> simp [e]

end

end CountCover.Sg
end
