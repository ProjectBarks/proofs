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

public import OddDegreeKernel.Reduction.Trans
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
public import TauCeti.Algebra.Module.Primitive
public import TauCeti.LinearAlgebra.Basis.Fin
public import TauCeti.LinearAlgebra.Matrix.CornerBlockSucc
import all OddDegreeKernel.Reduction.Trans
import all TauCeti.Algebra.Group.Subgroup.Map
import all TauCeti.Algebra.Module.Equiv.AutCongr
import all TauCeti.Algebra.Module.Primitive
import all TauCeti.Algebra.Ring.Invertible
import all TauCeti.LinearAlgebra.Basis.Fin
import all TauCeti.LinearAlgebra.BilinearForm.BaseChange
import all TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import all TauCeti.LinearAlgebra.BilinearForm.Ideals
import all TauCeti.LinearAlgebra.BilinearForm.Isometry
import all TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import all TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import all TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import all TauCeti.LinearAlgebra.BilinearForm.Prod
import all TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import all TauCeti.LinearAlgebra.Matrix.Alternating
import all TauCeti.LinearAlgebra.Matrix.CornerBlockSucc
import all TauCeti.LinearAlgebra.Matrix.Defs
import all TauCeti.LinearAlgebra.Matrix.IdealEntries
import all TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Basic
import all TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import all TauCeti.LinearAlgebra.QuadraticForm.PosDef
import all TauCeti.RingTheory.LocalRing.Basic
import all TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Tools for reducing unimodular forms to standard form

Block sums `diag(c, B)`, diagonal forms with entries `±1`, cancellation of one such entry, and
the splitting of a hyperbolic plane off an integral unimodular form with an isotropic vector.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Reps

open Matrix Finset Inputs Inputs.BB

noncomputable section

variable {n m : ℕ}

/-! ### Block sums -/

/-- `diag(c, B)`. -/
abbrev cb {R : Type} [Zero R] (c : R) (B : Mat m R) : Mat (m + 1) R := cornerBlockSucc c B

section Ring

variable {R : Type} [CommRing R]

lemma det_of_col_zero (M : Mat (m + 1) R) (h : ∀ i : Fin m, M i.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

lemma det_cb (c : R) (B : Mat m R) : (cb c B).det = c * B.det := by
  rw [det_of_col_zero _ (fun i => rfl)]
  rfl

lemma transpose_cb (c : R) (B : Mat m R) : (cb c B)ᵀ = cb c Bᵀ := by
  refine ext_fin_succ rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

lemma pb_cb (c d : R) (P B : Mat m R) : pb (cb d P) (cb c B) = cb (d * c * d) (pb P B) := by
  simp only [pb, transpose_cb, cb, cornerBlockSucc_mul_cornerBlockSucc]

lemma bf_cb (c : R) (B : Mat m R) (x y : Fin (m + 1) → R) :
    bf (cb c B) x y = c * x 0 * y 0 + bf B (Fin.tail x) (Fin.tail y) := by
  simp only [bf, dotProduct, mulVec, Fin.sum_univ_succ, cornerBlockSucc_zero_zero,
    cornerBlockSucc_zero_succ, cornerBlockSucc_succ_zero, cornerBlockSucc_succ_succ, zero_mul,
    sum_const_zero, add_zero, zero_add, Fin.tail]
  ring

lemma bf_diag (d x y : Fin n → R) : bf (diagonal d) x y = ∑ i, d i * (x i * y i) := by
  simp only [bf, dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

lemma cb_diag (c : R) (d : Fin m → R) : cb c (diagonal d) = diagonal (Fin.cons c d) := by
  refine ext_fin_succ (by simp) (fun j => ?_) (fun i => ?_) (fun i j => ?_)
  · simp [(Fin.succ_ne_zero j).symm]
  · simp
  · simp [diagonal_apply]

lemma gram_cons (A : Mat (m + 1) R) (hA : Aᵀ = A) (e : Fin (m + 1) → R)
    (y : Fin m → Fin (m + 1) → R) (h : ∀ i, bf A e (y i) = 0) :
    gram A (Fin.cons e y) = cb (bf A e e) (Matrix.of fun i j => bf A (y i) (y j)) := by
  refine ext_fin_succ rfl (fun j => h j) (fun i => ?_) (fun i j => rfl)
  exact (bf_comm hA _ _).trans (h i)

/-- `±1`. -/
def sgn1 (R : Type) [CommRing R] (b : Bool) : R := if b then 1 else -1

/-- The diagonal form with entries `±1`. -/
def dg (R : Type) [CommRing R] (ε : Fin n → Bool) : Mat n R := diagonal fun i => sgn1 R (ε i)

lemma cb_dg (b : Bool) (ε : Fin m → Bool) : cb (sgn1 R b) (dg R ε) = dg R (Fin.cons b ε) := by
  rw [dg, dg, cb_diag]
  congr 1
  ext i
  induction i using Fin.cases <;> rfl

lemma sgn1_mul_self (b : Bool) : sgn1 R b * sgn1 R b = 1 := by cases b <;> simp [sgn1]

lemma dg_mul_self (ε : Fin n → Bool) : dg R ε * dg R ε = 1 := by
  rw [dg, diagonal_mul_diagonal]; simp [sgn1_mul_self]

end Ring

lemma castM_cb (R : Type) [CommRing R] (c : ℤ) (B : Mat m ℤ) :
    castM R (cb c B) = cb (c : R) (castM R B) := by
  refine ext_fin_succ rfl (fun _ => Int.cast_zero) (fun _ => Int.cast_zero) (fun _ _ => rfl)

/-! ### Congruence -/

/-- `A` is congruent to `B`. -/
def Cg {K : Type} [Field K] (A B : Mat n K) : Prop := ∃ P : Mat n K, pb P A = B

section Field

variable {K : Type} [Field K] [CharZero K]

lemma Cg.refl (A : Mat n K) : Cg A A := ⟨1, pb_one A⟩

lemma Cg.trans {A B C : Mat n K} (h : Cg A B) (h' : Cg B C) : Cg A C := by
  obtain ⟨P, rfl⟩ := h; obtain ⟨Q, rfl⟩ := h'
  exact ⟨P * Q, (pb_pb _ _ _).symm⟩

lemma Cg.symm {A B : Mat n K} (hB : B.det ≠ 0) (h : Cg A B) : Cg B A := by
  obtain ⟨P, rfl⟩ := h
  have hP : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]; rintro e; apply hB; rw [det_pb, e]; simp
  exact ⟨P⁻¹, by rw [pb_pb, mul_nonsing_inv _ hP, pb_one]⟩

lemma Cg.ext (c : K) {A B : Mat m K} (h : Cg A B) : Cg (cb c A) (cb c B) := by
  obtain ⟨P, rfl⟩ := h
  exact ⟨cb 1 P, by rw [pb_cb, one_mul, mul_one]⟩

lemma cg_of_gram {A B : Mat n K} (y : Fin n → Fin n → K) (h : gram A y = B) : Cg A B :=
  ⟨cols y, by rw [← gram_eq, h]⟩

lemma det_dg_ne (ε : Fin n → Bool) : (dg K ε).det ≠ 0 := fun e => by
  have := congrArg det (dg_mul_self (R := K) ε)
  rw [det_mul, e] at this; simp at this

lemma sgn1_ne (b : Bool) : sgn1 K b ≠ 0 := by cases b <;> simp [sgn1]

lemma exists_diag {A : Mat n K} (hA : Aᵀ = A) (hd : A.det ≠ 0) :
    ∃ (P : Mat n K) (d : Fin n → K), IsUnit P.det ∧ (∀ i, d i ≠ 0) ∧ pb P A = diagonal d := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨P, d, hP, h⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal (A := A) hA
  have hP' := (isUnit_iff_isUnit_det P).1 hP
  refine ⟨P, d, hP', fun i => ?_, h⟩
  have : (pb P A).det ≠ 0 := by rw [det_pb]; exact mul_ne_zero (pow_ne_zero _ hP'.ne_zero) hd
  change Pᵀ * A * P = _ at h
  rw [pb, h, det_diagonal] at this
  exact prod_ne_zero_iff.1 this i (mem_univ i)

lemma mulVec_ne_zero {P : Mat n K} (hP : IsUnit P.det) {x : Fin n → K} (hx : x ≠ 0) :
    P *ᵥ x ≠ 0 := fun e => hx (by
  have := congrArg (P⁻¹ *ᵥ ·) e
  simpa [mulVec_mulVec, nonsing_inv_mul _ hP] using this)

/-- Cancellation of a leading entry `c ≠ 0`. -/
lemma cancel_diag {C : Mat m K} (hC : Cᵀ = C) {c : K} (hc : c ≠ 0) {d : Fin (m + 1) → K}
    {i : Fin (m + 1)} (hi : d i = c) (h : Cg (cb c C) (diagonal d)) :
    Cg C (diagonal (d ∘ i.succAbove)) := by
  obtain ⟨P, hP⟩ := h
  set E := cb c C with hE
  have hEs : Eᵀ = E := by rw [hE, transpose_cb, hC]
  have hcol : ∀ j k, bf E (cl P j) (cl P k) = diagonal d j k := fun j k => by rw [← pb_cl, hP]
  have hii : bf E (cl P i) (cl P i) = c := by rw [hcol, diagonal_apply_eq, hi]
  obtain ⟨g, hg, hgi, -⟩ := moves_of_eq hEs (a := cl P i) (b := eb 0)
    (by rw [hii]; exact hc) (by rw [hii, bf_eb]; rfl)
  have iso : ∀ j k, bf E (g *ᵥ cl P j) (g *ᵥ cl P k) = diagonal d j k := fun j k => by
    rw [← bf_pb, hg, hcol]
  have h0 : ∀ j : Fin m, (g *ᵥ cl P (i.succAbove j)) 0 = 0 := fun j => by
    have := iso i (i.succAbove j)
    rw [hgi, bf_eb_left, diagonal_apply_ne _ (Fin.succAbove_ne i j).symm] at this
    simp [hE, Fin.sum_univ_succ, hc] at this
    exact this
  refine cg_of_gram (fun j => Fin.tail (g *ᵥ cl P (i.succAbove j))) ?_
  ext j k
  have := iso (i.succAbove j) (i.succAbove k)
  rw [hE, bf_cb, h0, mul_zero, zero_mul, zero_add] at this
  change bf C _ _ = _
  rw [this]
  simp [diagonal_apply]

end Field

/-! ### Splitting off a plane -/

/-- Integral symmetric matrices of determinant `±1`. -/
def Un (A : Mat n ℤ) : Prop := Aᵀ = A ∧ IsUnit A.det

lemma Un.ext {A : Mat m ℤ} (h : Un A) (b : Bool) : Un (cb (sgn1 ℤ b) A) :=
  ⟨by rw [transpose_cb, h.1], by
    rw [det_cb]; exact (IsUnit.of_mul_eq_one _ (sgn1_mul_self b)).mul h.2⟩

lemma Un.det_ne {A : Mat n ℤ} (h : Un A) : (castM ℚ A).det ≠ 0 := by
  rw [castM_det]; exact_mod_cast h.2.ne_zero

lemma exists_ker_basis {M : Type} [AddCommGroup M] (b₀ : Module.Basis (Fin (m + 1)) ℤ M)
    {f : M →ₗ[ℤ] ℤ} {x : M} (hf : f x = 1) :
    ∃ (b : Module.Basis (Fin m) ℤ (LinearMap.ker f)) (c : Module.Basis (Fin (m + 1)) ℤ M),
      c 0 = x ∧ ∀ i, c i.succ = b i := by
  obtain ⟨k, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid b₀ (LinearMap.ker f)
  obtain ⟨c, hc0, hc⟩ := b.exists_basis_finCons_of_apply_eq_one hf
  obtain rfl : m = k := by simpa using Fintype.card_congr (b₀.indexEquiv c)
  exact ⟨b, c, hc0, hc⟩

/-- The functional `x ↦ bf A v x`. -/
def bfl (A : Mat n ℤ) (v : Fin n → ℤ) : (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun x := bf A v x
  map_add' x y := bf_add_right A v x y
  map_smul' k x := bf_smul_right A k v x

lemma bfl_apply (A : Mat n ℤ) (v x : Fin n → ℤ) : bfl A v x = bf A v x := rfl

lemma exists_partner {A : Mat n ℤ} (hA : Un A) {v : Fin n → ℤ} (hv : TauCeti.IsPrimitive v) :
    ∃ w, bf A v w = 1 := by
  obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.1 hv
  let u : Fin n → ℤ := fun i => f (Pi.single i 1)
  refine ⟨A⁻¹ *ᵥ u, ?_⟩
  rw [bf, mulVec_mulVec, mul_nonsing_inv _ hA.2, one_mulVec, ← hf]
  conv_rhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  exact sum_congr rfl fun i _ => (f.map_smul (v i) _).symm

/-- A nonzero rational isotropic vector gives a primitive integral one. -/
lemma exists_prim {A : Mat n ℤ} {x : Fin n → ℚ} (hx : x ≠ 0) (h0 : bf (castM ℚ A) x x = 0) :
    ∃ v, TauCeti.IsPrimitive v ∧ bf A v v = 0 := by
  obtain ⟨d, hd, Z, hZ⟩ := exists_den (cols fun _ => x)
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hn : 0 < n := by
    rcases n with _ | n
    · exact absurd (Subsingleton.elim _ _) hx
    · omega
  let z : Fin n → ℤ := fun i => Z i ⟨0, hn⟩
  have hz' : cv ℚ z = (d : ℚ) • x := funext fun i => congrFun (congrFun hZ i) ⟨0, hn⟩
  have hz0 : z ≠ 0 := by
    intro e
    rw [e] at hz'
    have : (d : ℚ) • x = 0 := by rw [← hz']; ext; simp [cv]
    exact hx ((smul_eq_zero.1 this).resolve_left hd0)
  have hzz : bf A z z = 0 := by
    have := bf_cv ℚ A z z
    rw [hz', bf_smul_left, bf_smul_right, h0, mul_zero, mul_zero] at this
    exact_mod_cast this.symm
  obtain ⟨e, v, he, hv, hzv⟩ := TauCeti.exists_eq_zsmul_isPrimitive hz0
  refine ⟨v, hv, ?_⟩
  rw [hzv] at hzz
  change bf A (e • v) (e • v) = 0 at hzz
  rw [bf_smul_left, bf_smul_right] at hzz
  simpa [he.ne'] using hzz

/-- An integral basis adapted to a primitive isotropic vector. -/
lemma exists_split_basis {A : Mat (m + 2) ℤ} (hA : Un A) {v : Fin (m + 2) → ℤ}
    (hv : TauCeti.IsPrimitive v) (h0 : bf A v v = 0) :
    ∃ (w : Fin (m + 2) → ℤ) (y : Fin m → Fin (m + 2) → ℤ), bf A v w = 1 ∧
      (∀ i, bf A v (y i) = 0 ∧ bf A w (y i) = 0) ∧
      Un (Matrix.of fun i j => bf A (y i) (y j)) := by
  obtain ⟨w, hw⟩ := exists_partner hA hv
  obtain ⟨b, c, hc0, hc⟩ := exists_ker_basis (Pi.basisFun ℤ _) (f := bfl A v) hw
  let v' : LinearMap.ker (bfl A v) := ⟨v, h0⟩
  let g := (bfl A w).comp (LinearMap.ker (bfl A v)).subtype
  obtain ⟨b', c', hc0', hc'⟩ := exists_ker_basis b (f := g) (x := v')
    ((bf_comm hA.1 w v).trans hw)
  obtain ⟨c₂, e0, e1⟩ := c'.exists_basis_finCons_of_apply_eq_one (f := bfl A v) (v := w) hw
  let y : Fin m → Fin (m + 2) → ℤ := fun i => (b' i).1.1
  have hy : ∀ i, bf A v (y i) = 0 ∧ bf A w (y i) = 0 := fun i => ⟨(b' i).1.2, (b' i).2⟩
  refine ⟨w, y, hw, hy, ?_, ?_⟩
  · ext i j; exact bf_comm hA.1 _ _
  have hdet : IsUnit (cols c₂).det := (Pi.basisFun ℤ (Fin (m + 2))).isUnit_det c₂
  set G := pb (cols c₂) A with hG
  have hGu : IsUnit G.det := by rw [hG, det_pb]; exact (hdet.pow 2).mul hA.2
  have g0 : c₂ 0 = w := e0
  have g1 : c₂ (Fin.succ 0) = v := by rw [e1, hc0']
  have g2 : ∀ i, c₂ i.succ.succ = y i := fun i => by rw [e1, hc']
  have G_apply : ∀ i j, G i j = bf A (c₂ i) (c₂ j) := fun i j => pb_apply _ _ _ _
  refine isUnit_det_of_right_inverse (B := G⁻¹.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)) ?_
  ext i j
  have := congrFun (congrFun (mul_nonsing_inv _ hGu) i.succ.succ) j.succ.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ] at this
  simp only [G_apply, g0, g1, g2, bf_comm hA.1 (y i) w, bf_comm hA.1 (y i) v, (hy i).1, (hy i).2,
    zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact this

/-- Splitting off `⟨1, -1⟩` over `ℚ`. -/
lemma split {A : Mat (m + 2) ℤ} (hA : Un A) {x : Fin (m + 2) → ℚ} (hx : x ≠ 0)
    (h0 : bf (castM ℚ A) x x = 0) :
    ∃ B : Mat m ℤ, Un B ∧ Cg (castM ℚ A) (cb (sgn1 ℚ true) (cb (sgn1 ℚ false) (castM ℚ B))) := by
  obtain ⟨v, hv, hvv⟩ := exists_prim hx h0
  obtain ⟨w, y, hvw, hy, hB⟩ := exists_split_basis hA hv hvv
  refine ⟨_, hB, ?_⟩
  set Q := castM ℚ A
  have hQ : Qᵀ = Q := castM_symm ℚ hA.1
  set c : ℚ := ((bf A w w : ℤ) : ℚ)
  set V := cv ℚ v
  set W := cv ℚ w
  have a1 : bf Q V V = 0 := by simp [Q, V, bf_cv, hvv]
  have a2 : bf Q V W = 1 := by simp [Q, V, W, bf_cv, hvw]
  have a3 : bf Q W V = 1 := (bf_comm hQ _ _).trans a2
  have a4 : bf Q W W = c := bf_cv ℚ A w w
  have a5 : ∀ i, bf Q V (cv ℚ (y i)) = 0 := fun i => by simp [Q, V, bf_cv, (hy i).1]
  have a6 : ∀ i, bf Q W (cv ℚ (y i)) = 0 := fun i => by simp [Q, W, bf_cv, (hy i).2]
  let e := W + ((1 - c) / 2) • V
  let f := W + ((-1 - c) / 2) • V
  let Y : Fin m → Fin (m + 2) → ℚ := fun i => cv ℚ (y i)
  refine cg_of_gram (Fin.cons e (Fin.cons f Y)) ?_
  have he : bf Q e e = sgn1 ℚ true := by
    simp only [e, bf_add_left, bf_add_right, bf_smul_left, bf_smul_right, a1, a2, a3, a4, sgn1]
    simp; ring
  have hf : bf Q f f = sgn1 ℚ false := by
    simp only [f, bf_add_left, bf_add_right, bf_smul_left, bf_smul_right, a1, a2, a3, a4, sgn1]
    simp; ring
  have hef : bf Q e f = 0 := by
    simp only [e, f, bf_add_left, bf_add_right, bf_smul_left, bf_smul_right, a1, a2, a3, a4]
    ring
  rw [gram_cons Q hQ e _ (Fin.cases hef fun i => by
    simp only [Fin.cons_succ, e, Y, bf_add_left, bf_smul_left, a5, a6]; ring), he]
  congr 1
  refine ext_fin_succ hf (fun j => ?_) (fun i => ?_) (fun i j => bf_cv ℚ A _ _)
  · change bf Q f (cv ℚ (y j)) = 0
    simp only [f, bf_add_left, bf_smul_left, a5, a6]; ring
  · change bf Q (cv ℚ (y i)) f = 0
    rw [bf_comm hQ]
    simp only [f, bf_add_left, bf_smul_left, a5, a6]; ring

end
end LayerPart.Reps
