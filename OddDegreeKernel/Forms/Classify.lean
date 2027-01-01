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

public import OddDegreeKernel.Forms.Signs
public import OddDegreeKernel.HasseMinkowski.Meyer
public import TauCeti.LinearAlgebra.BilinearForm.ValuationRing
public import TauCeti.NumberTheory.Padics.PadicIntegers
import all OddDegreeKernel.Forms.Signs
import all TauCeti.Analysis.Normed.Ring.Units
import all TauCeti.LinearAlgebra.BilinearForm.ValuationRing
import all TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import all TauCeti.NumberTheory.Padics.PadicIntegers
import all TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Rational diagonalization of unimodular forms of odd rank

Every integral symmetric matrix of odd size and determinant `±1` is congruent over `ℚ` to a
diagonal matrix with entries `±1`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Reps

open Matrix Finset Inputs Inputs.BB Inputs.HM

noncomputable section

variable {n m : ℕ}

/-! ### Transport along ring maps -/

section Map

variable {R S : Type} [CommRing R] [CommRing S]

lemma map_pb (φ : R →+* S) (P A : Mat n R) : (pb P A).map φ = pb (P.map φ) (A.map φ) := by
  rw [pb, Matrix.map_mul, Matrix.map_mul]; rfl

lemma map_castM (φ : R →+* S) (A : Mat n ℤ) : (castM R A).map φ = castM S A := by
  ext i j; simp

lemma map_one' (φ : R →+* S) : (1 : Mat n R).map φ = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma bf_diag_self (d x : Fin n → R) : bf (diagonal d) x x = ∑ i, d i * x i ^ 2 := by
  rw [bf_diag]; simp [sq]

end Map

/-- `A` has a nonzero isotropic vector. -/
def Isot {K : Type} [CommRing K] (A : Mat n K) : Prop := ∃ x, x ≠ 0 ∧ bf A x x = 0

lemma Isot.of_pb {K : Type} [Field K] [CharZero K] {P A B : Mat n K} (hP : IsUnit P.det) (h : pb P A = B)
    (hB : Isot B) : Isot A := by
  obtain ⟨x, hx, h0⟩ := hB
  exact ⟨P *ᵥ x, mulVec_ne_zero hP hx, by rw [← bf_pb, h, h0]⟩

lemma Isot.to_pb {K : Type} [Field K] [CharZero K] {P A B : Mat n K} (hP : IsUnit P.det) (h : pb P A = B)
    (hA : Isot A) : Isot B :=
  hA.of_pb (P := P⁻¹) (isUnit_nonsing_inv_det _ hP) (by rw [← h, pb_pb, mul_nonsing_inv _ hP, pb_one])

lemma isot_diag_map {K : Type} [Field K] [CharZero K] {A : Mat n ℤ} {P : Mat n ℚ}
    {d : Fin n → ℚ} (hP : IsUnit P.det) (h : pb P (castM ℚ A) = diagonal d)
    (hA : Isot (castM K A)) : Isot (diagonal fun i => (d i : K)) := by
  let φ := Rat.castHom K
  have h1 : P.map φ * P⁻¹.map φ = 1 := by rw [← Matrix.map_mul, mul_nonsing_inv _ hP, map_one']
  refine hA.to_pb (isUnit_det_of_right_inverse h1) ?_
  rw [← map_castM φ, ← map_pb, h, diagonal_map (map_zero _)]
  rfl

/-! ### Isotropy of ternary forms -/

lemma isot_padic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hn : 2 < n) {A : Mat n ℤ} (hA : Un A) :
    Isot (castM ℚ_[p] A) := by
  set M := castM ℤ_[p] A
  have hM : M.IsSymm := castM_symm _ hA.1
  have hMd : IsUnit M.det := by rw [castM_det]; exact hA.2.map (Int.castRingHom _)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_of_isUnit_two
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hM)
    (PadicInt.isUnit_two hp)
  let w := v.reindex (v.indexEquiv (Pi.basisFun ℤ_[p] (Fin n)))
  have hw : M.toBilin'.iIsOrtho w := fun i j hij ↦ by
    simpa only [Function.onFun, w, Module.Basis.reindex_apply] using
      hv ((v.indexEquiv (Pi.basisFun ℤ_[p] (Fin n))).symm.injective.ne hij)
  have key := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun ℤ_[p] (Fin n)) w
    M.toBilin'
  rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin',
    hw.toMatrix_eq_diagonal] at key
  set P := (Pi.basisFun ℤ_[p] (Fin n)).toMatrix w
  have hP : IsUnit P.det := (Pi.basisFun ℤ_[p] (Fin n)).isUnit_det w
  have key' : pb P M = diagonal fun i => M.toBilin' (w i) (w i) := key
  have hu : ∀ i, IsUnit (M.toBilin' (w i) (w i)) := by
    have : IsUnit (pb P M).det := by rw [det_pb]; exact (hP.pow 2).mul hMd
    rw [key', det_diagonal] at this
    exact IsUnit.prod_univ_iff.1 this
  obtain ⟨x, hx, h0⟩ := HilbertSymbol.diagonal_unit_isotropic p hp hn fun i => (hu i).unit
  let φ : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have h1 : P.map φ * P⁻¹.map φ = 1 := by rw [← Matrix.map_mul, mul_nonsing_inv _ hP, map_one']
  refine Isot.of_pb (isUnit_det_of_right_inverse h1) (B := diagonal fun i => φ (M.toBilin' (w i) (w i)))
    ?_ ⟨x, hx, ?_⟩
  · rw [← map_castM φ, ← map_pb, key', diagonal_map (map_zero _)]
  · rw [bf_diag_self]; exact h0

lemma isot3_iff {K : Type} [CommRing K] (d : Fin 3 → K) :
    Isot (diagonal d) ↔ ∃ x y z : K, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      d 0 * x ^ 2 + d 1 * y ^ 2 + d 2 * z ^ 2 = 0 := by
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x 0, x 1, x 2, fun h' => hx ?_, by rwa [bf_diag_self, Fin.sum_univ_three] at h⟩
    funext i; fin_cases i; exacts [h'.1, h'.2.1, h'.2.2]
  · rintro ⟨x, y, z, h, h0⟩
    refine ⟨![x, y, z], fun e => h ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩, ?_⟩
    rwa [bf_diag_self, Fin.sum_univ_three]

lemma isot_real {d : Fin 3 → ℚ} {i j : Fin 3} (hi : 0 < d i) (hj : d j < 0) :
    Isot (diagonal fun k => (d k : ℝ)) := by
  have hij : i ≠ j := by rintro rfl; linarith
  let x : Fin 3 → ℝ := fun k => if k = i then Real.sqrt (-(d j : ℝ)) else
    if k = j then Real.sqrt (d i : ℝ) else 0
  have hs : 0 < -(d j : ℝ) := by exact_mod_cast neg_pos.mpr hj
  refine ⟨x, fun hz ↦ (Real.sqrt_pos.mpr hs).ne' (by simpa [x] using congrFun hz i), ?_⟩
  have hf (k : Fin 3) : (d k : ℝ) * x k ^ 2 =
      (if k = i then (d i : ℝ) * -(d j) else 0) + (if k = j then (d j : ℝ) * d i else 0) := by
    by_cases hki : k = i
    · subst k; simp [x, hij, Real.sq_sqrt hs.le]
    by_cases hkj : k = j
    · subst k; simp [x, hij.symm, Real.sq_sqrt (show (0 : ℝ) ≤ d i by exact_mod_cast hi.le)]
    simp [x, hki, hkj]
  rw [bf_diag_self]
  simp_rw [hf, Finset.sum_add_distrib]
  simp [mul_comm]

lemma isot3 {A : Mat 3 ℤ} (hA : Un A) {P : Mat 3 ℚ} {d : Fin 3 → ℚ} (hP : IsUnit P.det)
    (hd : ∀ i, d i ≠ 0) (h : pb P (castM ℚ A) = diagonal d) (hpos : ∃ i, 0 < d i)
    (hneg : ∃ j, d j < 0) : Isot (castM ℚ A) := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have hG := Rat.Place.exists_ternary_eq_zero_of_forall_ne (hd 0) (hd 1) (hd 2)
    (.finite ⟨2, Nat.prime_two⟩) (fun v hv => by
      cases v with
      | infinite => exact (isot3_iff fun k => (d k : ℝ)).1 (isot_real hi hj)
      | finite p =>
        have : Fact p.1.Prime := ⟨p.2⟩
        have hp : p.1 ≠ 2 := fun e => hv (by congr 1; exact Subtype.ext e)
        exact (isot3_iff fun k => (d k : ℚ_[p.1])).1
          (isot_diag_map hP h (isot_padic hp (by norm_num) hA)))
  exact Isot.of_pb hP h ((isot3_iff d).2 (Rat.exists_ternary_eq_zero_of_forall_local (hd 0) (hd 1)
    (hd 2) (hG .infinite) fun p _ => hG (.finite ⟨p, Fact.out⟩)))

/-! ### Signs -/

lemma exists_pos_of_cg {A : Mat m ℚ} {s : Bool} {d : Fin (m + 1) → ℚ}
    (hd : (diagonal d).det ≠ 0) (hc : Cg (cb (sgn1 ℚ s) A) (diagonal d)) :
    ∃ i, 0 < sgn1 ℚ s * d i := by
  by_contra hne
  push Not at hne
  obtain ⟨P, hP⟩ := hc.symm hd
  have h1 : sgn1 ℚ s * bf (diagonal d) (P *ᵥ Pi.single 0 1) (P *ᵥ Pi.single 0 1) ≤ 0 := by
    rw [bf_diag_self, mul_sum]
    exact sum_nonpos fun i _ => by
      rw [← mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (hne i) (sq_nonneg _)
  rw [← bf_pb, hP, bf_single] at h1
  change sgn1 ℚ s * sgn1 ℚ s ≤ 0 at h1
  rw [sgn1_mul_self] at h1; norm_num at h1

lemma cancel' {A : Mat m ℚ} (hA : Aᵀ = A) {s : Bool} {ε : Fin (m + 1) → Bool}
    (hc : Cg (cb (sgn1 ℚ s) A) (dg ℚ ε)) : ∃ ε', Cg A (dg ℚ ε') := by
  obtain ⟨i, hi⟩ := exists_pos_of_cg (det_dg_ne ε) hc
  have : ε i = s := by revert hi; cases ε i <;> cases s <;> simp [sgn1]
  exact ⟨_, cancel_diag hA (sgn1_ne s) (congrArg (sgn1 ℚ) this) hc⟩

lemma cast_sgn1 (s : Bool) : ((sgn1 ℤ s : ℤ) : ℚ) = sgn1 ℚ s := by cases s <;> simp [sgn1]

lemma castM_cbs (s : Bool) (A : Mat m ℤ) :
    castM ℚ (cb (sgn1 ℤ s) A) = cb (sgn1 ℚ s) (castM ℚ A) := by rw [castM_cb, cast_sgn1]

lemma cons_diag (c : ℚ) {A P : Mat m ℚ} {d : Fin m → ℚ} (hP : IsUnit P.det)
    (h : pb P A = diagonal d) :
    IsUnit (cb 1 P).det ∧ pb (cb 1 P) (cb c A) = diagonal (Fin.cons c d) :=
  ⟨by rwa [det_cb, one_mul], by rw [pb_cb, h, cb_diag, one_mul, mul_one]⟩

/-- Indefiniteness of a diagonalization. -/
def Indef (d : Fin n → ℚ) : Prop := (∃ i, 0 < d i) ∧ ∃ j, d j < 0

lemma indef_or {d : Fin n → ℚ} (hd : ∀ i, d i ≠ 0) : Indef d ∨ ∃ s, ∀ i, 0 < sgn1 ℚ s * d i := by
  by_cases hpos : ∃ i, 0 < d i
  · by_cases hneg : ∃ j, d j < 0
    · exact Or.inl ⟨hpos, hneg⟩
    · push Not at hneg
      exact Or.inr ⟨true, fun i => by simpa [sgn1] using (hneg i).lt_of_ne (hd i).symm⟩
  · push Not at hpos
    exact Or.inr ⟨false, fun i => by simpa [sgn1] using (hpos i).lt_of_ne (hd i)⟩

lemma sgn1_not (s : Bool) : sgn1 ℚ (!s) = - sgn1 ℚ s := by cases s <;> simp [sgn1]

lemma bf_two (g : Fin n → ℚ) {i j : Fin n} (hij : i ≠ j) (a b : ℚ) :
    bf (diagonal g) (a • eb i + b • eb j) (a • eb i + b • eb j) = g i * a ^ 2 + g j * b ^ 2 := by
  simp only [bf_add_left, bf_add_right, bf_smul_left, bf_smul_right, bf_eb, diagonal_apply_eq,
    diagonal_apply_ne _ hij, diagonal_apply_ne _ hij.symm]
  ring

/-- If `f` has only one entry `k` of sign opposite to `t`, no congruent diagonal form has two. -/
lemma not_two_opp {f g : Fin n → ℚ} {t : Bool} {k i j : Fin n} (hc : Cg (diagonal f) (diagonal g))
    (hf : ∀ l, l ≠ k → 0 < sgn1 ℚ t * f l) (hij : i ≠ j) (hi : sgn1 ℚ t * g i < 0)
    (hj : sgn1 ℚ t * g j < 0) : False := by
  obtain ⟨M, hM⟩ := hc
  obtain ⟨a, b, hab, hz⟩ : ∃ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧ a * M k i + b * M k j = 0 := by
    by_cases h0 : M k i = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0]⟩
    · exact ⟨M k j, - M k i, Or.inr (neg_ne_zero.2 h0), by ring⟩
  set x : Fin n → ℚ := a • eb i + b • eb j
  have h1 : sgn1 ℚ t * bf (diagonal g) x x < 0 := by
    rw [bf_two g hij]
    have e1 : sgn1 ℚ t * (g i * a ^ 2 + g j * b ^ 2) = sgn1 ℚ t * g i * a ^ 2 + sgn1 ℚ t * g j * b ^ 2 := by
      ring
    rw [e1]
    rcases hab with ha | hb
    · have := mul_neg_of_neg_of_pos hi (show 0 < a ^ 2 by positivity)
      have := mul_nonpos_of_nonpos_of_nonneg hj.le (sq_nonneg b); linarith
    · have := mul_neg_of_neg_of_pos hj (show 0 < b ^ 2 by positivity)
      have := mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg a); linarith
  have h2 : (M *ᵥ x) k = 0 := by
    simp only [x, mulVec_add, mulVec_smul, eb, mulVec_single_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, col_apply]
    exact hz
  have h3 : 0 ≤ sgn1 ℚ t * bf (diagonal f) (M *ᵥ x) (M *ᵥ x) := by
    rw [bf_diag_self, mul_sum]
    refine sum_nonneg fun l _ => ?_
    by_cases hl : l = k
    · simp [hl, h2]
    · rw [← mul_assoc]; exact mul_nonneg (hf l hl).le (sq_nonneg _)
  rw [← bf_pb, hM] at h3
  linarith

/-! ### The induction -/

/-- `A` is congruent over `ℚ` to a diagonal form with entries `±1`. -/
def Has (A : Mat n ℚ) : Prop := ∃ ε, Cg A (dg ℚ ε)

lemma has_cons {A : Mat (m + 2) ℚ} {B : Mat m ℚ}
    (hc : Cg A (cb (sgn1 ℚ true) (cb (sgn1 ℚ false) B))) (hB : Has B) : Has A := by
  obtain ⟨ε, hε⟩ := hB
  refine ⟨Fin.cons true (Fin.cons false ε), hc.trans ?_⟩
  rw [← cb_dg, ← cb_dg]
  exact (hε.ext _).ext _

lemma isot_five (hn : 5 ≤ n) {A P : Mat n ℚ} {d : Fin n → ℚ} (hP : IsUnit P.det)
    (h : pb P A = diagonal d) (hi : Indef d) : Isot A := by
  refine Isot.of_pb hP h ?_
  simp only [Isot, bf_diag_self]
  exact Rat.exists_diagonal_eq_zero_of_indefinite_of_five_le hn d hi.1 hi.2

lemma isot_of_indef {r : ℕ} {A : Mat (2 * r + 3) ℤ} (hA : Un A) {P : Mat (2 * r + 3) ℚ}
    {d : Fin (2 * r + 3) → ℚ} (hP : IsUnit P.det) (hd : ∀ i, d i ≠ 0)
    (h : pb P (castM ℚ A) = diagonal d) (hi : Indef d) : Isot (castM ℚ A) := by
  rcases r with _ | r
  · exact isot3 hA hP hd h hi.1 hi.2
  · exact isot_five (by omega) hP h hi

/-- The index of the entry `-t` in `(1, -1, ...)`. -/
def opp (t : Bool) : Fin (m + 2) := if t then Fin.succ 0 else 0

lemma opp_spec (t : Bool) (e : Fin m → ℚ) (he : ∀ i, 0 < sgn1 ℚ t * e i) :
    ∀ l : Fin (m + 2), l ≠ opp t →
      0 < sgn1 ℚ t * (Fin.cons (sgn1 ℚ true) (Fin.cons (sgn1 ℚ false) e) : Fin (m + 2) → ℚ) l := by
  refine Fin.cases (fun h => ?_) (Fin.cases (fun h => ?_) fun l _ => he l)
  · cases t <;> simp_all [opp, sgn1]
  · cases t <;> simp_all [opp, sgn1]

lemma two_opp (s t : Bool) (d : Fin (m + 3) → ℚ) (hd : ∀ i, 0 < sgn1 ℚ s * d i) :
    ∃ i j : Fin (m + 5), i ≠ j ∧
      sgn1 ℚ t * (Fin.cons (sgn1 ℚ (!s)) (Fin.cons (sgn1 ℚ (!s)) d) : Fin (m + 5) → ℚ) i < 0 ∧
      sgn1 ℚ t * (Fin.cons (sgn1 ℚ (!s)) (Fin.cons (sgn1 ℚ (!s)) d) : Fin (m + 5) → ℚ) j < 0 := by
  have hne : (0 : Fin (m + 5)) ≠ Fin.succ 0 := (Fin.succ_ne_zero _).symm
  have hne' : (Fin.succ (Fin.succ 0) : Fin (m + 5)) ≠ Fin.succ (Fin.succ (Fin.succ 0)) :=
    fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ e)).symm
  have h0 := hd 0
  have h1 := hd (Fin.succ 0)
  cases t <;> cases s <;> simp only [sgn1, Bool.not_true, Bool.not_false, if_true] at h0 h1 ⊢
  · exact ⟨_, _, hne, by simp, by simp⟩
  · exact ⟨_, _, hne', by change -1 * d 0 < 0; simpa using h0,
      by change -1 * d (Fin.succ 0) < 0; simpa using h1⟩
  · exact ⟨_, _, hne', by change 1 * d 0 < 0; simpa using h0,
      by change 1 * d (Fin.succ 0) < 0; simpa using h1⟩
  · exact ⟨_, _, hne, by simp, by simp⟩

lemma indef_cons (s : Bool) (d : Fin (m + 1) → ℚ) (hd : 0 < sgn1 ℚ s * d 0) :
    Indef (Fin.cons (sgn1 ℚ (!s)) (Fin.cons (sgn1 ℚ (!s)) d) : Fin (m + 3) → ℚ) := by
  cases s
  · exact ⟨⟨0, by simp [sgn1]⟩, ⟨Fin.succ (Fin.succ 0), by
      change d 0 < 0; simpa [sgn1] using hd⟩⟩
  · exact ⟨⟨Fin.succ (Fin.succ 0), by change 0 < d 0; simpa [sgn1] using hd⟩, ⟨0, by simp [sgn1]⟩⟩

lemma cg_inv {A B P : Mat n ℚ} (hP : IsUnit P.det) (h : pb P A = B) : Cg B A :=
  ⟨P⁻¹, by rw [← h, pb_pb, mul_nonsing_inv _ hP, pb_one]⟩

/-- The definite case. -/
lemma has_of_def {A : Mat (m + 3) ℤ} (hA : Un A) {P : Mat (m + 3) ℚ}
    {d : Fin (m + 3) → ℚ} (hP : IsUnit P.det) (h : pb P (castM ℚ A) = diagonal d) {s : Bool}
    (hs : ∀ i, 0 < sgn1 ℚ s * d i)
    (ih : ∀ (B : Mat (m + 3) ℤ) (Q : Mat (m + 3) ℚ) (e : Fin (m + 3) → ℚ), Un B →
      IsUnit Q.det → (∀ i, e i ≠ 0) → pb Q (castM ℚ B) = diagonal e → Indef e →
      Has (castM ℚ B)) :
    Has (castM ℚ A) := by
  set E := cb (sgn1 ℤ (!s)) (cb (sgn1 ℤ (!s)) A) with hE
  have hEu : Un E := (hA.ext _).ext _
  have hEq : castM ℚ E = cb (sgn1 ℚ (!s)) (cb (sgn1 ℚ (!s)) (castM ℚ A)) := by
    rw [hE, castM_cbs, castM_cbs]
  obtain ⟨hP1, h1⟩ := cons_diag (sgn1 ℚ (!s)) hP h
  obtain ⟨hP2, h2⟩ := cons_diag (sgn1 ℚ (!s)) hP1 h1
  rw [← hEq] at h2
  obtain ⟨x, hx, h0⟩ := isot_five (n := m + 5) (by omega) hP2 h2 (indef_cons s d (hs 0))
  obtain ⟨B, hB, hc⟩ := split hEu hx h0
  have hAs := castM_symm ℚ hA.1
  have hA1 : (cb (sgn1 ℚ (!s)) (castM ℚ A))ᵀ = cb (sgn1 ℚ (!s)) (castM ℚ A) := by
    rw [transpose_cb, hAs]
  obtain ⟨Q, e, hQ, he, hQe⟩ := exists_diag (castM_symm ℚ hB.1) hB.det_ne
  rcases indef_or he with hind | ⟨t, ht⟩
  · rw [hEq] at hc
    obtain ⟨ε, hε⟩ := has_cons hc (ih B Q e hB hQ he hQe hind)
    obtain ⟨ε', hε'⟩ := cancel' hA1 hε
    exact cancel' hAs hε'
  exfalso
  obtain ⟨Q1, k1⟩ := cons_diag (sgn1 ℚ false) hQ hQe
  obtain ⟨Q2, k2⟩ := cons_diag (sgn1 ℚ true) Q1 k1
  obtain ⟨i, j, hij, hi, hj⟩ := two_opp s t d hs
  exact not_two_opp (((cg_inv Q2 k2).trans (hc.symm (by
    rw [det_cb, det_cb]; exact mul_ne_zero (sgn1_ne _) (mul_ne_zero (sgn1_ne _) hB.det_ne)))).trans ⟨_, h2⟩) (opp_spec t e ht)
    hij hi hj

lemma has_one {A : Mat 1 ℤ} (hA : Un A) : Has (castM ℚ A) := by
  have key : ∀ b, A 0 0 = sgn1 ℤ b → Has (castM ℚ A) := fun b hb => ⟨fun _ => b, 1, by
    rw [pb_one]; ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [dg, hb, cast_sgn1]⟩
  have := hA.2
  rw [det_fin_one, Int.isUnit_iff] at this
  rcases this with h | h
  · exact key true h
  · exact key false h

/-- Every unimodular form of odd rank is rationally a sum of `±1`. -/
theorem has_of_un : ∀ (r : ℕ) (A : Mat (2 * r + 1) ℤ), Un A → Has (castM ℚ A)
  | 0, A, hA => has_one hA
  | r + 1, A, hA => by
    have step : ∀ (B : Mat (2 * r + 3) ℤ) (Q : Mat (2 * r + 3) ℚ) (e : Fin (2 * r + 3) → ℚ),
        Un B → IsUnit Q.det → (∀ i, e i ≠ 0) → pb Q (castM ℚ B) = diagonal e → Indef e →
        Has (castM ℚ B) := fun B Q e hB hQ he h hI => by
      obtain ⟨x, hx, h0⟩ := isot_of_indef (r := r) hB hQ he h hI
      obtain ⟨C, hC, hc⟩ := split hB hx h0
      exact has_cons hc (has_of_un r C hC)
    obtain ⟨P, d, hP, hd, h⟩ := exists_diag (castM_symm ℚ hA.1) hA.det_ne
    rcases indef_or hd with hI | ⟨s, hs⟩
    · exact step A P d hA hP hd h hI
    · exact has_of_def (m := 2 * r) hA hP h hs step

end
end LayerPart.Reps
