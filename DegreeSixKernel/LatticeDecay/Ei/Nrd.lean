/-
Part of the original code: https://github.com/constantterm/gln (anonymous), Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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
public import DegreeSixKernel.KernelCore.Loc.Sub
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Reduced trace and norm of a cubic division algebra over a field of characteristic zero.

The definitions and lemmas on the reduced trace and norm are adapted from
`GaussianModel/SteinbergRankThree/ArithmeticGroup/ReducedNorm.lean` of
https://github.com/constantterm/gln, licensed under Apache 2.0. Changes: the statements and
proofs were rewritten for the setting of this file, with other names, definitions and
imports; the file was given a `module` header and its declarations were made public. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open TensorProduct Module Polynomial TauCeti KernelCore
open scoped Quaternion

noncomputable section
abbrev M3 (K : Type) : Type := Matrix (Fin 3) (Fin 3) K

/-- `A` is a central division algebra of degree 3 over `F`. -/
class IsCub (F A : Type) [Field F] [DivisionRing A] [Algebra F A] : Prop where
  central : Algebra.IsCentral F A
  finrank_eq : finrank F A = 9

attribute [instance] IsCub.central

instance (F A : Type) [Field F] [DivisionRing A] [Algebra F A] [IsCub F A] :
    FiniteDimensional F A :=
  Module.finite_of_finrank_pos (by simp [IsCub.finrank_eq (F := F) (A := A)])

section Mat

variable {K : Type} [CommRing K]

theorem six_mul_det (A : M3 K) :
    6 * A.det = A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace := by
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, pow_three, sq, Matrix.mul_apply,
    Fin.sum_univ_three]; ring

theorem two_mul_trace_adjugate (A : M3 K) :
    2 * A.adjugate.trace = A.trace ^ 2 - (A ^ 2).trace := by
  simp [Matrix.adjugate_fin_three, Matrix.trace_fin_three, sq, Matrix.mul_apply,
    Fin.sum_univ_three]; ring

theorem cube_eq (A : M3 K) :
    A ^ 3 = A.trace • A ^ 2 - A.adjugate.trace • A + algebraMap K _ A.det := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three, Matrix.trace_fin_three,
    Matrix.det_fin_three, pow_three, sq, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.algebraMap_matrix_apply] <;> ring

end Mat

variable {F A : Type} [Field F] [CharZero F] [DivisionRing A] [Algebra F A] [IsCub F A]

variable (F) in
/-- The reduced trace. -/
def tr : A →ₗ[F] F := (3 : F)⁻¹ • (LinearMap.trace F A ∘ₗ (Algebra.lmul F A).toLinearMap)

theorem tr_apply (x : A) : tr F x = (3 : F)⁻¹ * LinearMap.trace F A (Algebra.lmul F A x) := rfl

@[simp] theorem tr_one : tr F (1 : A) = 3 := by
  rw [tr_apply, map_one, LinearMap.trace_one, IsCub.finrank_eq]; norm_num

@[simp] theorem tr_algebraMap (a : F) : tr F (algebraMap F A a) = 3 * a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, tr_one, smul_eq_mul, mul_comm]

theorem tr_comm (x y : A) : tr F (x * y) = tr F (y * x) := by
  simp only [tr_apply, map_mul]; rw [LinearMap.trace_mul_comm]

theorem eq_zero_of_tr {x : A} (h : ∀ y, tr F (x * y) = 0) : x = 0 :=
  by_contra fun n ↦ by simpa [n] using h x⁻¹

theorem exists_eq_tr (f : A →ₗ[F] F) : ∃ c, ∀ x, f x = tr F (c * x) := by
  have i : Function.Injective ((LinearMap.mul F A).compr₂ (tr F)) :=
    (injective_iff_map_eq_zero _).2 fun x h ↦ eq_zero_of_tr (F := F) fun y ↦
      LinearMap.congr_fun h y
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := F) (V := A)).symm).1 i f
  exact ⟨c, fun _ ↦ rfl⟩

/-- Every trace-like functional is a multiple of the reduced trace. -/
theorem tr_unique {V : Type} [AddCommGroup V] [Module F V] (f : A →ₗ[F] V)
    (h : ∀ x y, f (x * y) = f (y * x)) (x : A) : (3 : F) • f x = tr F x • f 1 := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff F]; intro φ
  obtain ⟨c, e⟩ := exists_eq_tr (φ ∘ₗ f)
  simp only [LinearMap.comp_apply] at e
  obtain ⟨a, rfl⟩ := (Algebra.IsCentral.mem_center_iff F (x := c)).1 <|
    Subalgebra.mem_center_iff.2 fun x ↦ sub_eq_zero.1 <| eq_zero_of_tr (F := F) fun y ↦ by
      rw [sub_mul, map_sub, mul_assoc, tr_comm, mul_assoc, mul_assoc, ← e, ← e, h, sub_self]
  simp only [← Algebra.smul_def, map_smul] at e
  simp only [map_sub, map_smul, e, tr_one, smul_eq_mul]; ring

variable (F) in
/-- The reduced norm, as a function. -/
def nrFun (x : A) : F := 6⁻¹ * (tr F x ^ 3 - 3 * tr F x * tr F (x ^ 2) + 2 * tr F (x ^ 3))

variable (F) in
/-- The middle coefficient of the reduced characteristic polynomial. -/
def mid (x : A) : F := 2⁻¹ * (tr F x ^ 2 - tr F (x ^ 2))

section Rep

variable {K : Type} [CommRing K] [Algebra F K] (φ : A →ₐ[F] M3 K)

theorem trace_rep (x : A) : (φ x).trace = algebraMap F K (tr F x) := by
  have := tr_unique (V := K) ((Matrix.traceLinearMap (Fin 3) F K) ∘ₗ φ.toLinearMap)
    (fun x y ↦ by simpa using Matrix.trace_mul_comm _ _) x
  refine smul_right_injective K (three_ne_zero (α := F)) (this.trans ?_)
  simp [Algebra.smul_def, map_ofNat, mul_comm]

theorem det_rep (x : A) : (φ x).det = algebraMap F K (nrFun F x) := by
  have e : algebraMap F K 6⁻¹ * 6 = 1 := by
    rw [← map_ofNat (algebraMap F K) 6, ← map_mul]; simp
  rw [← one_mul (φ x).det, ← e, mul_assoc, six_mul_det]
  simp [nrFun, ← trace_rep φ, map_ofNat]

theorem trace_adjugate_rep (x : A) : (φ x).adjugate.trace = algebraMap F K (mid F x) := by
  have e : algebraMap F K 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap F K) 2, ← map_mul]; simp
  rw [← one_mul (φ x).adjugate.trace, ← e, mul_assoc, two_mul_trace_adjugate]
  simp [mid, ← trace_rep φ]

end Rep

variable (F A) in
/-- A chosen splitting. -/
def spl : A →ₐ[F] M3 (AlgebraicClosure F) :=
  (Ord.nonempty_splitting (n := 3) (IsCub.finrank_eq (F := F) (A := A))).some

variable (F) in
/-- The reduced norm. -/
def nr : A →* F where
  toFun := nrFun F
  map_one' := (algebraMap F (AlgebraicClosure F)).injective (by rw [← det_rep (spl F A)]; simp)
  map_mul' x y := (algebraMap F (AlgebraicClosure F)).injective (by
    rw [map_mul, ← det_rep (spl F A), ← det_rep (spl F A), ← det_rep (spl F A)]; simp)

theorem nr_apply (x : A) :
    nr F x = 6⁻¹ * (tr F x ^ 3 - 3 * tr F x * tr F (x ^ 2) + 2 * tr F (x ^ 3)) := rfl

theorem det_rep' {K : Type} [CommRing K] [Algebra F K] (φ : A →ₐ[F] M3 K) (x : A) :
    (φ x).det = algebraMap F K (nr F x) := det_rep φ x

@[simp] theorem nr_algebraMap (a : F) : nr F (algebraMap F A a) = a ^ 3 := by
  rw [nr_apply, ← map_pow (algebraMap F A), ← map_pow (algebraMap F A), tr_algebraMap,
    tr_algebraMap, tr_algebraMap]; ring

@[simp] theorem nr_zero : nr F (0 : A) = 0 := by simpa using nr_algebraMap (A := A) (0 : F)

@[simp] theorem nr_eq_zero {x : A} : nr F x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun n ↦ ((Ne.isUnit n).map (nr F)).ne_zero h, by simp +contextual⟩

theorem nr_ne {x : A} (h : x ≠ 0) : nr F x ≠ 0 := nr_eq_zero.not.2 h

theorem ne_of_nr {x : A} (h : nr F x ≠ 0) : x ≠ 0 := fun e ↦ h (nr_eq_zero.2 e)

theorem nr_inv (x : A) : nr F x⁻¹ = (nr F x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ h, map_one])

theorem nr_smul (a : F) (x : A) : nr F (a • x) = a ^ 3 * nr F x := by
  rw [Algebra.smul_def, map_mul, nr_algebraMap]

/-- Cayley-Hamilton. -/
theorem cube_eq_A (x : A) :
    x ^ 3 = tr F x • x ^ 2 - mid F x • x + algebraMap F A (nr F x) := by
  apply (spl F A).toRingHom.injective
  change spl F A _ = spl F A _
  simp only [map_add, map_sub, map_pow, map_smul, AlgHom.commutes]
  rw [cube_eq, det_rep', trace_rep, trace_adjugate_rep, algebraMap_smul, algebraMap_smul,
    ← IsScalarTower.algebraMap_apply]

/-! ## Subfields -/

section Emb

variable {L : Type} [Field L] [Algebra F L] (f : L →ₐ[F] A) (hL : finrank F L = 3)
include hL

theorem finrank_bcm : finrank L (BaseChangeModule f) = 3 := by
  have := BaseChangeModule.finrank_mul_finrank f
  rw [hL, IsCub.finrank_eq] at this; omega

theorem tr_emb (y : L) : tr F (f y) = Algebra.trace F L y := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  let u : Module.End L (BaseChangeModule f) := algebraMap L _ y
  have hu : (BaseChangeModule.of f).symm.conj (u.restrictScalars F) =
      LinearMap.mulRight F (f y) := by
    ext z; simp [u, LinearEquiv.conj_apply]
  have h1 : LinearMap.trace F A (LinearMap.mulRight F (f y)) = 3 * Algebra.trace F L y := by
    rw [← hu, LinearMap.trace_conj', LinearMap.trace_restrictScalars]
    have : LinearMap.trace L _ u = (3 : F) • y := by
      simp only [u, Algebra.algebraMap_eq_smul_one (A := Module.End L _), map_smul,
        LinearMap.trace_one, finrank_bcm f hL]
      simp [Algebra.smul_def, mul_comm, map_ofNat]
    rw [this, map_smul, smul_eq_mul]
  let r : A →ₗ[F] F := LinearMap.trace F A ∘ₗ (LinearMap.mul F A).flip
  have h2 := tr_unique r (fun a b ↦ by
    have : ∀ a b : A, LinearMap.mulRight F (a * b) =
        LinearMap.mulRight F b * LinearMap.mulRight F a := fun a b ↦ by ext; simp [mul_assoc]
    change LinearMap.trace F A (LinearMap.mulRight F (a * b)) =
      LinearMap.trace F A (LinearMap.mulRight F (b * a))
    rw [this, this b, LinearMap.trace_mul_comm]) (f y)
  have h3 : r 1 = 9 := by
    change LinearMap.trace F A (LinearMap.mulRight F 1) = 9
    rw [show LinearMap.mulRight F (1 : A) = 1 by ext; simp, LinearMap.trace_one,
      IsCub.finrank_eq]; norm_num
  change (3 : F) * LinearMap.trace F A (LinearMap.mulRight F (f y)) = tr F (f y) * r 1 at h2
  rw [h1, h3] at h2
  linear_combination -h2 / 9

theorem nr_emb (y : L) : nr F (f y) = Algebra.norm F y := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  let b := finBasisOfFinrankEq F L hL
  let ρ : L →ₐ[F] M3 F := Algebra.leftMulMatrix b
  have ht : ∀ z, (ρ z).trace = Algebra.trace F L z := fun z ↦ by
    rw [Algebra.trace_eq_matrix_trace b]
  have hn : (ρ y).det = Algebra.norm F y := (Algebra.norm_eq_matrix_det b y).symm
  have := six_mul_det (ρ y)
  rw [← map_pow, ← map_pow, ht, ht, ht, hn] at this
  rw [nr_apply, ← map_pow f, ← map_pow f, tr_emb f hL, tr_emb f hL, tr_emb f hL, ← this]; ring

end Emb

theorem deg_eq_three : TauCeti.Algebra.deg F A = 3 :=
  TauCeti.Algebra.deg_eq_of_finrank_eq_sq (n := 3) IsCub.finrank_eq

theorem mem_range_of_comm {L : Type} [Field L] [Algebra F L] (f : L →ₐ[F] A)
    (hL : finrank F L = 3) {z : A} (hz : ∀ y, f y * z = z * f y) : ∃ y, f y = z :=
  Loc.mem_range_of_commute f (hL.trans deg_eq_three.symm) hz

/-- Every element lies in a cubic subfield. -/
theorem exists_sub (x : A) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (f : L →ₐ[F] A) (y : L),
      FiniteDimensional F L ∧ finrank F L = 3 ∧ f y = x := by
  obtain ⟨L, _, _, f, y, h, hL, hy⟩ := Loc.exists_maxSub (F := F) x
  exact ⟨L, _, _, f, y, h, hL.trans deg_eq_three, hy⟩

/-- `x` does not lie in the centre. -/
def NonC (F : Type) {A : Type} [Field F] [DivisionRing A] [Algebra F A] (x : A) : Prop :=
  x ∉ Set.range (algebraMap F A)

theorem exists_nonC : ∃ x : A, NonC F x := by
  by_contra h
  push Not at h
  have : finrank F A = 1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    ⟨(algebraMap F A).injective, fun x ↦ not_not.1 (h x)⟩
  rw [IsCub.finrank_eq] at this; omega

theorem nonC_emb {L : Type} [Field L] [Algebra F L] (f : L →ₐ[F] A) {y : L}
    (hy : y ∉ Set.range (algebraMap F L)) : NonC F (f y) := by
  rintro ⟨a, ha⟩
  exact hy ⟨a, f.toRingHom.injective (show f _ = f y by rw [f.commutes, ha])⟩

theorem isIntegral_nr {x : A} (hx : IsIntegral ℤ x) : IsIntegral ℤ (nr F x) := by
  obtain ⟨L, _, _, f, y, _, hL, rfl⟩ := exists_sub (F := F) x
  rw [nr_emb f hL]
  exact Algebra.isIntegral_norm F
    ((isIntegral_algHom_iff (f.restrictScalars ℤ) f.toRingHom.injective).1 hx)

theorem isIntegral_tr {x : A} (hx : IsIntegral ℤ x) : IsIntegral ℤ (tr F x) := by
  obtain ⟨L, _, _, f, y, _, hL, rfl⟩ := exists_sub (F := F) x
  rw [tr_emb f hL]
  exact Algebra.isIntegral_trace
    ((isIntegral_algHom_iff (f.restrictScalars ℤ) f.toRingHom.injective).1 hx)

theorem nr_add_one (x : A) : nr F (x + 1) = 1 + mid F x + tr F x + nr F x := by
  have h2 : (x + 1) ^ 2 = x ^ 2 + (2 : F) • x + 1 := by
    rw [two_smul]; noncomm_ring
  have h3 : (x + 1) ^ 3 = x ^ 3 + (3 : F) • x ^ 2 + (3 : F) • x + 1 := by
    rw [show (3 : F) = 2 + 1 by norm_num, add_smul, add_smul, two_smul, two_smul, one_smul,
      one_smul]; noncomm_ring
  simp only [nr_apply, mid, h2, h3, map_add, map_smul, tr_one, smul_eq_mul]; ring

/-- The adjugate. -/
def adjA (F : Type) {A : Type} [Field F] [CharZero F] [DivisionRing A] [Algebra F A]
    [IsCub F A] (x : A) : A := x ^ 2 - tr F x • x + mid F x • 1

theorem mul_adjA (x : A) : x * adjA F x = algebraMap F A (nr F x) := by
  simp only [adjA, mul_add, mul_sub, mul_smul_comm, mul_one, ← pow_succ', ← sq]
  rw [cube_eq_A (F := F)]; abel

theorem adjA_eq {x : A} (hx : x ≠ 0) : adjA F x = nr F x • x⁻¹ := by
  apply mul_left_cancel₀ hx
  rw [mul_adjA, mul_smul_comm, mul_inv_cancel₀ hx, Algebra.algebraMap_eq_smul_one]

end

end LatticeDecay.Ei
end
