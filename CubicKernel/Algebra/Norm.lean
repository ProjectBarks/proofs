/-
Original code: https://github.com/constantterm/gln, Apache License 2.0.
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

-- Adapted from GaussianModel/SteinbergRankThree/ArithmeticGroup/ReducedNorm.lean of
-- github.com/constantterm/gln (Apache-2.0). Changes: rewritten for an arbitrary cubic division
-- algebra over `ℚ`, with new names and additional lemmas.
-- This file was also given a `module` header and its declarations were made public.

public import CubicKernel.Base
public import CubicKernel.Algebra.Basic

@[expose] public section

/-!
# Reduced trace and reduced norm

The reduced trace is one third of the regular trace and the reduced norm is recovered from it by
Newton's identity. Both agree with the trace and determinant in every matrix representation.
Adapted from `GaussianModel/SteinbergRankThree/ArithmeticGroup/ReducedNorm.lean` of
https://github.com/constantterm/gln, licensed under Apache 2.0.
-/

open TensorProduct CubicKernel.Defs Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Arith

/-- `D` is a central division algebra of degree 3 over `ℚ`. -/
class IsCubic (D : Type) [DivisionRing D] [Algebra ℚ D] : Prop where
  central : Algebra.IsCentral ℚ D
  finrank_eq : finrank ℚ D = 9

attribute [instance] IsCubic.central

instance (D : Type) [DivisionRing D] [Algebra ℚ D] [IsCubic D] : FiniteDimensional ℚ D :=
  Module.finite_of_finrank_pos (by simp [IsCubic.finrank_eq (D := D)])

noncomputable section

/-! ## Matrix identities -/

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

variable {D : Type} [DivisionRing D] [Algebra ℚ D] [IsCubic D]

/-! ## Over `ℚ` -/

/-- The reduced trace on `D`. -/
def trd : D →ₗ[ℚ] ℚ := (3 : ℚ)⁻¹ • (LinearMap.trace ℚ D ∘ₗ (Algebra.lmul ℚ D).toLinearMap)

theorem trd_apply (x : D) : trd x = (3 : ℚ)⁻¹ * LinearMap.trace ℚ D (Algebra.lmul ℚ D x) := rfl

@[simp] theorem trd_one : trd (1 : D) = 3 := by
  rw [trd_apply, map_one, LinearMap.trace_one, IsCubic.finrank_eq]; norm_num

@[simp] theorem trd_algebraMap (a : ℚ) : trd (algebraMap ℚ D a) = 3 * a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, trd_one, smul_eq_mul, mul_comm]

theorem trd_comm (x y : D) : trd (x * y) = trd (y * x) := by
  simp only [trd_apply, map_mul]; rw [LinearMap.trace_mul_comm]

theorem eq_zero_of_trd {x : D} (h : ∀ y, trd (x * y) = 0) : x = 0 :=
  by_contra fun n ↦ by simpa [n] using h x⁻¹

theorem exists_eq_trd (f : D →ₗ[ℚ] ℚ) : ∃ c, ∀ x, f x = trd (c * x) := by
  have i : Function.Injective ((LinearMap.mul ℚ D).compr₂ trd) :=
    (injective_iff_map_eq_zero _).2 fun x h ↦ eq_zero_of_trd fun y ↦ LinearMap.congr_fun h y
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℚ) (V := D)).symm).1 i f
  exact ⟨c, fun _ ↦ rfl⟩

/-- Every trace-like functional on `D` is a multiple of the reduced trace. -/
theorem trd_unique {V : Type} [AddCommGroup V] [Module ℚ V] (f : D →ₗ[ℚ] V)
    (h : ∀ x y, f (x * y) = f (y * x)) (x : D) : (3 : ℚ) • f x = trd x • f 1 := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff ℚ]; intro φ
  obtain ⟨c, e⟩ := exists_eq_trd (φ ∘ₗ f)
  simp only [LinearMap.comp_apply] at e
  obtain ⟨a, rfl⟩ := (Algebra.IsCentral.mem_center_iff ℚ (x := c)).1 <|
    Subalgebra.mem_center_iff.2 fun x ↦ sub_eq_zero.1 <| eq_zero_of_trd fun y ↦ by
      rw [sub_mul, map_sub, mul_assoc, trd_comm, mul_assoc, mul_assoc, ← e, ← e, h, sub_self]
  simp only [← Algebra.smul_def, map_smul] at e
  simp only [map_sub, map_smul, e, trd_one, smul_eq_mul]; ring

/-- The reduced norm on `D`, as a function. -/
def nrdFun (x : D) : ℚ := 6⁻¹ * (trd x ^ 3 - 3 * trd x * trd (x ^ 2) + 2 * trd (x ^ 3))

/-- The middle coefficient of the reduced characteristic polynomial. -/
def mid (x : D) : ℚ := 2⁻¹ * (trd x ^ 2 - trd (x ^ 2))

section Rep

variable {K : Type} [CommRing K] [Algebra ℚ K] (φ : D →ₐ[ℚ] M3 K)

theorem trace_rep (x : D) : (φ x).trace = algebraMap ℚ K (trd x) := by
  have := trd_unique (V := K) ((Matrix.traceLinearMap (Fin 3) ℚ K) ∘ₗ φ.toLinearMap)
    (fun x y ↦ by simpa using Matrix.trace_mul_comm _ _) x
  refine smul_right_injective K (three_ne_zero (α := ℚ)) (this.trans ?_)
  simp [Algebra.smul_def, map_ofNat, mul_comm]

theorem det_rep (x : D) : (φ x).det = algebraMap ℚ K (nrdFun x) := by
  have e : algebraMap ℚ K 6⁻¹ * 6 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 6, ← map_mul]; simp
  rw [← one_mul (φ x).det, ← e, mul_assoc, six_mul_det]
  simp [nrdFun, ← trace_rep φ, map_ofNat]

theorem trace_adjugate_rep (x : D) : (φ x).adjugate.trace = algebraMap ℚ K (mid x) := by
  have e : algebraMap ℚ K 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]; simp
  rw [← one_mul (φ x).adjugate.trace, ← e, mul_assoc, two_mul_trace_adjugate]
  simp [mid, ← trace_rep φ]

end Rep

variable (D) in
/-- A chosen splitting. -/
def splitting : Splitting D := (nonempty_splitting IsCubic.finrank_eq).some

/-- The reduced norm `D → ℚ`. -/
def nrdQ : D →* ℚ where
  toFun := nrdFun
  map_one' := (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by rw [← det_rep (splitting D)]; simp)
  map_mul' x y := (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by
    rw [map_mul, ← det_rep (splitting D), ← det_rep (splitting D), ← det_rep (splitting D)]; simp)

theorem nrdQ_apply (x : D) :
    nrdQ x = 6⁻¹ * (trd x ^ 3 - 3 * trd x * trd (x ^ 2) + 2 * trd (x ^ 3)) := rfl

theorem det_rep' {K : Type} [CommRing K] [Algebra ℚ K] (φ : D →ₐ[ℚ] M3 K) (x : D) :
    (φ x).det = algebraMap ℚ K (nrdQ x) := det_rep φ x

theorem nrd_eq (φ : Splitting D) (x : D) : nrd φ x = algebraMap ℚ _ (nrdQ x) := det_rep φ x

theorem mem_G_iff (φ : Splitting D) (g : Dˣ) : g ∈ G φ ↔ nrdQ (g : D) = 1 := by
  change nrd φ g = 1 ↔ _
  rw [nrd_eq, map_eq_one_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective]

@[simp] theorem nrdQ_algebraMap (a : ℚ) : nrdQ (algebraMap ℚ D a) = a ^ 3 := by
  rw [nrdQ_apply, ← map_pow (algebraMap ℚ D), ← map_pow (algebraMap ℚ D), trd_algebraMap,
    trd_algebraMap, trd_algebraMap]; ring

@[simp] theorem nrdQ_zero : nrdQ (0 : D) = 0 := by simpa using nrdQ_algebraMap (D := D) 0

@[simp] theorem nrdQ_eq_zero {x : D} : nrdQ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun n ↦ ((Ne.isUnit n).map nrdQ).ne_zero h, by simp +contextual⟩

theorem nrdQ_smul (a : ℚ) (x : D) : nrdQ (a • x) = a ^ 3 * nrdQ x := by rw [Algebra.smul_def, map_mul, nrdQ_algebraMap]

/-- Cayley-Hamilton in `D`. -/
theorem cube_eq_D (x : D) :
    x ^ 3 = trd x • x ^ 2 - mid x • x + algebraMap ℚ D (nrdQ x) := by
  apply (splitting D).toRingHom.injective
  change splitting D _ = splitting D _
  simp only [map_add, map_sub, map_pow, map_smul, AlgHom.commutes]
  rw [cube_eq, det_rep', trace_rep, trace_adjugate_rep, algebraMap_smul, algebraMap_smul,
    ← IsScalarTower.algebraMap_apply]

/-! ## Over a commutative `ℚ`-algebra -/

section Base

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- A fixed basis of `D`. -/
def bas (D : Type) [DivisionRing D] [Algebra ℚ D] [IsCubic D] : Basis (Fin (finrank ℚ D)) ℚ D :=
  finBasis ℚ D

/-- The reduced trace on `R ⊗ D`. -/
def trdB : R ⊗[ℚ] D →ₗ[R] R :=
  ((bas D).baseChange R).constr R fun i ↦ algebraMap ℚ R (trd (bas D i))

@[simp] theorem trdB_tmul (r : R) (x : D) : trdB (r ⊗ₜ[ℚ] x) = r * algebraMap ℚ R (trd x) := by
  conv_rhs => rw [← (bas D).sum_repr x, map_sum, map_sum, Finset.mul_sum]
  simp only [trdB, Basis.constr_apply_fintype, Basis.equivFun_apply,
    Algebra.TensorProduct.basis_repr_tmul, map_mul, Finsupp.mapRange_apply, Finsupp.smul_apply,
    map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Algebra.smul_def]; ring

theorem trdB_comm (x y : R ⊗[ℚ] D) : trdB (x * y) = trdB (y * x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => simp [add_mul, mul_add, a, b]
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | add _ _ a b => simp [add_mul, mul_add, a, b]
    | tmul s y => simp [trd_comm x, mul_comm r]

@[simp] theorem trdB_one : trdB (1 : R ⊗[ℚ] D) = 3 := by
  rw [Algebra.TensorProduct.one_def, trdB_tmul, trd_one]; simp [map_ofNat]

def nrdBFun (x : R ⊗[ℚ] D) : R :=
  algebraMap ℚ R 6⁻¹ * (trdB x ^ 3 - 3 * trdB x * trdB (x ^ 2) + 2 * trdB (x ^ 3))

def midB (x : R ⊗[ℚ] D) : R := algebraMap ℚ R 2⁻¹ * (trdB x ^ 2 - trdB (x ^ 2))

theorem inv_mul_ofNat (n : ℕ) [n.AtLeastTwo] :
    algebraMap ℚ R (OfNat.ofNat n)⁻¹ * OfNat.ofNat n = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) n, ← map_mul, inv_mul_cancel₀ (OfNat.ofNat_ne_zero n), map_one]

section RepB

variable {K : Type} [CommRing K] (ρ : R ⊗[ℚ] D →+* M3 K) (φ : R →+* K)
  (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r))
include h

theorem repB_smul (r : R) (x : R ⊗[ℚ] D) : ρ (r • x) = φ r • ρ x := by
  rw [Algebra.smul_def, map_mul, h, ← Algebra.smul_def]

theorem trace_repB (x : R ⊗[ℚ] D) : (ρ x).trace = φ (trdB x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => simp [a, b]
  | tmul r x =>
    let : Algebra ℚ K := (φ.comp (algebraMap ℚ R)).toAlgebra
    let ψ : D →ₐ[ℚ] M3 K :=
      { ρ.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := R) (B := D)).toRingHom with
        commutes' := fun a ↦ by
          change ρ (1 ⊗ₜ algebraMap ℚ D a) = algebraMap K _ (φ (algebraMap ℚ R a))
          rw [← h, ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply'] }
    have : (r ⊗ₜ[ℚ] x : R ⊗[ℚ] D) = r • (1 ⊗ₜ x) := by simp [smul_tmul']
    rw [trdB_tmul, this, repB_smul ρ φ h, Matrix.trace_smul, map_mul, smul_eq_mul]
    exact congrArg _ (trace_rep ψ x)

theorem det_repB (x : R ⊗[ℚ] D) : (ρ x).det = φ (nrdBFun x) := by
  have e := congrArg φ (inv_mul_ofNat (R := R) 6)
  simp only [nrdBFun, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one,
    ← trace_repB ρ φ h] at e ⊢
  rw [← one_mul (ρ x).det, ← e, mul_assoc, six_mul_det]

theorem trace_adjugate_repB (x : R ⊗[ℚ] D) : (ρ x).adjugate.trace = φ (midB x) := by
  have e := congrArg φ (inv_mul_ofNat (R := R) 2)
  simp only [midB, map_mul, map_sub, map_pow, map_ofNat, map_one, ← trace_repB ρ φ h] at e ⊢
  rw [← one_mul (ρ x).adjugate.trace, ← e, mul_assoc, two_mul_trace_adjugate]

end RepB

theorem baseChange_algebraMap (φ : Splitting D) (r : R) :
    φ.baseChange R (algebraMap R _ r) =
      algebraMap _ _ ((Algebra.TensorProduct.includeLeftRingHom :
        R →+* R ⊗[ℚ] AlgebraicClosure ℚ) r) := by
  exact (congrArg (_ * ·) (map_one ((Algebra.TensorProduct.includeRight :
    AlgebraicClosure ℚ →ₐ[ℚ] R ⊗[ℚ] AlgebraicClosure ℚ).mapMatrix.comp φ))).trans (mul_one _)

theorem includeLeft_inj : Function.Injective
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[ℚ] AlgebraicClosure ℚ) :=
  Algebra.TensorProduct.includeLeft_injective (S := ℚ) (algebraMap ℚ _).injective

theorem exists_repr_eq (i : Fin (finrank ℚ D)) : ∃ c : D, ∀ x : R ⊗[ℚ] D,
    ((bas D).baseChange R).repr x i = trdB (x * (1 ⊗ₜ c)) := by
  obtain ⟨c, h⟩ := exists_eq_trd ((bas D).coord i)
  refine ⟨c, fun x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => simp [add_mul, a, b]
  | tmul r x => simp [trd_comm x, ← h, Algebra.smul_def, mul_comm]

theorem eq_zero_of_trdB {x : R ⊗[ℚ] D} (h : ∀ d : D, trdB (x * (1 ⊗ₜ d)) = 0) : x = 0 :=
  ((bas D).baseChange R).ext_elem fun i ↦ by obtain ⟨c, e⟩ := exists_repr_eq (R := R) i; simp [e, h]

theorem repB_injective {K : Type} [CommRing K] (ρ : R ⊗[ℚ] D →+* M3 K) (φ : R →+* K)
    (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) (i : Function.Injective φ) :
    Function.Injective ρ :=
  (injective_iff_map_eq_zero ρ).2 fun x z ↦ eq_zero_of_trdB fun d ↦ i (by
    simp [← trace_repB ρ φ h, z])

/-- The reduced norm on `R ⊗ D`. -/
def nrdB : R ⊗[ℚ] D →* R where
  toFun := nrdBFun
  map_one' := includeLeft_inj (by
    rw [← det_repB ((splitting D).baseChange R).toRingHom _ (baseChange_algebraMap _)]; simp; rfl)
  map_mul' x y := includeLeft_inj (by
    simp only [map_mul, ← det_repB ((splitting D).baseChange R).toRingHom _
      (baseChange_algebraMap _), Matrix.det_mul])

theorem nrdB_apply (x : R ⊗[ℚ] D) :
    nrdB x = algebraMap ℚ R 6⁻¹ * (trdB x ^ 3 - 3 * trdB x * trdB (x ^ 2) + 2 * trdB (x ^ 3)) :=
  rfl

theorem det_repB' {K : Type} [CommRing K] (ρ : R ⊗[ℚ] D →+* M3 K) (φ : R →+* K)
    (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) (x : R ⊗[ℚ] D) :
    (ρ x).det = φ (nrdB x) := det_repB ρ φ h x

theorem det_algHom {K : Type} [CommRing K] [Algebra R K] (ρ : R ⊗[ℚ] D →ₐ[R] M3 K)
    (x : R ⊗[ℚ] D) : (ρ x).det = algebraMap R K (nrdB x) :=
  det_repB ρ.toRingHom _ (fun r ↦ by
    change ρ _ = _; rw [ρ.commutes, IsScalarTower.algebraMap_apply R K (M3 K)]) x

theorem nrdBase_eq (φ : Splitting D) (x : R ⊗[ℚ] D) : nrdBase φ R x = nrdB x ⊗ₜ 1 :=
  det_repB (φ.baseChange R).toRingHom _ (baseChange_algebraMap φ) x

theorem nrdBase_eq_one_iff (φ : Splitting D) (x : R ⊗[ℚ] D) : nrdBase φ R x = 1 ↔ nrdB x = 1 := by
  rw [nrdBase_eq]
  exact includeLeft_inj.eq_iff' (map_one _)

@[simp] theorem nrdB_tmul (r : R) (x : D) : nrdB (r ⊗ₜ[ℚ] x) = r ^ 3 * algebraMap ℚ R (nrdQ x) := by
  simp only [nrdB_apply, nrdQ_apply, Algebra.TensorProduct.tmul_pow, trdB_tmul, map_mul, map_add,
    map_sub, map_pow, map_ofNat]; ring

@[simp] theorem midB_tmul (x : D) : midB ((1 : R) ⊗ₜ[ℚ] x) = algebraMap ℚ R (mid x) := by
  simp [midB, mid]

@[simp] theorem nrdB_map {S : Type} [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (x : R ⊗[ℚ] D) :
    nrdB (Algebra.TensorProduct.map f (AlgHom.id ℚ D) x) = f (nrdB x) := by
  have : ∀ y : R ⊗[ℚ] D, trdB (Algebra.TensorProduct.map f (AlgHom.id ℚ D) y) = f (trdB y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add _ _ a b => simp [a, b]
    | tmul r x => simp
  simp only [nrdB_apply, ← map_pow, this]; simp [map_ofNat]

@[simp] theorem nrdB_algebraMap (r : R) : nrdB (algebraMap R (R ⊗[ℚ] D) r) = r ^ 3 := by
  simp [Algebra.TensorProduct.algebraMap_apply]

theorem nrdB_smul (r : R) (x : R ⊗[ℚ] D) : nrdB (r • x) = r ^ 3 * nrdB x := by
  rw [Algebra.smul_def, map_mul, nrdB_algebraMap]

theorem cube_eq_B (x : R ⊗[ℚ] D) :
    x ^ 3 = trdB x • x ^ 2 - midB x • x + algebraMap R _ (nrdB x) := by
  have key : ∀ {K : Type} [CommRing K] (ρ : R ⊗[ℚ] D →+* M3 K) (φ : R →+* K),
      (∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) → Function.Injective φ →
      x ^ 3 = trdB x • x ^ 2 - midB x • x + algebraMap R _ (nrdB x) := by
    intro K _ ρ φ h i
    apply repB_injective ρ φ h i
    simp only [map_add, map_sub, map_pow, repB_smul ρ φ h, h, ← det_repB' ρ φ h,
      ← trace_repB ρ φ h, ← trace_adjugate_repB ρ φ h]
    exact cube_eq _
  exact key ((splitting D).baseChange R).toRingHom _ (baseChange_algebraMap _) includeLeft_inj

/-- The adjugate in `R ⊗ D`. -/
def adjB (x : R ⊗[ℚ] D) : R ⊗[ℚ] D := x ^ 2 - trdB x • x + midB x • 1

theorem mul_adjB (x : R ⊗[ℚ] D) : x * adjB x = algebraMap R _ (nrdB x) := by
  simp only [adjB, mul_add, mul_sub, mul_smul_comm, mul_one, ← pow_succ', ← sq]
  rw [cube_eq_B]; abel

theorem adjB_mul (x : R ⊗[ℚ] D) : adjB x * x = algebraMap R _ (nrdB x) := by
  simp only [adjB, add_mul, sub_mul, smul_mul_assoc, one_mul, ← pow_succ, ← sq]
  rw [cube_eq_B]; abel

theorem isUnit_nrdB_iff {x : R ⊗[ℚ] D} : IsUnit (nrdB x) ↔ IsUnit x := by
  refine ⟨fun ⟨u, e⟩ ↦ ⟨⟨x, u⁻¹.1 • adjB x, ?_, ?_⟩, rfl⟩, fun h ↦ h.map _⟩
  · rw [mul_smul_comm, mul_adjB, ← e, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]
  · rw [smul_mul_assoc, adjB_mul, ← e, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]

end Base

end

end CubicKernel.Arith
