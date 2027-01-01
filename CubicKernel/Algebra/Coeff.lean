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

public import CubicKernel.Base
public import CubicKernel.Algebra.Lat

@[expose] public section

/-! # Characteristic polynomials, adjugates, and integrality of local coefficients -/

open TensorProduct CubicKernel.Defs Module WithZero Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

/-! ## Matrices -/

section Mat

variable {K : Type} [CommRing K]

theorem charpoly_M3 (A : M3 K) : A.charpoly = cubic A.trace A.adjugate.trace A.det := by
  simp [Matrix.charpoly, cubic, Matrix.det_fin_three, Matrix.trace_fin_three,
    Matrix.adjugate_fin_three]; ring

theorem adjugate_M3 (A : M3 K) :
    A.adjugate = A ^ 2 - A.trace • A + A.adjugate.trace • (1 : M3 K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three, Matrix.trace_fin_three,
    sq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem cubPoly_eq (a b c : K) : cubPoly a b c = cubic (-a) b (-c) := by
  simp only [cubPoly, cubic, map_neg]; ring

theorem cubic_inj {a b c a' b' c' : K} (h : cubic a b c = cubic a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h0 := congrArg (fun p : K[X] ↦ p.coeff 0) h
  have h1 := congrArg (fun p : K[X] ↦ p.coeff 1) h
  have h2 := congrArg (fun p : K[X] ↦ p.coeff 2) h
  simp only [cubic_coeff] at h0 h1 h2
  simp_all

theorem eval_cubic (a b c t : K) : (cubic a b c).eval t = t ^ 3 - a * t ^ 2 + b * t - c := by
  simp [cubic]

theorem map_cubic {L : Type} [CommRing L] (f : K →+* L) (a b c : K) :
    (cubic a b c).map f = cubic (f a) (f b) (f c) := by simp [cubic]

end Mat

/-! ## Identities in `D` and `R ⊗ D` -/

section Id

variable {D : Type} [DivisionRing D] [Algebra ℚ D] [IsCubic D]

theorem charpoly_rep {K : Type} [CommRing K] [Algebra ℚ K] (φ : D →ₐ[ℚ] M3 K) (x : D) :
    (φ x).charpoly = cubic (algebraMap ℚ K (trd x)) (algebraMap ℚ K (mid x))
      (algebraMap ℚ K (nrdQ x)) := by
  rw [charpoly_M3, trace_rep, trace_adjugate_rep, det_rep']

/-- The adjugate in `D`. -/
def adj (x : D) : D := x ^ 2 - trd x • x + mid x • 1

theorem adj_rep {K : Type} [CommRing K] [Algebra ℚ K] (φ : D →ₐ[ℚ] M3 K) (x : D) :
    φ (adj x) = (φ x).adjugate := by
  rw [adjugate_M3 (φ x), adj]
  simp only [map_add, map_sub, map_pow, map_smul, map_one, trace_rep, trace_adjugate_rep,
    algebraMap_smul]

theorem inj_split : Function.Injective (splitting D) := (splitting D).toRingHom.injective

theorem adj_mul (x y : D) : adj (x * y) = adj y * adj x :=
  inj_split (by simp only [adj_rep, map_mul, Matrix.adjugate_mul_distrib])

theorem adj_adj (x : D) : adj (adj x) = nrdQ x • x := by
  apply inj_split
  rw [adj_rep, adj_rep, Matrix.adjugate_adjugate _ (by simp), map_smul, det_rep',
    show Fintype.card (Fin 3) - 2 = 1 from rfl, pow_one, algebraMap_smul]

theorem trd_adj (x : D) : trd (adj x) = mid x :=
  (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by
    rw [← trace_rep (splitting D), adj_rep, trace_adjugate_rep])

theorem mid_smul (a : ℚ) (x : D) : mid (a • x) = a ^ 2 * mid x := by
  simp only [mid, _root_.smul_pow, map_smul, smul_eq_mul]; ring

theorem mul_adj (x : D) : x * adj x = algebraMap ℚ D (nrdQ x) := by
  simp only [adj, mul_add, mul_sub, mul_smul_comm, mul_one, ← pow_succ', ← sq]
  rw [cube_eq_D]; abel

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem midB_smul (a : R) (x : R ⊗[ℚ] D) : midB (a • x) = a ^ 2 * midB x := by
  simp only [midB, _root_.smul_pow, map_smul, smul_eq_mul]; ring

theorem nrdB_add_one (x : R ⊗[ℚ] D) : nrdB (x + 1) = 1 + midB x + trdB x + nrdB x := by
  have h2 : (x + 1) ^ 2 = x ^ 2 + (2 : R) • x + 1 := by
    rw [two_smul]; noncomm_ring
  have h3 : (x + 1) ^ 3 = x ^ 3 + (3 : R) • x ^ 2 + (3 : R) • x + 1 := by
    rw [show (3 : R) = 2 + 1 by norm_num, add_smul, add_smul, two_smul, two_smul, one_smul,
      one_smul]; noncomm_ring
  have e6 := inv_mul_ofNat (R := R) 6
  have e2 := inv_mul_ofNat (R := R) 2
  simp only [nrdB_apply, midB, h2, h3, map_add, map_smul, trdB_one, smul_eq_mul]
  linear_combination (1 + trdB x + algebraMap ℚ R 2⁻¹ * (trdB x ^ 2 - trdB (x ^ 2))) * e6 -
    3 * algebraMap ℚ R 6⁻¹ * (trdB x ^ 2 - trdB (x ^ 2)) * e2

theorem nrdB_zero {K : Type} [Field K] [Algebra ℚ K] : nrdB (0 : K ⊗[ℚ] D) = 0 := by
  simpa using nrdB_algebraMap (D := D) (0 : K)

theorem nrdB_sub_algebraMap {K : Type} [Field K] [Algebra ℚ K] (x : K ⊗[ℚ] D) (r : K) :
    nrdB (algebraMap K _ r - x) = r ^ 3 - trdB x * r ^ 2 + midB x * r - nrdB x := by
  by_cases hr : r = 0
  · subst hr
    rw [map_zero, zero_sub, ← neg_one_smul K x, nrdB_smul]; ring
  · have : algebraMap K _ r - x = r • ((-r⁻¹) • x + 1) := by
      rw [smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hr, neg_one_smul,
        Algebra.algebraMap_eq_smul_one]; abel
    rw [this, nrdB_smul, nrdB_add_one, midB_smul, nrdB_smul, map_smul, smul_eq_mul]
    field_simp; ring

/-- A root of the reduced characteristic polynomial of a nonscalar gives a zero divisor. -/
theorem exists_nonunit {K : Type} [Field K] [Algebra ℚ K] {x : K ⊗[ℚ] D} {r : K}
    (hx : x ≠ algebraMap K _ r) (hr : r ^ 3 - trdB x * r ^ 2 + midB x * r - nrdB x = 0) :
    ∃ y : K ⊗[ℚ] D, y ≠ 0 ∧ ¬ IsUnit y :=
  ⟨_, sub_ne_zero.2 hx.symm, fun h ↦ (h.map nrdB).ne_zero ((nrdB_sub_algebraMap x r).trans hr)⟩

@[simp] theorem trdB_algebraMap (r : R) : trdB (algebraMap R (R ⊗[ℚ] D) r) = 3 * r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, trdB_one, smul_eq_mul, mul_comm]

theorem trace_algEquiv {K : Type} [Field K] [Algebra ℚ K] (ψ : K ⊗[ℚ] D ≃ₐ[K] M3 K)
    (x : K ⊗[ℚ] D) : (ψ x).trace = trdB x :=
  trace_repB ψ.toAlgHom.toRingHom (RingHom.id K) (fun r ↦ ψ.commutes r) x

theorem det_algEquiv {K : Type} [Field K] [Algebra ℚ K] (ψ : K ⊗[ℚ] D ≃ₐ[K] M3 K)
    (x : K ⊗[ℚ] D) : (ψ x).det = nrdB x :=
  det_repB' ψ.toAlgHom.toRingHom (RingHom.id K) (fun r ↦ ψ.commutes r) x

end Id

end

end CubicKernel.Arith
