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

public import OddDegreeKernel.Zeta.Det.Hermite
public import TauCeti.RingTheory.Polynomial.HasseWronskian
import all TauCeti.Algebra.Polynomial.BigOperators
import all TauCeti.Algebra.Polynomial.Derivative
import all TauCeti.Algebra.Polynomial.Reverse
import all TauCeti.Algebra.Polynomial.Roots
import all TauCeti.Algebra.Polynomial.Taylor
import all TauCeti.Data.Nat.Factorial.NatCast
import all TauCeti.LinearAlgebra.BilinearForm.Basic
import all TauCeti.LinearAlgebra.BilinearMap.Multilinear
import all TauCeti.LinearAlgebra.Determinant.Basic
import all TauCeti.LinearAlgebra.Determinant.Prod
import all TauCeti.LinearAlgebra.End.Aeval
import all TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import all TauCeti.LinearAlgebra.Matrix.Polynomial
import all TauCeti.LinearAlgebra.Multilinear.Span
import all TauCeti.LinearAlgebra.QuadraticForm.Basic
import all TauCeti.LinearAlgebra.Vandermonde
import all TauCeti.RingTheory.Derivation.Basic
import all TauCeti.RingTheory.Derivation.Wronskian.Basic
import all TauCeti.RingTheory.Polynomial.HasseWronskian
import all TauCeti.RingTheory.Polynomial.Pochhammer

/-! # Nonvanishing of the derivative determinant through the Wronskian -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Zeta

open Polynomial Finset Module CountPart.Zeta.Det

variable {K : Type*} [Field K] [CharZero K]

/-- The polynomial with coefficients `a`. -/
noncomputable def poly {m : ℕ} (a : Fin m → K) : K[X] := ∑ i : Fin m, C (a i) * X ^ (i : ℕ)

theorem coeff_poly {m : ℕ} (a : Fin m → K) (i : Fin m) : (poly a).coeff i = a i := by
  rw [poly, finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Fin.val_ne_of_ne hj.symm]
  · simp

theorem poly_mem {m : ℕ} (a : Fin m → K) : poly a ∈ degreeLT K m := by
  refine sum_mem fun i _ => ?_
  rw [C_mul', ← monomial_one_right_eq_X_pow]
  exact Submodule.smul_mem _ _ (monomial_coe_mem_degreeLT i _)

/-- A polynomial with fewer than `S` coefficients has fewer than `S` roots. -/
theorem card_roots_lt {S : ℕ} (a : Fin S → K) {s : Fin S} (hs : a s ≠ 0) (Z : Finset K)
    (hZ : ∀ z ∈ Z, ∑ j : Fin S, a j * z ^ (j : ℕ) = 0) : Z.card < S := by
  have h0 : poly a ≠ 0 := fun h => hs (by rw [← coeff_poly a s, h, coeff_zero])
  have hle : Z.card ≤ (poly a).natDegree := by
    have := card_mul_le_natDegree_of_iterate_derivative h0 Z (J := 1)
      (fun m _ hm => Nat.cast_ne_zero.2 hm) fun z hz k hk => by
        obtain rfl : k = 0 := by omega
        rw [Function.iterate_zero, id, poly, eval_finsetSum]
        simpa using hZ z hz
    simpa using this
  exact hle.trans_lt ((natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 (poly_mem a)))

/-- The Wronskian count. -/
theorem card_le_of_wronskian {R S : ℕ} (f : Fin S → K[X]) (hf : ∀ s, f s ∈ degreeLT K R)
    (Z : Finset K) (φ : K → K[X])
    (hφ : ∀ z ∈ Z, φ z ∈ Submodule.span K (Set.range f) ∧ φ z ≠ 0 ∧
      2 * S ≤ (φ z).rootMultiplicity z) : Z.card ≤ R := by
  classical
  set V := Submodule.span K (Set.range f) with hV
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range f)
  set d := finrank K V with hd
  have hdS : d ≤ S := (finrank_range_le_card f).trans (by simp)
  let b := finBasis K V
  have hle : V ≤ degreeLT K R := Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact hf s)
  let ψ : K → V := fun z => if h : φ z ∈ V then ⟨φ z, h⟩ else 0
  have hψ : ∀ z ∈ Z, (ψ z : K[X]) = φ z := fun z hz => by simp [ψ, (hφ z hz).1]
  have h1 := sum_rootMultiplicity_add_one_sub_le_natDegree_hasseWronskian b (S := Z) (f := ψ)
    fun z hz h => (hφ z hz).2.1 (by rw [← hψ z hz, h]; rfl)
  have h2 : (hasseWronskian fun j => (b j : K[X])).natDegree ≤ d * R := by
    refine (natDegree_hasseWronskian_le _).trans ?_
    calc _ ≤ ∑ _j : Fin d, R := sum_le_sum fun j _ =>
          natDegree_le_of_degree_le (mem_degreeLT.1 (hle (b j).2)).le
      _ = _ := by simp
  have h3 : Z.card * S ≤ ∑ z ∈ Z, ((ψ z : K[X]).rootMultiplicity z + 1 - d) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    rw [hψ z hz]
    have := (hφ z hz).2.2
    omega
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have hS : 0 < S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · subst h
      exact absurd (by simpa [hV] using (hφ z hz).1) (hφ z hz).2.1
    · exact h
  refine Nat.le_of_mul_le_mul_right ?_ hS
  calc Z.card * S ≤ d * R := h3.trans (h1.trans h2)
    _ ≤ S * R := Nat.mul_le_mul_right _ hdS
    _ = R * S := mul_comm _ _

/-- With distinct first and second coordinates and more than `R + S` nodes, the rows of the
derivative matrix with `2 S` derivatives are independent. -/
theorem rows_indep {R S : ℕ} {ι : Type*} [Fintype ι] (x w : ι → K)
    (hx : Function.Injective x) (hw : Function.Injective w)
    (hcard : R + S ≤ Fintype.card ι) :
    LinearIndependent K (derivMatrix R S (2 * S) x w).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  by_contra hp
  let f : Fin S → K[X] := fun s => poly fun r => c (r, s)
  have hf : ∀ s (r : Fin R), (f s).coeff r = c (r, s) := fun s r =>
    coeff_poly _ r
  let φ : K → K[X] := fun t => ∑ s : Fin S, C (t ^ (s : ℕ)) * f s
  have hvan : ∀ i (k : Fin (2 * S)), (derivative^[k] (φ (w i))).eval (x i) = 0 := by
    intro i k
    rw [← show ∑ q, c q * derivMatrix R S (2 * S) x w q (i, k) = 0 by
      simpa [Finset.sum_apply] using congrFun hc (i, k)]
    rw [Fintype.sum_prod_type_right]
    simp only [φ, iterate_derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun s _ => ?_
    simp only [f, poly, mul_sum,
      iterate_derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun r _ => ?_
    rw [iterate_derivative_C_mul, iterate_derivative_C_mul,
      iterate_derivative_X_pow_eq_natCast_mul]
    simp only [eval_mul, eval_C, eval_natCast, eval_pow, eval_X, derivMatrix]
    ring
  let A := univ.filter fun i => φ (w i) = 0
  let B := univ.filter fun i => ¬ φ (w i) = 0
  have hA : A.card < S := by
    rw [← card_image_of_injective A hw]
    refine card_roots_lt (fun s => c (p.1, s)) (s := p.2) hp _ fun z hz => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    have := congrArg (fun P : K[X] => P.coeff p.1) (mem_filter.1 hi).2
    simp only [φ, finsetSum_coeff, coeff_C_mul, hf, coeff_zero] at this
    rw [← this]
    exact sum_congr rfl fun s _ => mul_comm _ _
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := p.1.pos
    rw [Fintype.card_eq_zero] at hcard
    omega
  have hB : B.card ≤ R := by
    rw [← card_image_of_injective B hx]
    refine card_le_of_wronskian f (fun s => poly_mem _) _
      (fun z => φ (w (Function.invFun x z))) fun z hz => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    rw [Function.leftInverse_invFun hx i]
    have hne := (mem_filter.1 hi).2
    refine ⟨sum_mem fun s _ => by
        rw [C_mul']; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩),
      hne, le_rootMultiplicity_of_iterate_derivative hne (fun m _ hm => Nat.cast_ne_zero.2 hm)
        fun k hk => hvan i ⟨k, hk⟩⟩
  have : A.card + B.card = Fintype.card ι := card_filter_add_card_filter_not _
  omega

end CountPart.Zeta
