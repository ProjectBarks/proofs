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
public import DegreeSixKernel.LatticeDecay.Ei.Nrd
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The reduced characteristic polynomial and Wang's theorem.

The proof of Wang's theorem is adapted from
`GaussianModel/SteinbergRankThree/ArithmeticGroup/SimpleAlgebra.lean` of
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
/-- The monic cubic `X³ - a X² + b X - c`. -/
def cubic {R : Type} [CommRing R] (a b c : R) : R[X] := X ^ 3 - C a * X ^ 2 + C b * X - C c

section Cubic

variable {R : Type} [CommRing R] (a b c : R)

theorem cubic_coeff (n : ℕ) : (cubic a b c).coeff n =
    if n = 0 then -c else if n = 1 then b else if n = 2 then -a else if n = 3 then 1 else 0 := by
  rcases n with _ | _ | _ | _ | n <;> simp [cubic, coeff_X_pow, coeff_C_mul, coeff_X]

theorem cubic_natDegree [Nontrivial R] : (cubic a b c).natDegree = 3 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_) ?_
  · rw [cubic_coeff]; split_ifs <;> first | rfl | omega
  · simp [cubic_coeff]

theorem cubic_monic : (cubic a b c).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, cubic_natDegree, cubic_coeff]; simp

theorem aeval_cubic {A : Type} [Ring A] [Algebra R A] (x : A) :
    aeval x (cubic a b c) = x ^ 3 - a • x ^ 2 + b • x - algebraMap R A c := by
  simp [cubic, Algebra.smul_def]

theorem map_cubic {S : Type} [CommRing S] (f : R →+* S) :
    (cubic a b c).map f = cubic (f a) (f b) (f c) := by simp [cubic]

end Cubic

variable {F A : Type} [Field F] [CharZero F] [DivisionRing A] [Algebra F A] [IsCub F A]

variable (F) in
/-- The reduced characteristic polynomial. -/
def chi (x : A) : F[X] := cubic (tr F x) (mid F x) (nr F x)

theorem chi_monic (x : A) : (chi F x).Monic := cubic_monic ..
theorem chi_natDegree (x : A) : (chi F x).natDegree = 3 := cubic_natDegree ..

@[simp] theorem aeval_chi (x : A) : aeval x (chi F x) = 0 := by
  rw [chi, aeval_cubic, cube_eq_A (F := F)]; abel

theorem minpoly_eq_chi {x : A} (hx : NonC F x) : minpoly F x = chi F x := by
  have hi : IsIntegral F x := .of_finite F x
  have hm := minpoly.monic hi
  have : Fact (Irreducible (minpoly F x)) := ⟨minpoly.irreducible hi⟩
  let f : AdjoinRoot (minpoly F x) →ₐ[F] A := Loc.liftD _ x (minpoly.aeval F x)
  have hd := TauCeti.BaseChangeModule.finrank_mul_finrank f
  rw [Loc.finrank_adjoinRoot hm.ne_zero, IsCub.finrank_eq] at hd
  have hle : (minpoly F x).natDegree ≤ 3 :=
    (natDegree_le_of_dvd (minpoly.dvd F x (aeval_chi x)) (chi_monic x).ne_zero).trans
      (chi_natDegree x).le
  have h1 : (minpoly F x).natDegree ≠ 1 := fun h ↦ hx (minpoly.natDegree_eq_one_iff.1 h)
  have h3 : (minpoly F x).natDegree = 3 := by
    have hdv : (minpoly F x).natDegree ∣ 9 := Dvd.intro _ hd
    interval_cases (minpoly F x).natDegree <;> simp_all
  exact (eq_of_monic_of_dvd_of_natDegree_le hm (chi_monic x) (minpoly.dvd F x (aeval_chi x))
    (by rw [h3, chi_natDegree])).symm

theorem chi_irreducible {x : A} (hx : NonC F x) : Irreducible (chi F x) :=
  minpoly_eq_chi hx ▸ minpoly.irreducible (.of_finite F x)

/-- A monic cubic vanishing at a noncentral `x` is its reduced characteristic polynomial. -/
theorem eq_chi {x : A} (hx : NonC F x) {p : F[X]} (hp : p.Monic) (hd : p.natDegree = 3)
    (h : aeval x p = 0) : p = chi F x := by
  rw [← minpoly_eq_chi hx]
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (.of_finite F x)) hp
    (minpoly.dvd F x h) ?_
  rw [hd, minpoly_eq_chi hx, chi_natDegree]

/-- A cubic subfield splits `A`. -/
def splitOfEmb {L : Type} [Field L] [Algebra F L] (f : L →ₐ[F] A) (hL : finrank F L = 3) :
    L ⊗[F] A ≃ₐ[L] M3 L :=
  (BaseChangeModule.algEquivEnd f (hL.trans deg_eq_three.symm)).trans
    (algEquivMatrix (finBasisOfFinrankEq L _ (finrank_bcm f hL)))

theorem exists_conj_of_chi_eq {x y : A} (hx : NonC F x) (h : chi F x = chi F y) :
    ∃ u : A, u ≠ 0 ∧ u * x = y * u := by
  have : Fact (Irreducible (chi F x)) := ⟨chi_irreducible hx⟩
  obtain ⟨u, hu⟩ := Loc.exists_conj_emb (Loc.liftD (chi F x) x (aeval_chi x))
    (Loc.liftD (chi F x) y (h ▸ aeval_chi y))
  refine ⟨u, u.ne_zero, ?_⟩
  have := hu (AdjoinRoot.root _)
  simp only [Loc.liftD_root] at this
  rw [this, Units.inv_mul_cancel_right]

theorem eq_zero_of_lin {x : A} (h : NonC F x) {b c : F}
    (e : b • x + c • (1 : A) = 0) : b = 0 ∧ c = 0 := by
  obtain rfl | z := eq_or_ne b 0
  · refine ⟨rfl, ?_⟩
    have := congrArg (tr F) e
    simpa using this
  · refine (h ⟨-c / b, ?_⟩).elim
    have : b • (x - (-c / b) • (1 : A)) = 0 := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ z, neg_smul, sub_neg_eq_add, e]
    rw [Algebra.algebraMap_eq_smul_one]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left z)).symm

theorem eq_zero_of_quad {x : A} (h : NonC F x) {a b c : F}
    (e : a • x ^ 2 + b • x + c • (1 : A) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain rfl | z := eq_or_ne a 0
  · exact ⟨rfl, eq_zero_of_lin h (by simpa using e)⟩
  exfalso
  have hd : (C a * X ^ 2 + C b * X + C c : F[X]).natDegree ≤ 2 := by compute_degree
  have := natDegree_le_of_dvd (minpoly.dvd F x (p := C a * X ^ 2 + C b * X + C c)
    (by simpa [Algebra.smul_def] using e)) (fun h0 ↦ z (by simpa using congrArg (fun p : F[X] ↦ p.coeff 2) h0))
  rw [minpoly_eq_chi h, chi_natDegree] at this
  omega

theorem tr_adjA (x : A) : tr F (adjA F x) = mid F x := by
  simp only [adjA, mid, map_add, map_sub, map_smul, tr_one, smul_eq_mul]; ring

theorem mid_eq_zero {x : A} (hx : x ≠ 0) (e : tr F x⁻¹ = 0) : mid F x = 0 := by
  rw [← tr_adjA, adjA_eq hx, map_smul, e, smul_zero]

theorem mid_smul (a : F) (x : A) : mid F (a • x) = a ^ 2 * mid F x := by
  simp only [mid, _root_.smul_pow, map_smul, smul_eq_mul]; ring

/-- Wang's lemma. -/
theorem exists_pure {x : A} (h : NonC F x) :
    ∃ c : A, c ≠ 0 ∧ tr F c = 0 ∧ mid F c = 0 ∧ tr F (c * x) = 0 ∧ mid F (c * x) = 0 := by
  have hx : x ≠ 0 := fun e ↦ h ⟨0, by simp [e]⟩
  obtain ⟨d, n⟩ : ∃ d : A, d * x ≠ x * d := by
    by_contra! n
    obtain ⟨r, hr⟩ := (Algebra.IsCentral.mem_center_iff F).1 (Subalgebra.mem_center_iff.2 n)
    exact h ⟨r, hr.symm⟩
  set c := d * x - x * d with e
  have hc : c ≠ 0 := sub_ne_zero.2 n
  let G := Fintype.linearCombination F ![x ^ 2, x, 1]
  obtain ⟨a, m, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (tr F ∘ₗ LinearMap.mulLeft F c⁻¹ ∘ₗ G).prod
      (tr F ∘ₗ LinearMap.mulLeft F (x⁻¹ * c⁻¹) ∘ₗ G)) (by simp))
  have w : G a = a 0 • x ^ 2 + a 1 • x + a 2 • 1 := by
    simp [G, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have hf : G a ≠ 0 := fun k ↦ z (by
    have := eq_zero_of_quad h (w ▸ k); ext i; fin_cases i <;> simp [this])
  have k : Commute x (G a)⁻¹ := .inv_right₀ (by
    simp [Commute, SemiconjBy, w, mul_add, add_mul, sq, mul_assoc])
  have T {g : A} (k : Commute x g) : tr F (g * c) = 0 := by
    rw [e, mul_sub, map_sub, ← mul_assoc, tr_comm, ← mul_assoc, k.eq, mul_assoc, sub_self]
  obtain ⟨m₁, m₂⟩ := Prod.ext_iff.1 m
  have h1 : (G a)⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero hf) hc
  refine ⟨(G a)⁻¹ * c, h1, T k, mid_eq_zero h1 (by simpa using m₁), ?_,
    mid_eq_zero (mul_ne_zero h1 hx) (by simpa using m₂)⟩
  rw [tr_comm, ← mul_assoc]; exact T (.mul_right rfl k)

theorem nonC_of_tr {c : A} (hc : c ≠ 0) (h : tr F c = 0) : NonC F c := by
  rintro ⟨r, rfl⟩
  exact hc (by simpa using h)

/-- **Wang's theorem.** Every element of reduced norm one is a commutator. -/
theorem exists_comm {x : A} (h : nr F x = 1) :
    ∃ c u : A, c ≠ 0 ∧ u ≠ 0 ∧ x = c⁻¹ * u * c * u⁻¹ := by
  have hx : x ≠ 0 := ne_of_nr (F := F) (by simp [h])
  obtain ⟨c, hc, t, s, t', s'⟩ : ∃ c : A, c ≠ 0 ∧ tr F c = 0 ∧ mid F c = 0 ∧
      tr F (c * x) = 0 ∧ mid F (c * x) = 0 := by
    by_cases n : NonC F x
    · exact exists_pure n
    obtain ⟨r, rfl⟩ := not_not.1 n
    obtain ⟨y, hy⟩ := exists_nonC (F := F) (A := A)
    obtain ⟨c, hc, t, s, -⟩ := exists_pure hy
    have k : c * algebraMap F A r = r • c := by rw [← Algebra.commutes, Algebra.smul_def]
    exact ⟨c, hc, t, s, by simp [k, t], by rw [k, mid_smul, s, mul_zero]⟩
  obtain ⟨u, hu, e⟩ := exists_conj_of_chi_eq (y := c * x) (nonC_of_tr hc t)
    (by rw [chi, chi, t, s, t', s', map_mul, h, mul_one])
  exact ⟨c, u, hc, hu, by rw [mul_assoc c⁻¹, e]; simp [mul_assoc, hc, hu]⟩

end

end LatticeDecay.Ei
end
