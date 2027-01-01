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

public import OddDegreeKernel.Prelude

/-!
# Companion matrices, Krylov matrices and Hankel forms

Shared infrastructure for pairs of forms. For a monic polynomial `f` of degree `n`,
`cmp n f` is its companion matrix, whose Krylov matrix at `e₀` is the identity, and `refG n f`
is the Gram matrix of the form `(z, z') ↦ ε · λ(z z')` in the basis `1, x, …, x^(n-1)`, where
`λ` reads off the coefficient of `x^(n-1)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Pencil

open Matrix Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- The first basis vector. -/
def e0 (n : ℕ) : Fin n → R := fun i => if (i : ℕ) = 0 then 1 else 0

/-- The Krylov matrix: column `j` is `U ^ j *ᵥ v`. -/
def kry (U : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j => ((U ^ (j : ℕ)) *ᵥ v) i

theorem kry_col (U : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (j : Fin n) :
    kry U v *ᵥ Pi.single j 1 = (U ^ (j : ℕ)) *ᵥ v := by
  rw [mulVec_single_one]; rfl

theorem e0_eq (hn : 0 < n) : (e0 n : Fin n → R) = Pi.single ⟨0, hn⟩ 1 := by
  ext i; simp [e0, Pi.single_apply, Fin.ext_iff]

theorem kry_e0 (hn : 0 < n) (U : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    kry U v *ᵥ e0 n = v := by
  rw [e0_eq hn, kry_col]; simp

theorem pow_mul_eq {U V K : Matrix (Fin n) (Fin n) R} (h : U * K = K * V) (k : ℕ) :
    U ^ k * K = K * V ^ k := (SemiconjBy.pow_right (show SemiconjBy K V U from h.symm) k).eq.symm

theorem mul_kry {U V K : Matrix (Fin n) (Fin n) R} (h : U * K = K * V) (v : Fin n → R) :
    K * kry V v = kry U (K *ᵥ v) := by
  refine ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, kry_col, kry_col, mulVec_mulVec, mulVec_mulVec,
    pow_mul_eq h]

theorem kry_mulVec (U : Matrix (Fin n) (Fin n) R) (v c : Fin n → R) :
    kry U v *ᵥ c = ∑ j : Fin n, c j • ((U ^ (j : ℕ)) *ᵥ v) := by
  ext i
  simp [kry, mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The polynomial with coefficient vector `c`. -/
noncomputable def poly (c : Fin n → R) : R[X] := ∑ j : Fin n, C (c j) * X ^ (j : ℕ)

theorem kry_mulVec_eq (U : Matrix (Fin n) (Fin n) R) (v c : Fin n → R) :
    kry U v *ᵥ c = aeval U (poly c) *ᵥ v := by
  rw [kry_mulVec, poly, map_sum, sum_mulVec]
  simp [← Algebra.smul_def, smul_mulVec]

theorem coeff_poly (c : Fin n → R) (k : ℕ) :
    (poly c).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩] <;> simp +contextual [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem poly_eq_zero {c : Fin n → R} (h : poly c = 0) : c = 0 := by
  ext i; simpa [coeff_poly] using congrArg (fun p => p.coeff i) h

theorem degree_poly_lt (c : Fin n → R) : (poly c).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm; simp [coeff_poly, not_lt.2 hm]

/-- The companion matrix of `f`, a monic polynomial of degree `n`. -/
def cmp (n : ℕ) (f : R[X]) : Matrix (Fin n) (Fin n) R :=
  of fun i j => if (j : ℕ) + 1 < n then (if (i : ℕ) = j + 1 then 1 else 0) else -f.coeff i

theorem cmp_col_lt (f : R[X]) (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    cmp n f *ᵥ Pi.single j 1 = Pi.single ⟨j + 1, hj⟩ 1 := by
  rw [mulVec_single_one]; ext i; simp [cmp, hj, Pi.single_apply, Fin.ext_iff]

theorem cmp_col_last (f : R[X]) (j : Fin n) (hj : ¬ (j : ℕ) + 1 < n) :
    cmp n f *ᵥ Pi.single j 1 = fun i : Fin n => -f.coeff i := by
  rw [mulVec_single_one]; ext i; simp [cmp, hj]

theorem cmp_pow_e0 (f : R[X]) (k : ℕ) (hk : k < n) :
    (cmp n f ^ k) *ᵥ e0 n = Pi.single ⟨k, hk⟩ 1 := by
  induction k with
  | zero => rw [pow_zero, one_mulVec, e0_eq hk]
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih (by omega), cmp_col_lt f _ hk]

theorem kry_cmp (f : R[X]) : kry (cmp n f) (e0 n) = 1 := by
  refine ext_of_mulVec_single fun j => ?_
  rw [kry_col, cmp_pow_e0 f j j.2, one_mulVec]

theorem aeval_poly_cmp (f : R[X]) (c : Fin n → R) : aeval (cmp n f) (poly c) *ᵥ e0 n = c := by
  rw [← kry_mulVec_eq, kry_cmp, one_mulVec]

theorem eq_X_pow_add_poly {f : R[X]} (hf : f.Monic) (hd : f.natDegree = n) :
    f = X ^ n + poly (fun i : Fin n => f.coeff i) := by
  ext k
  rw [coeff_add, coeff_X_pow, coeff_poly]
  rcases lt_trichotomy k n with h | rfl | h
  · simp [h, h.ne]
  · simp [← hd, hf.coeff_natDegree]
  · simp [h.ne', not_lt.2 h.le, coeff_eq_zero_of_natDegree_lt (hd ▸ h)]

theorem aeval_cmp_e0 {f : R[X]} (hf : f.Monic) (hd : f.natDegree = n) (hn : 0 < n) :
    aeval (cmp n f) f *ᵥ e0 n = 0 := by
  rw [show aeval (cmp n f) f = aeval (cmp n f) (X ^ n + poly (fun i : Fin n => f.coeff i)) by
    rw [← eq_X_pow_add_poly hf hd]]
  rw [map_add, add_mulVec, aeval_poly_cmp, map_pow, aeval_X]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ', ← mulVec_mulVec, cmp_pow_e0 f m (by omega), cmp_col_last f _ (by simp)]
  ext i; simp

theorem mul_kry_cmp {f : R[X]} (hf : f.Monic) (hd : f.natDegree = n)
    {U : Matrix (Fin n) (Fin n) R} (hU : aeval U f = 0) (v : Fin n → R) :
    U * kry U v = kry U v * cmp n f := by
  refine ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, kry_col, mulVec_mulVec, ← pow_succ']
  by_cases hj : (j : ℕ) + 1 < n
  · rw [cmp_col_lt f j hj, kry_col]
  · rw [cmp_col_last f j hj, show (j : ℕ) + 1 = n by omega, kry_mulVec_eq]
    have h := hU
    rw [eq_X_pow_add_poly hf hd, map_add, map_pow, aeval_X] at h
    have : (poly fun i : Fin n => -f.coeff i) = -poly fun i : Fin n => f.coeff i := by
      simp [poly]
    rw [this, map_neg, eq_neg_of_add_eq_zero_left h]

theorem commute_aeval (U : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    U * aeval U p = aeval U p * U := by
  have := congrArg (aeval U) (mul_comm X p)
  simpa using this

theorem aeval_mul_eq {U V K : Matrix (Fin n) (Fin n) R} (h : U * K = K * V) (p : R[X]) :
    aeval U p * K = K * aeval V p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_assoc,
      mul_smul_comm, pow_mul_eq h]

theorem eq_zero_of_kry {U M : Matrix (Fin n) (Fin n) R} {v : Fin n → R} (hK : kry U v = 1)
    (hM : M * U = U * M) (h0 : M *ᵥ v = 0) : M = 0 := by
  rw [← mul_one M, ← hK, mul_kry hM.symm, h0]
  ext i j; simp [kry]

theorem aeval_cmp {f : R[X]} (hf : f.Monic) (hd : f.natDegree = n) (hn : 0 < n) :
    aeval (cmp n f) f = 0 :=
  eq_zero_of_kry (kry_cmp f) (commute_aeval _ _).symm (aeval_cmp_e0 hf hd hn)

/-- A matrix commuting with `cmp f` is a polynomial in it. -/
theorem eq_aeval_of_commute {f : R[X]} {M : Matrix (Fin n) (Fin n) R}
    (hM : cmp n f * M = M * cmp n f) : M = aeval (cmp n f) (poly (M *ᵥ e0 n)) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_kry (kry_cmp f) ?_ (by rw [sub_mulVec, aeval_poly_cmp, sub_self])
  rw [sub_mul, mul_sub, hM, commute_aeval]

theorem aeval_transpose' (U : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval Uᵀ p = (aeval U p)ᵀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, transpose_add, hp, hq]
  | monomial k a => simp [aeval_monomial, ← Algebra.smul_def, transpose_pow]

/-! ### Self-adjointness -/

/-- `U` is self-adjoint for the form `A`. -/
def SA (A U : Matrix (Fin n) (Fin n) R) : Prop := A * U = Uᵀ * A

theorem SA.aeval {A U : Matrix (Fin n) (Fin n) R} (h : SA A U) (p : R[X]) :
    SA A (aeval U p) := by
  unfold SA
  rw [← aeval_mul_eq h.symm, aeval_transpose']

theorem SA.pow {A U : Matrix (Fin n) (Fin n) R} (h : SA A U) (k : ℕ) : SA A (U ^ k) := by
  unfold SA; rw [transpose_pow]; exact (pow_mul_eq h.symm k).symm

theorem SA.isSymm {A U : Matrix (Fin n) (Fin n) R} (h : SA A U) (hA : A.IsSymm) :
    (A * U).IsSymm := by
  unfold IsSymm; rw [transpose_mul, hA.eq, h]

theorem SA.congr {A U V K : Matrix (Fin n) (Fin n) R} (h : SA A U) (hK : U * K = K * V) :
    SA (Kᵀ * A * K) V := by
  unfold SA at *
  calc Kᵀ * A * K * V = Kᵀ * (A * U) * K := by simp only [mul_assoc, ← hK]
    _ = (U * K)ᵀ * A * K := by rw [h, transpose_mul]; simp only [mul_assoc]
    _ = _ := by rw [hK, transpose_mul]; simp only [mul_assoc]

theorem isSymm_congr {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm)
    (K : Matrix (Fin n) (Fin n) R) : (Kᵀ * A * K).IsSymm := by
  unfold IsSymm; rw [transpose_mul, transpose_mul, transpose_transpose, hA.eq, mul_assoc]

/-- The Hankel form attached to the functional `w`. -/
def hank (U : Matrix (Fin n) (Fin n) R) (w v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j => w ⬝ᵥ ((U ^ ((i : ℕ) + j)) *ᵥ v)

theorem hank_isSymm (U : Matrix (Fin n) (Fin n) R) (w v : Fin n → R) : (hank U w v).IsSymm := by
  ext i j; simp [hank, add_comm]

theorem hank_eq (U : Matrix (Fin n) (Fin n) R) (w v : Fin n → R) :
    hank U w v = (kry Uᵀ w)ᵀ * kry U v := by
  ext i j
  change w ⬝ᵥ _ = ((Uᵀ ^ (i : ℕ)) *ᵥ w) ⬝ᵥ ((U ^ (j : ℕ)) *ᵥ v)
  rw [← transpose_pow, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← pow_add]

theorem hank_cmp (f : R[X]) (w : Fin n → R) : hank (cmp n f) w (e0 n) = (kry (cmp n f)ᵀ w)ᵀ := by
  rw [hank_eq, kry_cmp, mul_one]

theorem sa_hank {f : R[X]} (hf : f.Monic) (hd : f.natDegree = n) (hn : 0 < n)
    (w : Fin n → R) : SA (hank (cmp n f) w (e0 n)) (cmp n f) := by
  unfold SA
  rw [hank_cmp, ← transpose_mul, ← mul_kry_cmp hf hd, transpose_mul, transpose_transpose]
  rw [aeval_transpose', aeval_cmp hf hd hn, transpose_zero]

/-- A form for which `cmp f` is self-adjoint is determined by its first row. -/
theorem eq_hank_of_sa {f : R[X]} {H : Matrix (Fin n) (Fin n) R} (h : SA H (cmp n f)) :
    H = hank (cmp n f) (e0 n ᵥ* H) (e0 n) := by
  rw [hank_cmp]
  have : Hᵀ = kry (cmp n f)ᵀ (e0 n ᵥ* H) := by
    rw [← mulVec_transpose, ← mul_kry (show (cmp n f)ᵀ * Hᵀ = Hᵀ * cmp n f by rw [← transpose_mul, h, transpose_mul,
      transpose_transpose]), kry_cmp, mul_one]
  rw [← this, transpose_transpose]

/-- The functional reading off the last coordinate. -/
def top (n : ℕ) (ε : R) : Fin n → R := fun i => if (i : ℕ) + 1 = n then ε else 0

theorem top_dot_pow (f : R[X]) (ε : R) {k : ℕ} (hk : k < n) :
    top n ε ⬝ᵥ ((cmp n f ^ k) *ᵥ e0 n) = if k + 1 = n then ε else 0 := by
  rw [cmp_pow_e0 f k hk, dotProduct_single, mul_one]; rfl

/-- The form with sign `ε` attached to `f`. -/
def rawG (n : ℕ) (ε : R) (f : R[X]) : Matrix (Fin n) (Fin n) R :=
  hank (cmp n f) (top n ε) (e0 n)

theorem det_rawG (ε : R) (f : R[X]) :
    ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R) * (rawG n ε f).det = ε ^ n := by
  rw [← det_permute', det_of_isLowerTriangular]
  · have : ∀ i : Fin n, (rawG n ε f).submatrix id Fin.revPerm i i = ε := by
      intro i
      simp only [submatrix_apply, id, rawG, hank, of_apply, Fin.revPerm_apply, Fin.val_rev]
      rw [top_dot_pow f ε (by omega), ite_eq_left (by omega)]
    rw [Finset.prod_congr rfl fun i _ => this i]; simp
  · intro i j hij
    have hij : i < j := hij
    simp only [submatrix_apply, id, rawG, hank, of_apply, Fin.revPerm_apply, Fin.val_rev]
    rw [Fin.lt_def] at hij
    rw [top_dot_pow f ε (by omega), ite_eq_right (by omega)]

/-- The sign of the reversal permutation, `(-1)^((n-1)/2)` for odd `n`. -/
def sgn (n : ℕ) : ℤ := (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ)

theorem sgn_mul_self (n : ℕ) : (sgn n : R) * sgn n = 1 := by
  rw [sgn, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

theorem sgn_ne_zero [Nontrivial R] (n : ℕ) : (sgn n : R) ≠ 0 := fun h => by
  have := sgn_mul_self (R := R) n; rw [h, mul_zero] at this; exact zero_ne_one this

/-- The reference form attached to `f`, of determinant one in odd dimension. -/
def refG (n : ℕ) (f : R[X]) : Matrix (Fin n) (Fin n) R := rawG n (sgn n) f

theorem det_refG (hn : Odd n) (f : R[X]) : (refG n f).det = 1 := by
  have h := det_rawG (n := n) (sgn n : R) f
  obtain ⟨k, hk⟩ := hn
  rw [hk, pow_succ, pow_mul, sq, sgn_mul_self, one_pow, one_mul, ← hk] at h
  change (sgn n : R) * (refG n f).det = _ at h
  rw [← one_mul (refG n f).det, ← sgn_mul_self n, mul_assoc, h, sgn_mul_self]

theorem sa_refG {f : R[X]} (hf : f.Monic) (hd : f.natDegree = n) (hn : 0 < n) :
    SA (refG n f) (cmp n f) := sa_hank hf hd hn _

theorem refG_isSymm (f : R[X]) : (refG n f).IsSymm := hank_isSymm _ _ _

/-! ### Change of rings -/

theorem map_e0 (φ : R →+* S) : φ ∘ (e0 n : Fin n → R) = e0 n := by
  ext i; simp only [e0, Function.comp]; split_ifs <;> simp

theorem map_cmp (φ : R →+* S) (f : R[X]) : (cmp n f).map φ = cmp n (f.map φ) := by
  ext i j; simp only [cmp, map_apply, of_apply, coeff_map]; split_ifs <;> simp

theorem map_hank (φ : R →+* S) (U : Matrix (Fin n) (Fin n) R) (w v : Fin n → R) :
    (hank U w v).map φ = hank (U.map φ) (φ ∘ w) (φ ∘ v) := by
  ext i j
  simp only [hank, map_apply, of_apply, RingHom.map_dotProduct, ← Matrix.map_pow]
  congr 1; funext k; exact RingHom.map_mulVec φ _ v k

theorem map_refG (φ : R →+* S) (f : R[X]) : (refG n f).map φ = refG n (f.map φ) := by
  rw [refG, refG, rawG, rawG, map_hank, map_cmp, map_e0]
  congr 1; ext i; simp only [top, Function.comp]; split_ifs <;> simp

theorem map_aeval' (φ : R →+* S) (U : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    (aeval U p).map φ = aeval (U.map φ) (p.map φ) :=
  map_aeval_eq_aeval_map (ψ := φ.mapMatrix) (RingHom.ext fun a => by
    ext i j; simp [Matrix.algebraMap_matrix_apply]; split_ifs <;> simp) p U

theorem map_kry (φ : R →+* S) (U : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    (kry U v).map φ = kry (U.map φ) (φ ∘ v) := by
  ext i j
  simp only [kry, map_apply, of_apply, ← Matrix.map_pow, ← RingHom.map_mulVec, Function.comp]

end LayerPart.Pencil
