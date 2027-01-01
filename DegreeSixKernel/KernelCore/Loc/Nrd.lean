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
public import DegreeSixKernel.KernelCore.Loc.SK
public import DegreeSixKernel.KernelCore.Ord.Norm
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The reduced norm on the division algebra underlying a matrix algebra -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KernelCore.Loc

open KernelCore Polynomial Module Ord TensorProduct

noncomputable section
section Gen

variable {F D : Type} [Field F] [Infinite F] [DivisionRing D] [Algebra F D]
  [Algebra.IsCentral F D] [FiniteDimensional F D]

/-- `D` as a left vector space over a subfield. -/
def LMod {M : Type} [Field M] [Algebra F M] (_ : M →ₐ[F] D) : Type := D

theorem det_lmul_emb {M : Type} [Field M] [Algebra F M] [FiniteDimensional F M]
    (f : M →ₐ[F] D) {d : ℕ} (hM : finrank F M = d) (hD : finrank F D = d * d) (z : M) :
    LinearMap.det (Algebra.lmul F D (f z)) = Algebra.norm F z ^ d := by
  let _ : AddCommGroup (LMod f) := inferInstanceAs (AddCommGroup D)
  let _ : Module F (LMod f) := inferInstanceAs (Module F D)
  let _ : Module M (LMod f) := Module.compHom D f.toRingHom
  have : IsScalarTower F M (LMod f) := ⟨fun c m (x : D) ↦ by
    change f (c • m) * x = c • (f m * x); rw [map_smul, smul_mul_assoc]⟩
  have : Module.Finite F (LMod f) := inferInstanceAs (Module.Finite F D)
  have : Module.Finite M (LMod f) := Module.Finite.of_restrictScalars_finite F M _
  have hr : finrank M (LMod f) = d := by
    have := Module.finrank_mul_finrank F M (LMod f)
    rw [hM, show finrank F (LMod f) = d * d from hD] at this
    exact Nat.eq_of_mul_eq_mul_left (hM ▸ finrank_pos) this
  let u : Module.End M (LMod f) := z • 1
  have hu : LinearMap.det (Algebra.lmul F D (f z)) = LinearMap.det (u.restrictScalars F) := rfl
  rw [hu, LinearMap.det_restrictScalars, LinearMap.det_smul, hr, map_one, mul_one, map_pow]

/-- A polynomial whose `n`-th power is `X ^ (d * n)` and with value `1` at `1` is `X ^ d`. -/
theorem eq_X_pow {h : F[X]} {d n : ℕ} (hn : n ≠ 0) (h1 : h.eval 1 = 1)
    (H : h ^ n = X ^ (d * n)) : h = X ^ d := by
  obtain ⟨i, -, u, hu⟩ := (dvd_prime_pow prime_X _).1 (H ▸ dvd_pow_self h hn)
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have := congrArg (eval 1) hu
  rw [← hc] at this hu
  simp [h1] at this
  rw [this, C_1, mul_one] at hu
  rw [hu, ← pow_mul] at H
  have := congrArg natDegree H
  simp only [natDegree_X_pow] at this
  rw [hu, Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) this]

/-- A polynomial function that is multiplicative and whose `n`-th power is that of the field
norm on maximal subfields is the reduced norm. -/
theorem isNrd_of_pow {ν : D →* F} {n : ℕ} (hn : n ≠ 0)
    (hpoly : ∀ x y : D, ∃ p : F[X], ∀ t, p.eval t = ν (t • x + y))
    (hpow : ∀ (M : Type) [Field M] [Algebra F M] [FiniteDimensional F M] (f : M →ₐ[F] D),
      finrank F M = TauCeti.Algebra.deg F D → ∀ y, ν (f y) ^ n = Algebra.norm F y ^ n) :
    IsNrd ν := by
  intro M _ _ _ f hM y
  set d := TauCeti.Algebra.deg F D
  have hsc : ∀ t : F, ν (algebraMap F D t) = t ^ d := by
    obtain ⟨h, hh⟩ := hpoly 1 0
    simp only [add_zero, ← Algebra.algebraMap_eq_smul_one] at hh
    have : h = X ^ d := eq_X_pow hn (by simp [hh]) (Polynomial.funext fun t ↦ by
      rw [eval_pow, hh, ← f.commutes, hpow M f hM, Algebra.norm_algebraMap, hM]; simp [pow_mul])
    intro t; rw [← hh, this]; simp
  obtain ⟨p, hp⟩ := hpoly 1 (-f y)
  obtain ⟨u, hu⟩ := hpoly (-f y) 1
  let q := (Algebra.lmul F M y).charpoly
  have hq : q.Monic := LinearMap.charpoly_monic _
  have hqd : q.natDegree = d := by rw [LinearMap.charpoly_natDegree, hM]
  have hp' : ∀ t, p.eval t = ν (f (algebraMap F M t - y)) := fun t ↦ by
    rw [hp, map_sub, f.commutes, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  have hpq : p ^ n = q ^ n := Polynomial.funext fun t ↦ by
    rw [eval_pow, eval_pow, hp', hpow M f hM, eval_charpoly_lmul]; rfl
  have hpd : p.natDegree = d := by
    have := congrArg natDegree hpq
    rw [natDegree_pow, natDegree_pow, hqd] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) this
  have hrefl : reflect d p = u := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : F)).infinite_compl.mono
      fun s hs ↦ ?_)
    have hs : s ≠ 0 := hs
    let _ := invertibleOfNonzero (inv_ne_zero hs)
    have := eval₂_reflect_mul_pow (RingHom.id F) s⁻¹ d p hpd.le
    simp only [invOf_eq_inv, inv_inv, eval₂_id] at this
    change (reflect d p).eval s = u.eval s
    rw [← mul_left_inj' (pow_ne_zero d (inv_ne_zero hs)), this, hp, hu, ← hsc, ← map_mul]
    congr 1
    rw [← Algebra.commutes, ← Algebra.smul_def, smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul, add_comm]
  have hmon : p.Monic := by
    have := congrArg (eval 0) hrefl
    rw [hu, zero_smul, zero_add, map_one, ← coeff_zero_eq_eval_zero, coeff_reflect] at this
    rw [Monic, leadingCoeff, hpd]
    have h0 : revAt d 0 = d := by simp [revAtFun]
    rwa [h0] at this
  have := congrArg (fun p : F[X] ↦ (-1) ^ d * p.coeff 0) (eq_of_pow_eq hmon hq hn hpq)
  simp only [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, hM] at this ⊢
  rw [← this, coeff_zero_eq_eval_zero, hp']
  have : f (algebraMap F M 0 - y) = algebraMap F D (-1) * f y := by simp
  rw [this, map_mul, hsc, ← mul_assoc, ← mul_pow]; simp

/-- Entries of a matrix. -/
def ents (r : ℕ) : Matrix (Fin r) (Fin r) D ≃ₗ[F] (Fin r × Fin r → D) where
  toFun A ij := A ij.1 ij.2
  invFun c := Matrix.of fun i j ↦ c (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The diagonal matrix with `a` in position `o`. -/
def dgm {r : ℕ} (o : Fin r) : D →* Matrix (Fin r) (Fin r) D where
  toFun a := Matrix.diagonal fun i ↦ if i = o then a else 1
  map_one' := by simp
  map_mul' a b := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp

theorem dgm_apply {r : ℕ} (o : Fin r) (a : D) :
    dgm o a = Matrix.diagonal fun i ↦ if i = o then a else 1 := rfl

theorem dgm_line {r : ℕ} (o : Fin r) (t : F) (x y : D) :
    dgm o (t • x + y) = t • Matrix.single o o x + dgm o y := by
  ext i j
  simp only [dgm_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : i = o
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  · have : ¬ (o = i ∧ o = j) := by rintro ⟨rfl, rfl⟩; exact hij rfl
    simp [hij, this]

theorem det_lmul_dgm {r : ℕ} (o : Fin r) (a : D) :
    LinearMap.det (Algebra.lmul F _ (dgm o a)) = LinearMap.det (Algebra.lmul F D a) ^ r := by
  rw [det_eq_of_conj (ents r) (g := LinearMap.pi fun ij : Fin r × Fin r ↦
    Algebra.lmul F D (if ij.1 = o then a else 1) ∘ₗ LinearMap.proj ij) fun B ↦ ?_,
    LinearMap.det_pi, Fintype.prod_prod_type]
  · rw [Finset.prod_eq_single o (fun i _ hi ↦ by
      simp only [hi, ite_false, map_one, Finset.prod_const_one]) (by simp)]; simp

  · ext ij
    exact Matrix.diagonal_mul _ B ij.1 ij.2

end Gen

variable {Z : Setup} {K : Type} [Field K] [Algebra ℚ K]

/-- The reduced norm along a line, as a polynomial. -/
theorem exists_poly_nrdB (x y : K ⊗[ℚ] Z.D) :
    ∃ p : K[X], ∀ t, p.eval t = nrdB (t • x + y) := by
  refine ⟨MvPolynomial.eval₂ (C.comp (algebraMap ℚ K))
    (fun i ↦ C (co K x i) * X + C (co K y i)) (npoly Z), fun t ↦ ?_⟩
  rw [nrdB_apply, ← coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  have : (evalRingHom t).comp (C.comp (algebraMap ℚ K)) = algebraMap ℚ K := by ext; simp
  rw [this]; congr 1; ext i
  simp only [Function.comp_apply, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, map_add,
    map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

variable {D : Type} [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
  [FiniteDimensional K D] {r : ℕ}

/-- The reduced norm on the underlying division algebra. -/
def nrdD (e : K ⊗[ℚ] Z.D ≃ₐ[K] Matrix (Fin r) (Fin r) D) (o : Fin r) : D →* K :=
  (nrdB.comp (e.symm : _ →* K ⊗[ℚ] Z.D)).comp (dgm o)

theorem nrdD_apply (e : K ⊗[ℚ] Z.D ≃ₐ[K] Matrix (Fin r) (Fin r) D) (o : Fin r) (a : D) :
    nrdD e o a = nrdB (e.symm (dgm o a)) := rfl

theorem mul_deg (e : K ⊗[ℚ] Z.D ≃ₐ[K] Matrix (Fin r) (Fin r) D) :
    r * TauCeti.Algebra.deg K D = Z.n := by
  rw [← TauCeti.Algebra.deg_eq_mul_deg_of_algEquiv_matrix e]
  exact TauCeti.Algebra.deg_eq_of_finrank_eq_sq (by rw [finrank_baseChange, Z.rank])

theorem isNrd_nrdD (e : K ⊗[ℚ] Z.D ≃ₐ[K] Matrix (Fin r) (Fin r) D) (o : Fin r) :
    IsNrd (nrdD e o) := by
  have : Infinite K := Infinite.of_injective _ (algebraMap ℚ K).injective
  refine isNrd_of_pow (n_ne Z) (fun x y ↦ ?_) fun M _ _ _ f hM y ↦ ?_
  · obtain ⟨p, hp⟩ := exists_poly_nrdB (e.symm (Matrix.single o o x)) (e.symm (dgm o y))
    exact ⟨p, fun t ↦ by rw [hp, nrdD_apply, dgm_line, map_add e.symm, map_smul e.symm]⟩

  · rw [nrdD_apply, ← det_lmul_B, ← det_lmul_algEquiv e, AlgEquiv.apply_symm_apply,
      det_lmul_dgm, det_lmul_emb f hM (by rw [← sq, TauCeti.Algebra.deg_sq]), ← pow_mul,
      mul_comm _ r, mul_deg e]

end

end KernelCore.Loc
end
