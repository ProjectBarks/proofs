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

-- The proof of `nrdQ_eq_zero` is adapted from
-- github.com/constantterm/gln (commit 9924a353, Apache-2.0),
-- file GaussianModel/SteinbergRankThree/ArithmeticGroup/ReducedNorm.lean.
-- Changes: algebras of any degree over `ℚ` and a renamed lemma.

public import OddDegreeKernel.Inputs
public import OddDegreeKernel.Orders.Basic
public import TauCeti.Algebra.CentralSimple.Subfield
import all OddDegreeKernel.Orders.Basic

/-!  # The reduced characteristic polynomial -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Ord

open Inputs OddDegreeKernel NumberField TensorProduct Polynomial Module

noncomputable section

/-! ## Generalities -/

section Gen

variable {k D : Type} [Field k] [Ring D] [Algebra k D] {n : ℕ}

/-- Postcompose a matrix representation with an algebra homomorphism. -/
def push {K L : Type} [CommRing K] [Algebra k K] [CommRing L] [Algebra k L] (f : K →ₐ[k] L)
    (ψ : D →ₐ[k] Mat n K) : D →ₐ[k] Mat n L := f.mapMatrix.comp ψ

theorem push_apply {K L : Type} [CommRing K] [Algebra k K] [CommRing L] [Algebra k L]
    (f : K →ₐ[k] L) (ψ : D →ₐ[k] Mat n K) (x : D) : push f ψ x = (ψ x).map f := rfl

theorem charpoly_push {K L : Type} [CommRing K] [Algebra k K] [CommRing L] [Algebra k L]
    (f : K →ₐ[k] L) (ψ : D →ₐ[k] Mat n K) (x : D) :
    (push f ψ x).charpoly = (ψ x).charpoly.map (f : K →+* L) := Matrix.charpoly_map _ _

theorem castQ_map {K L : Type} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]
    (f : K →ₐ[ℚ] L) (p : ℚ[X]) : (castQ K p).map (f : K →+* L) = castQ L p := by
  rw [castQ, castQ, Polynomial.map_map, AlgHom.comp_algebraMap]

theorem castQ_inj {K : Type} [Field K] [Algebra ℚ K] : Function.Injective (castQ K) :=
  Polynomial.map_injective _ (algebraMap ℚ K).injective

/-- Columns of a matrix. -/
def cols (n : ℕ) (K : Type) [CommRing K] : Mat n K ≃ₗ[K] (Fin n → Fin n → K) where
  toFun A j i := A i j
  invFun c := Matrix.of fun i j ↦ c j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem det_eq_of_conj {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) {f : M →ₗ[K] M} {g : N →ₗ[K] N}
    (h : ∀ x, e (f x) = g (e x)) : LinearMap.det f = LinearMap.det g := by
  rw [← LinearMap.det_conj f e]
  congr 1
  ext y
  simp [h]

theorem det_lmul_mat {K : Type} [CommRing K] (A : Mat n K) :
    LinearMap.det (Algebra.lmul K (Mat n K) A) = A.det ^ n := by
  rw [det_eq_of_conj (cols n K) (g := LinearMap.pi fun j ↦ A.mulVecLin ∘ₗ LinearMap.proj j)
    fun _ ↦ rfl, LinearMap.det_pi]
  change (∏ _i : Fin n, LinearMap.det (Matrix.toLin' A)) = _
  simp

theorem det_lmul_algEquiv {K A B : Type} [CommRing K] [Ring A] [Algebra K A] [Ring B]
    [Algebra K B] (e : A ≃ₐ[K] B) (x : A) :
    LinearMap.det (Algebra.lmul K B (e x)) = LinearMap.det (Algebra.lmul K A x) := by
  exact (det_eq_of_conj e.toLinearEquiv fun y ↦ by simp).symm

/-- Monic polynomials over a field are determined by a positive power. -/
theorem eq_of_pow_eq {K : Type} [Field K] {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hn : n ≠ 0) (h : f ^ n = g ^ n) : f = g :=
  eq_of_monic_of_associated hf hg (associated_of_dvd_dvd
        ((IsIntegrallyClosed.pow_dvd_pow_iff hn).1 h.dvd)
    ((IsIntegrallyClosed.pow_dvd_pow_iff hn).1 h.symm.dvd))

theorem eval_charpoly_lmul {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (x : A) (t : K) :
    (Algebra.lmul K A x).charpoly.eval t =
      LinearMap.det (Algebra.lmul K A (algebraMap K A t - x)) := by
  rw [LinearMap.eval_charpoly, map_sub (Algebra.lmul K A), AlgHom.commutes]

theorem eval_charpoly_mat {K : Type} [CommRing K] (A : Mat n K) (t : K) :
    A.charpoly.eval t = (algebraMap K (Mat n K) t - A).det := Matrix.eval_charpoly _ _

/-- If `p(x) = 0` and `c * p(0) = -1`, then `x` has an inverse in `R[x]`. -/
theorem exists_inv_of_aeval {R A : Type} [CommRing R] [Ring A] [Algebra R A] {p : R[X]} {x : A}
    (h : aeval x p = 0) {c : R} (hc : c * p.coeff 0 = -1) :
    ∃ q : R[X], x * aeval x q = 1 ∧ aeval x q * x = 1 := by
  have key : x * aeval x (C c * p.divX) = 1 := by
    have h1 := congrArg (aeval x) (X_mul_divX_add p)
    rw [h, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h1
    rw [map_mul, aeval_C, ← mul_assoc, ← Algebra.commutes, mul_assoc, h1, mul_neg, ← map_mul,
      hc, map_neg, map_one, neg_neg]
  refine ⟨_, key, ?_⟩
  have : Commute x (aeval x (C c * p.divX)) := by
    simpa using (Commute.all X (C c * p.divX)).map (aeval x)
  rw [← this.eq, key]

end Gen

/-! ## Over `k` -/

instance (Z : Setup) : NeZero Z.n := ⟨by have := Z.five_le; omega⟩

/-- The `ℚ`-module structure of `D` coming from its algebra structure. -/
instance (priority := high) modD (Z : Setup) : Module ℚ Z.D := Algebra.toModule

instance (priority := high) smulD (Z : Setup) : SMul ℚ Z.D := Algebra.toSMul

instance (priority := high) dsmulD (Z : Setup) : DistribSMul ℚ Z.D :=
  (Algebra.toModule : Module ℚ Z.D).toDistribSMul

variable {Z : Setup}

theorem n_ne (Z : Setup) : Z.n ≠ 0 := NeZero.ne _

theorem exists_chr (x : Z.D) : ∃ f : ℚ[X], Z.HasChar x f := by
  have : (Z.φ x).charpoly ∈ lifts (algebraMap ℚ (AlgebraicClosure ℚ)) := by
    refine (lifts_iff_coeff_lifts _).2 fun i ↦ ?_
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ ?_
    have := charpoly_eq_charpoly Z.φ (push σ.toAlgHom Z.φ) x
    rw [charpoly_push] at this
    simpa using congrArg (fun p : (AlgebraicClosure ℚ)[X] ↦ p.coeff i) this
  obtain ⟨f, hf⟩ := this
  exact ⟨f, hf.symm⟩

/-- The reduced characteristic polynomial. -/
def chr (x : Z.D) : ℚ[X] := (exists_chr x).choose

theorem hasChar (x : Z.D) : Z.HasChar x (chr x) := (exists_chr x).choose_spec

theorem hasChar_iff {x : Z.D} {f : ℚ[X]} : Z.HasChar x f ↔ f = chr x :=
  ⟨fun h ↦ castQ_inj (h.symm.trans (hasChar x)), fun h ↦ h ▸ hasChar x⟩

theorem chr_monic (x : Z.D) : (chr x).Monic :=
  monic_of_injective (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    (show (castQ _ (chr x)).Monic from hasChar x ▸ Matrix.charpoly_monic _)

theorem chr_natDegree (x : Z.D) : (chr x).natDegree = Z.n := by
  rw [← natDegree_map (algebraMap ℚ (AlgebraicClosure ℚ))]
  change (castQ _ _).natDegree = _
  rw [← hasChar x]; simp

section Rep

variable {K : Type} [Field K] [Algebra ℚ K] (ψ : Z.D →ₐ[ℚ] Mat Z.n K)

theorem charpoly_rep (x : Z.D) : (ψ x).charpoly = castQ K (chr x) := by
  let i : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom _ _ _
  let j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  apply Polynomial.map_injective (i : K →+* AlgebraicClosure K) i.injective
  rw [← charpoly_push, charpoly_eq_charpoly (push j Z.φ), charpoly_push, hasChar x,
    castQ_map, castQ_map]

end Rep

/-- The reduced norm on `D`. -/
def nrdFun (x : Z.D) : ℚ := (-1) ^ Z.n * (chr x).coeff 0

theorem det_rep {K : Type} [Field K] [Algebra ℚ K] (ψ : Z.D →ₐ[ℚ] Mat Z.n K) (x : Z.D) :
    (ψ x).det = algebraMap ℚ K (nrdFun x) := by
  rw [Matrix.det_eq_sign_charpoly_coeff, charpoly_rep, castQ, nrdFun, coeff_map, map_mul, map_pow, map_neg, map_one, Fintype.card_fin]

theorem inj_bar : Function.Injective (algebraMap ℚ (AlgebraicClosure ℚ)) :=
  (algebraMap ℚ _).injective

/-- The reduced norm `D → k`. -/
def nrdQ : Z.D →* ℚ where
  toFun := nrdFun
  map_one' := inj_bar (by rw [← det_rep Z.φ]; simp)
  map_mul' x y := inj_bar (by
    rw [map_mul, ← det_rep Z.φ, ← det_rep Z.φ, ← det_rep Z.φ]; simp)

theorem det_rep' {K : Type} [Field K] [Algebra ℚ K] (ψ : Z.D →ₐ[ℚ] Mat Z.n K) (x : Z.D) :
    (ψ x).det = algebraMap ℚ K (nrdQ x) := det_rep ψ x

theorem mem_G_iff (g : Z.Dˣ) : g ∈ OddDegreeKernel.G Z.φ ↔ nrdQ (g : Z.D) = 1 := by
  change (Z.φ g).det = 1 ↔ _
  rw [det_rep', map_eq_one_iff _ inj_bar]

theorem eval_chr (x : Z.D) (t : ℚ) : (chr x).eval t = nrdQ (algebraMap ℚ Z.D t - x) := by
  apply inj_bar
  rw [← det_rep' Z.φ, map_sub, AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ
    (AlgebraicClosure ℚ) (Mat Z.n _), ← eval_charpoly_mat, hasChar x, castQ, eval_map,
    eval₂_at_apply]

@[simp] theorem nrdQ_algebraMap (a : ℚ) : nrdQ (algebraMap ℚ Z.D a) = a ^ Z.n := by
  apply inj_bar
  rw [← det_rep' Z.φ, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]; simp

@[simp] theorem nrdQ_zero : nrdQ (0 : Z.D) = 0 := by
  simpa [zero_pow (n_ne Z)] using nrdQ_algebraMap (Z := Z) 0

@[simp] theorem nrdQ_eq_zero {x : Z.D} : nrdQ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun n ↦ ((Ne.isUnit n).map nrdQ).ne_zero h, by simp +contextual⟩

theorem nrdQ_smul (a : ℚ) (x : Z.D) : nrdQ (a • x) = a ^ Z.n * nrdQ x := by
  rw [Algebra.smul_def, map_mul, nrdQ_algebraMap]

@[simp] theorem aeval_chr (x : Z.D) : aeval x (chr x) = 0 := by
  apply Z.φ.toRingHom.injective
  change Z.φ _ = Z.φ _
  rw [map_zero, ← aeval_algHom_apply, ← aeval_map_algebraMap (AlgebraicClosure ℚ)]
  change aeval _ (castQ _ _) = _
  rw [← hasChar x, Matrix.aeval_self_charpoly]

/-! ## Comparison with the regular representation -/

theorem det_lmul (x : Z.D) : LinearMap.det (Algebra.lmul ℚ Z.D x) = nrdQ x ^ Z.n := by
  apply inj_bar
  rw [← LinearMap.det_baseChange, Algebra.baseChange_lmul,
    ← det_lmul_algEquiv (extendEquiv Z.rank Z.φ), extendEquiv_tmul, one_smul, det_lmul_mat,
    det_rep', map_pow]

theorem chr_eq_of_nrd {x : Z.D} {f : ℚ[X]} (hf : f.Monic)
    (h : ∀ t : ℚ, f.eval t ^ Z.n = nrdQ (algebraMap ℚ Z.D t - x) ^ Z.n) : chr x = f :=
  eq_of_pow_eq (chr_monic x) hf (n_ne Z) (Polynomial.funext fun t ↦ by
    rw [eval_pow, eval_pow, eval_chr, h])

theorem charpoly_lmul (x : Z.D) : (Algebra.lmul ℚ Z.D x).charpoly = chr x ^ Z.n :=
  Polynomial.funext fun t ↦ by rw [eval_charpoly_lmul, det_lmul, eval_pow, eval_chr]

/-- Rows of a matrix. -/
def rows (n : ℕ) (K : Type) [CommRing K] : Mat n K ≃ₗ[K] (Fin n → Fin n → K) where
  toFun A i j := A i j
  invFun c := Matrix.of c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem det_rmul_mat {n : ℕ} {K : Type} [CommRing K] (A : Mat n K) :
    LinearMap.det (LinearMap.mulRight K A) = A.det ^ n := by
  rw [det_eq_of_conj (rows n K) (g := LinearMap.pi fun j ↦ A.transpose.mulVecLin ∘ₗ
    LinearMap.proj j) fun B ↦ ?_, LinearMap.det_pi]
  · change (∏ _i : Fin n, LinearMap.det (Matrix.toLin' A.transpose)) = _
    simp
  funext i
  exact (Matrix.mulVec_transpose A (B i)).symm

theorem baseChange_rmul {k D K : Type} [Field k] [Ring D] [Algebra k D] [CommRing K]
    [Algebra k K] (x : D) :
    (LinearMap.mulRight k x).baseChange K = LinearMap.mulRight K ((1 : K) ⊗ₜ[k] x) := by
  ext i
  simp

theorem det_rmul (x : Z.D) : LinearMap.det (LinearMap.mulRight ℚ x) = nrdQ x ^ Z.n := by
  apply inj_bar
  let e := extendEquiv Z.rank Z.φ
  rw [← LinearMap.det_baseChange (A := AlgebraicClosure ℚ), baseChange_rmul,
    det_eq_of_conj e.toLinearEquiv (g := LinearMap.mulRight _ (Z.φ x)) fun y ↦ by simp [e],
    det_rmul_mat, det_rep', map_pow]

theorem chr_emb {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (hL : finrank ℚ L = Z.n) (f : L →ₐ[ℚ] Z.D) (y : L) :
    chr (f y) = (Algebra.lmul ℚ L y).charpoly := by
  refine chr_eq_of_nrd (LinearMap.charpoly_monic _) fun t ↦ ?_
  rw [← det_rmul, eval_charpoly_lmul, ← AlgHom.commutes f, ← map_sub f]
  set z := algebraMap ℚ L t - y
  let u : Module.End L (TauCeti.BaseChangeModule f) := algebraMap L _ z
  have hr : finrank L (TauCeti.BaseChangeModule f) = Z.n :=
    (TauCeti.BaseChangeModule.finrank_eq_deg f
      (hL.trans (TauCeti.Algebra.deg_eq_of_finrank_eq_sq Z.rank).symm)).trans
      (TauCeti.Algebra.deg_eq_of_finrank_eq_sq Z.rank)
  have hu : LinearMap.det (LinearMap.mulRight ℚ (f z)) =
      LinearMap.det (u.restrictScalars ℚ) :=
    det_eq_of_conj (TauCeti.BaseChangeModule.of f) fun w ↦ by simp [u]
  change _ = LinearMap.det (LinearMap.mulRight ℚ (f z))
  rw [hu, LinearMap.det_restrictScalars]
  simp only [u, Algebra.algebraMap_eq_smul_one (A := Module.End L _), LinearMap.det_smul, hr,
    map_one, mul_one, map_pow]
  rfl

/-! ## Integrality -/

/-- A root of the characteristic polynomial is a root of every annihilating polynomial. -/
theorem isRoot_of_aeval {n : ℕ} {K : Type} [Field K] {A : Mat n K} {p : K[X]}
    (h : aeval A p = 0) {r : K} (hr : A.charpoly.IsRoot r) : p.IsRoot r := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := r)
  have h1 := congrArg (fun f ↦ (aeval A f).det) hq
  simp only [map_sub, h, aeval_C, zero_sub, map_mul, aeval_X, Matrix.det_mul] at h1
  rw [IsRoot.def, eval_charpoly_mat, ← neg_sub, ← neg_one_smul K (A - _), Matrix.det_smul,
    mul_eq_zero] at hr
  rw [(hr.resolve_left (pow_ne_zero _ (by simp))), zero_mul, ← neg_one_smul K (algebraMap _ _ _),
    Matrix.det_smul, Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal] at h1
  simp only [Pi.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd (pow_eq_zero_iff'.1 h1).1 (by simp)
  · exact (pow_eq_zero_iff'.1 h1).1

theorem isIntegral_coeff_chr {x : Z.D} (hx : IsIntegral ℤ x) (i : ℕ) :
    IsIntegral ℤ ((chr x).coeff i) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have h0 : aeval (Z.φ x) (p.map (algebraMap ℤ (AlgebraicClosure ℚ))) = 0 := by
    rw [IsScalarTower.algebraMap_eq ℤ ℚ (AlgebraicClosure ℚ), ← Polynomial.map_map,
      aeval_map_algebraMap,

      aeval_algHom_apply, aeval_map_algebraMap, show aeval x p = 0 from hpx, map_zero]

  have := isIntegral_coeff_of_factors (R := ℤ) (Z.φ x).charpoly
    (by rw [(Matrix.charpoly_monic _).leadingCoeff]; exact isIntegral_one) (IsAlgClosed.splits _)
    (fun r hr ↦ ⟨p, hp, by
      have := isRoot_of_aeval h0 hr
      rwa [IsRoot.def, eval_map] at this⟩) i
  rw [hasChar x, castQ, coeff_map] at this
  exact (isIntegral_algebraMap_iff (A := ℚ) (B := AlgebraicClosure ℚ)).1 this

theorem exists_chr_int {x : Z.D} (hx : IsIntegral ℤ x) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = Z.n ∧ Z.HasChar x (castP ℚ f) := by
  obtain ⟨f, hf, hd, hm⟩ := lifts_and_natDegree_eq_and_monic (f := Int.castRingHom ℚ)
    ((lifts_iff_coeff_lifts _).2 fun i ↦
      IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_coeff_chr hx i)) (chr_monic x)
  exact ⟨f, hm, hd.trans (chr_natDegree x), hasChar_iff.2 hf⟩

theorem coeff_zero_chr {x : Z.D} (h : nrdQ x = 1) : (-1) ^ (Z.n + 1) * (chr x).coeff 0 = -1 := by
  rw [pow_succ', mul_assoc, show (-1) ^ Z.n * (chr x).coeff 0 = 1 from h, mul_one]

theorem aeval_mem_subring {R A : Type} [CommRing R] [Ring A] [Algebra R A] (S : Subring A)
    (hS : ∀ r, algebraMap R A r ∈ S) {x : A} (hx : x ∈ S) (q : R[X]) : aeval x q ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial m a => rw [aeval_monomial]; exact S.mul_mem (hS a) (S.pow_mem hx m)

/-- An element of norm one in the order has its inverse in the order. -/
theorem inv_mem_O {x : Z.D} (hx : x ∈ Z.O) (h : nrdQ x = 1) : x⁻¹ ∈ Z.O := by
  obtain ⟨f, -, -, hf⟩ := exists_chr_int (isIntegral_of_mem Z.maxO.1 hx)
  obtain rfl' := hasChar_iff.1 hf
  have hc : (-1) ^ (Z.n + 1) * f.coeff 0 = -1 := by
    apply IsFractionRing.injective ℤ ℚ
    have := coeff_zero_chr h
    rw [← rfl', castP, coeff_map] at this
    simpa using this
  obtain ⟨q, hq, -⟩ := exists_inv_of_aeval (x := x) (p := f) (by
    rw [← aeval_map_algebraMap ℚ]; exact (congrArg (aeval x) rfl').trans (aeval_chr x)) hc

  rw [inv_eq_of_mul_eq_one_right hq]
  exact aeval_mem_subring (toSubalg Z.maxO.1).toSubring (fun a ↦ (toSubalg Z.maxO.1).algebraMap_mem a) hx q

end

end LayerPart.Ord
