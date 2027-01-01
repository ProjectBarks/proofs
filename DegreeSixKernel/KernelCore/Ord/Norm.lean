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
public import DegreeSixKernel.KernelCore.Ord.Char
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The reduced norm after base change

Some lemmas on the reduced norm are adapted from
`GaussianModel/SteinbergRankThree/ArithmeticGroup/ReducedNorm.lean` of
https://github.com/constantterm/gln, licensed under Apache 2.0. Changes: the statements and
proofs were rewritten for the setting of this file, with other names, definitions and
imports; the file was given a `module` header and its declarations were made public. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KernelCore.Ord

open KernelCore DegreeSixKernel NumberField TensorProduct Module

noncomputable section
/-! ## Generic determinants -/

section Gen

variable {k D ι : Type} [Field k] [Ring D] [Algebra k D] [Fintype ι] {n : ℕ}
  {K : Type} [CommRing K] [Algebra k K]

/-- The determinant of a generic combination of the `b i` under `ψ`. -/
def gdet (b : ι → D) (ψ : D →ₐ[k] Mat n K) : MvPolynomial ι K :=
  (∑ i, (MvPolynomial.X i : MvPolynomial ι K) • (ψ (b i)).map MvPolynomial.C).det

theorem eval_gdet (b : ι → D) (ψ : D →ₐ[k] Mat n K) (c : ι → K) :
    MvPolynomial.eval c (gdet b ψ) = (∑ i, c i • ψ (b i)).det := by
  rw [gdet, RingHom.map_det]
  congr 1
  ext a d
  simp [Matrix.sum_apply]

theorem map_gdet {L : Type} [CommRing L] [Algebra k L] (b : ι → D) (f : K →ₐ[k] L)
    (ψ : D →ₐ[k] Mat n K) : (gdet b ψ).map (f : K →+* L) = gdet b (push f ψ) := by
  rw [gdet, gdet, RingHom.map_det]
  congr 1
  ext a d
  simp [Matrix.sum_apply, push_apply]

theorem eval_gdet_map (b : ι → D) (ψ : D →ₐ[k] Mat n K) (c : ι → k) :
    MvPolynomial.eval (fun i ↦ algebraMap k K (c i)) (gdet b ψ) = (ψ (∑ i, c i • b i)).det := by
  rw [eval_gdet, map_sum]
  simp only [map_smul, algebraMap_smul]

theorem eval₂_map' {L : Type} [CommRing L] [Algebra k L] (f : K →+* L)
    (hf : f.comp (algebraMap k K) = algebraMap k L) (c : ι → K) (p : MvPolynomial ι k) :
    f (MvPolynomial.eval₂ (algebraMap k K) c p) =
      MvPolynomial.eval₂ (algebraMap k L) (fun i ↦ f (c i)) p := by
  rw [MvPolynomial.eval₂_comp_left, hf]; rfl

variable [Infinite k]

theorem mv_ext {L : Type} [Field L] [Algebra k L] {p q : MvPolynomial ι L}
    (h : ∀ c : ι → k, MvPolynomial.eval (fun i ↦ algebraMap k L (c i)) p =
      MvPolynomial.eval (fun i ↦ algebraMap k L (c i)) q) : p = q := by
  refine MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap k L))
    (fun _ ↦ Set.infinite_range_of_injective (algebraMap k L).injective) fun x hx ↦ ?_
  choose c hc using fun i ↦ hx i trivial
  obtain rfl : x = fun i ↦ algebraMap k L (c i) := funext fun i ↦ (hc i).symm
  exact h c

theorem gdet_eq {L : Type} [Field L] [Algebra k L] (b : ι → D) (ψ : D →ₐ[k] Mat n L)
    {p : MvPolynomial ι k} (N : D → k) (hp : ∀ c, MvPolynomial.eval c p = N (∑ i, c i • b i))
    (hψ : ∀ x, (ψ x).det = algebraMap k L (N x)) :
    gdet b ψ = p.map (algebraMap k L) :=
  mv_ext (k := k) fun c ↦ by
    rw [eval_gdet_map, hψ, ← hp, MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp_left _ (RingHom.id k) c p)

/-- A polynomial over an extension taking values in `k` at points of `k` descends. -/
theorem exists_descend {L : Type} [Field L] [Algebra k L] (p : MvPolynomial ι L)
    (N : (ι → k) → k)
    (h : ∀ c, MvPolynomial.eval (fun i ↦ algebraMap k L (c i)) p = algebraMap k L (N c)) :
    ∃ q : MvPolynomial ι k, ∀ c, MvPolynomial.eval c q = N c := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap k L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k L).injective)
  have hρ' : ∀ a, ρ (algebraMap k L a) = a := LinearMap.congr_fun hρ
  refine ⟨∑ d ∈ p.support, MvPolynomial.monomial d (ρ (p.coeff d)), fun c ↦ ?_⟩
  rw [← hρ' (N c), ← h, MvPolynomial.eval_sum, MvPolynomial.eval_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have : (∏ i, algebraMap k L (c i) ^ d i) = algebraMap k L (∏ i, c i ^ d i) := by simp
  rw [this, mul_comm (p.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end Gen

/-! ## A basis inside the order -/

/-- The index type of a basis of `D`. -/
abbrev Ix (Z : Setup) : Type := Fin (finrank ℚ Z.D)

/-- A basis of `D` inside `O`. -/
def ob (Z : Setup) : Basis (Ix Z) ℚ Z.D :=
  (Basis.ofSpan Z.maxO.1.span.ge).reindex
    ((Basis.ofSpan Z.maxO.1.span.ge).indexEquiv (finBasis ℚ Z.D))

variable {Z : Setup}

theorem ob_mem (i : Ix Z) : ob Z i ∈ Z.O := by
  rw [ob, Basis.reindex_apply]; exact Basis.ofSpan_subset _ ⟨_, rfl⟩

theorem exists_npoly (Z : Setup) : ∃ q : MvPolynomial (Ix Z) ℚ,
    ∀ c, MvPolynomial.eval c q = nrdQ (∑ i, c i • ob Z i) :=
  exists_descend (gdet (ob Z) Z.φ) _ fun c ↦ by rw [eval_gdet_map, det_rep']

/-- The reduced norm as a polynomial in the coordinates. -/
def npoly (Z : Setup) : MvPolynomial (Ix Z) ℚ := (exists_npoly Z).choose

theorem eval_npoly (c : Ix Z → ℚ) :
    MvPolynomial.eval c (npoly Z) = nrdQ (∑ i, c i • ob Z i) := (exists_npoly Z).choose_spec c

theorem gdet_eq_npoly {K : Type} [Field K] [Algebra ℚ K] (ψ : Z.D →ₐ[ℚ] Mat Z.n K) :
    gdet (ob Z) ψ = (npoly Z).map (algebraMap ℚ K) :=
  gdet_eq _ ψ nrdQ eval_npoly (det_rep' ψ)

/-! ## Over a commutative `k`-algebra -/

section Base

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- Coordinates on `R ⊗ D`. -/
def co (R : Type) [CommRing R] [Algebra ℚ R] : R ⊗[ℚ] Z.D ≃ₗ[R] (Ix Z → R) :=
  ((ob Z).baseChange R).equivFun

theorem co_tmul (r : R) (x : Z.D) (i : Ix Z) :
    co R (r ⊗ₜ x) i = r * algebraMap ℚ R ((ob Z).repr x i) := by
  simp [co, Algebra.smul_def, mul_comm]

theorem sum_co (x : R ⊗[ℚ] Z.D) : ∑ i, co R x i • ((1 : R) ⊗ₜ[ℚ] ob Z i) = x := by
  conv_rhs => rw [← ((ob Z).baseChange R).sum_repr x]
  simp only [Basis.baseChange_apply]; rfl

theorem co_map {S : Type} [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (x : R ⊗[ℚ] Z.D)
    (i : Ix Z) : co S (Algebra.TensorProduct.map f (AlgHom.id ℚ Z.D) x) i = f (co R x i) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => simp [a, b]
  | tmul r x => simp [co_tmul]

def nrdBFun (x : R ⊗[ℚ] Z.D) : R := MvPolynomial.eval₂ (algebraMap ℚ R) (co R x) (npoly Z)

section RepB

variable {K : Type} [CommRing K] (ρ : R ⊗[ℚ] Z.D →+* Mat Z.n K) (φ : R →+* K)
  (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r))
include h

theorem repB_smul (r : R) (x : R ⊗[ℚ] Z.D) : ρ (r • x) = φ r • ρ x := by
  rw [Algebra.smul_def, map_mul, h, ← Algebra.smul_def]

theorem repB_eq (x : R ⊗[ℚ] Z.D) : ρ x = ∑ i, φ (co R x i) • ρ (1 ⊗ₜ ob Z i) := by
  conv_lhs => rw [← sum_co x]
  simp only [map_sum, repB_smul ρ φ h]

end RepB

theorem baseChange_algebraMap (r : R) :
    Z.φ.baseChange R (algebraMap R _ r) =
      algebraMap _ _ ((Algebra.TensorProduct.includeLeftRingHom :
        R →+* R ⊗[ℚ] AlgebraicClosure ℚ) r) :=
  (congrArg (_ * ·) (map_one ((Algebra.TensorProduct.includeRight :
    AlgebraicClosure ℚ →ₐ[ℚ] R ⊗[ℚ] AlgebraicClosure ℚ).mapMatrix.comp Z.φ))).trans
    (mul_one _)

theorem includeLeft_inj : Function.Injective
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[ℚ] AlgebraicClosure ℚ) :=
  Algebra.TensorProduct.includeLeft_injective (S := ℚ) (algebraMap ℚ _).injective

theorem nrdBase_eq_fun (x : R ⊗[ℚ] Z.D) : nrdBase Z.φ R x = nrdBFun x ⊗ₜ 1 := by
  let j : AlgebraicClosure ℚ →ₐ[ℚ] R ⊗[ℚ] AlgebraicClosure ℚ :=
    Algebra.TensorProduct.includeRight
  let l : R →+* R ⊗[ℚ] AlgebraicClosure ℚ := Algebra.TensorProduct.includeLeftRingHom
  have h1 := repB_eq (Z.φ.baseChange R).toRingHom l baseChange_algebraMap x
  change (Z.φ.baseChange R x).det = l _
  rw [show Z.φ.baseChange R x = _ from h1, nrdBFun,
    eval₂_map' l (AlgHom.comp_algebraMap (Algebra.TensorProduct.includeLeft (S := ℚ)))]
  have h2 : ∀ i, (Z.φ.baseChange R).toRingHom (1 ⊗ₜ ob Z i) = push j Z.φ (ob Z i) :=
    fun i ↦ Splitting.baseChange_tmul _ _ _
  simp only [h2]
  rw [← eval_gdet, ← map_gdet, gdet_eq_npoly, MvPolynomial.map_map, AlgHom.comp_algebraMap,
    MvPolynomial.eval_map]

/-- The reduced norm on `R ⊗ D`. -/
def nrdB : R ⊗[ℚ] Z.D →* R where
  toFun := nrdBFun
  map_one' := includeLeft_inj (by
    rw [map_one]; exact (nrdBase_eq_fun _).symm.trans (map_one _))
  map_mul' x y := includeLeft_inj (by
    rw [map_mul]
    exact (nrdBase_eq_fun _).symm.trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (nrdBase_eq_fun x) (nrdBase_eq_fun y))))

theorem nrdB_apply (x : R ⊗[ℚ] Z.D) :
    nrdB x = MvPolynomial.eval₂ (algebraMap ℚ R) (co R x) (npoly Z) := rfl

theorem nrdBase_eq (x : R ⊗[ℚ] Z.D) : nrdBase Z.φ R x = nrdB x ⊗ₜ 1 := nrdBase_eq_fun x

theorem nrdBase_eq_one_iff (x : R ⊗[ℚ] Z.D) : nrdBase Z.φ R x = 1 ↔ nrdB x = 1 := by
  rw [nrdBase_eq]
  exact (includeLeft_inj).eq_iff' (map_one _)

@[simp] theorem nrdB_map {S : Type} [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S)
    (x : R ⊗[ℚ] Z.D) :
    nrdB (Algebra.TensorProduct.map f (AlgHom.id ℚ Z.D) x) = f (nrdB x) := by
  change _ = (f : R →+* S) _
  rw [nrdB_apply, nrdB_apply, eval₂_map' _ f.comp_algebraMap]
  rw [funext (co_map f x)]; rfl

theorem nrdB_sum (c : Ix Z → ℚ) :
    nrdB ((1 : R) ⊗ₜ[ℚ] ∑ i, c i • ob Z i) = algebraMap ℚ R (nrdQ (∑ i, c i • ob Z i)) := by
  rw [nrdB_apply, ← eval_npoly]
  have : co R ((1 : R) ⊗ₜ[ℚ] ∑ i, c i • ob Z i) = algebraMap ℚ R ∘ c := by
    funext i; rw [co_tmul, Basis.repr_sum_self, one_mul]; rfl
  rw [this]
  exact (MvPolynomial.eval₂_comp_left _ (RingHom.id ℚ) c _).symm

@[simp] theorem nrdB_one_tmul (x : Z.D) :
    nrdB ((1 : R) ⊗ₜ[ℚ] x) = algebraMap ℚ R (nrdQ x) := by
  rw [← (ob Z).sum_repr x, nrdB_sum]

end Base

/-! ## Over a field -/

section Fld

variable {K : Type} [Field K] [Algebra ℚ K]

theorem det_extendHom (ψ : Z.D →ₐ[ℚ] Mat Z.n K) (x : K ⊗[ℚ] Z.D) :
    (extendHom ψ x).det = nrdB x := by
  conv_lhs => rw [← sum_co x]
  simp only [map_sum, map_smul, extendHom_tmul, one_smul]
  rw [← eval_gdet, gdet_eq_npoly, MvPolynomial.eval_map]; rfl

theorem det_algEquiv (ψ : K ⊗[ℚ] Z.D ≃ₐ[K] Mat Z.n K) (x : K ⊗[ℚ] Z.D) :
    (ψ x).det = nrdB x := by
  rw [← det_extendHom (restrictHom ψ)]
  congr 1
  conv_lhs => rw [← sum_co x]
  conv_rhs => rw [← sum_co x]
  simp only [map_sum, map_smul, extendHom_tmul, one_smul]
  rfl

@[simp] theorem nrdB_algebraMap (r : K) : nrdB (algebraMap K (K ⊗[ℚ] Z.D) r) = r ^ Z.n := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  let i : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom _ _ _
  let j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  change i _ = i _
  rw [← nrdB_map i, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul,
    map_one, ← det_extendHom (push j Z.φ), extendHom_tmul]

  rw [Algebra.algebraMap_eq_smul_one, Matrix.det_smul]; simp [i]

theorem nrdB_smul (r : K) (x : K ⊗[ℚ] Z.D) : nrdB (r • x) = r ^ Z.n * nrdB x := by
  rw [Algebra.smul_def, map_mul, nrdB_algebraMap]

theorem nrdB_zero : nrdB (0 : K ⊗[ℚ] Z.D) = 0 := by
  simpa [zero_pow (n_ne Z)] using nrdB_algebraMap (Z := Z) (0 : K)

theorem det_lmul_map {L : Type} [Field L] [Algebra ℚ L] (f : K →ₐ[ℚ] L)
    (x : K ⊗[ℚ] Z.D) :
    LinearMap.det (Algebra.lmul L _ (Algebra.TensorProduct.map f (AlgHom.id ℚ Z.D) x)) =
      f (LinearMap.det (Algebra.lmul K _ x)) := by
  rw [← LinearMap.det_toMatrix ((ob Z).baseChange K), ← LinearMap.det_toMatrix ((ob Z).baseChange L),
    AlgHom.map_det]
  congr 1
  ext i j
  simp only [LinearMap.toMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
    Basis.baseChange_apply, Algebra.coe_lmul_eq_mul, LinearMap.mulLeft_apply]
  have := co_map f (x * (1 ⊗ₜ ob Z j)) i
  rw [map_mul, Algebra.TensorProduct.map_tmul, map_one] at this
  exact this

theorem det_lmul_B (x : K ⊗[ℚ] Z.D) :
    LinearMap.det (Algebra.lmul K _ x) = nrdB x ^ Z.n := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  let i : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom _ _ _
  let j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  change i _ = i _
  rw [← det_lmul_map i, map_pow, ← nrdB_map i,
    ← det_lmul_algEquiv (extendEquiv Z.rank (push j Z.φ)), det_lmul_mat]
  exact congrArg (· ^ Z.n) (det_extendHom _ _)

end Fld

/-! ## Inverses from the regular characteristic polynomial -/

/-- The characteristic polynomial of left multiplication by `x`. -/
def rch {K A : Type} [CommRing K] [Ring A] [Algebra K A] [Module.Free K A] [Module.Finite K A]
    (x : A) : Polynomial K := (Algebra.lmul K A x).charpoly

theorem aeval_rch {K A : Type} [CommRing K] [Ring A] [Algebra K A] [Module.Free K A]
    [Module.Finite K A] (x : A) : Polynomial.aeval x (rch (K := K) x) = 0 := by
  apply Algebra.lmul_injective (R := K)
  rw [← Polynomial.aeval_algHom_apply, map_zero, rch, LinearMap.aeval_self_charpoly]

theorem exists_inv_of_det {K A : Type} [CommRing K] [Ring A] [Algebra K A] [Module.Free K A]
    [Module.Finite K A] {x : A} (h : IsUnit (LinearMap.det (Algebra.lmul K A x))) :
    ∃ q : Polynomial K, x * Polynomial.aeval x q = 1 ∧ Polynomial.aeval x q * x = 1 := by
  rw [LinearMap.det_eq_sign_charpoly_coeff] at h
  obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_right h
  exact exists_inv_of_aeval (aeval_rch (K := K) x) (c := -((u⁻¹ : Kˣ) : K)) (by
    rw [rch, ← hu, neg_mul, Units.inv_mul])

theorem isUnit_of_nrdB {K : Type} [Field K] [Algebra ℚ K] {x : K ⊗[ℚ] Z.D}
    (h : nrdB x ≠ 0) : IsUnit x := by
  obtain ⟨q, h1, h2⟩ := exists_inv_of_det (K := K) (x := x)
    (by rw [det_lmul_B]; exact (pow_ne_zero _ h).isUnit)
  exact ⟨⟨x, _, h1, h2⟩, rfl⟩

end

end KernelCore.Ord
end
