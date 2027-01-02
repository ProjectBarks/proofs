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

public import HomologyGrowth.ReductionTheory.Inst
public import TauCeti.Algebra.CentralSimple.SkolemNoether
public import TauCeti.Algebra.CentralSimple.BaseChange
public import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral

@[expose] public section

/-!
# The determinant over the centre and the reduced norm
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open NumberField HomologyGrowth Module Shared FormTheory
open scoped Matrix TensorProduct

noncomputable section

/-! ### Generic facts -/

/-- Two representations of the same dimension of a central simple algebra have the same
determinant. -/
theorem det_eq_of_algHom {E K A n : Type} [Field E] [Field K] [Algebra E K] [Ring A]
    [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [Fintype n] [DecidableEq n]
    [Nonempty n] (f g : A →ₐ[E] Matrix n n K) (x : A) : (f x).det = (g x).det := by
  obtain ⟨u, hu⟩ := TauCeti.skolemNoether K (AlgHom.liftEquiv E K A _ f)
    (AlgHom.liftEquiv E K A _ g)
  have := hu (1 ⊗ₜ x)
  simp only [AlgHom.liftEquiv_tmul, one_smul] at this
  rw [this, Matrix.det_units_conj]

/-- `d` copies of a representation. -/
def dupHom {E K A n : Type} [Field E] [Field K] [Algebra E K] [Ring A] [Algebra E A]
    [Fintype n] [DecidableEq n] (d : ℕ) (f : A →ₐ[E] Matrix n n K) :
    A →ₐ[E] Matrix (n × Fin d) (n × Fin d) K where
  toRingHom := (Matrix.blockDiagonalRingHom n (Fin d) K).comp
    (RingHom.pi fun _ => f.toRingHom)
  commutes' c := by
    change Matrix.blockDiagonal (fun _ : Fin d => f (algebraMap E A c)) = _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have := Matrix.blockDiagonal_smul c (1 : Fin d → Matrix n n K)
    rw [Matrix.blockDiagonal_one] at this
    exact this

theorem det_dupHom {E K A n : Type} [Field E] [Field K] [Algebra E K] [Ring A] [Algebra E A]
    [Fintype n] [DecidableEq n] (d : ℕ) (f : A →ₐ[E] Matrix n n K) (x : A) :
    (dupHom d f x).det = (f x).det ^ d := by
  change (Matrix.blockDiagonal (fun _ : Fin d => f x)).det = _
  simp [Matrix.det_blockDiagonal]

theorem isIntegral_det' {K n : Type} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]
    {M : Matrix n n K} (hM : IsIntegral ℤ M) : IsIntegral ℤ M.det := by
  rw [Matrix.det_eq_prod_roots_charpoly]
  exact IsIntegral.multiset_prod fun μ hμ =>
    Matrix.isIntegral_of_isRoot_charpoly hM (Polynomial.isRoot_of_mem_roots hμ)

/-- An isometry of a nondegenerate sesquilinear form has determinant of norm one. -/
theorem det_mul_conj {E V : Type} [Field E] [AddCommGroup V] [Module E V] [Module.Finite E V]
    (τ : E →+* E) (β : V →ₛₗ[τ] V →ₗ[E] E) (hβ : ∀ y, (∀ x, β x y = 0) → y = 0)
    (f : Module.End E V) (hf : ∀ x y, β (f x) (f y) = β x y) :
    LinearMap.det f * τ (LinearMap.det f) = 1 := by
  let b := Module.finBasis E V
  let H : Matrix _ _ E := Matrix.of fun i j => β (b i) (b j)
  let M := LinearMap.toMatrix b b f
  have hr : ∀ x (v : _ → E), β x (∑ j, v j • b j) = ∑ j, β x (b j) * v j := fun x v => by
    simp [mul_comm]
  have hl : ∀ y (v : _ → E), β (∑ j, v j • b j) y = ∑ j, τ (v j) * β (b j) y := fun y v => by
    simp
  have hH : H.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have : ∑ j, v j • b j = 0 := hβ _ fun x => by
      rw [← b.sum_repr x, hl]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hr, show ∑ j, β (b i) (b j) * v j = 0 from congrFun h i, mul_zero]
    exact hv (funext fun i => Fintype.linearIndependent_iff.1 b.linearIndependent v this i)
  have hM : ∀ j, f (b j) = ∑ k, M k j • b k := fun j => by
    simp [M, LinearMap.toMatrix_apply]
  have key : (M.map τ)ᵀ * H * M = H := by
    ext i j
    have := hf (b i) (b j)
    rw [hM, hM, hr] at this
    simp only [hl] at this
    rw [show H i j = β (b i) (b j) from rfl, ← this]
    simp only [Matrix.mul_apply]
    rfl
  have := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show (M.map τ).det = τ M.det from (τ.map_det M).symm] at this
  rw [← LinearMap.det_toMatrix b f]
  apply mul_right_cancel₀ hH
  rw [one_mul]
  conv_rhs => rw [← this]
  ring

/-! ### Matrices over `D` -/

variable {E D : Type} [Field E] [DivisionRing D] [Algebra E D] {d m : ℕ}

/-- `toEnd` as an algebra homomorphism to the `E`-linear endomorphisms. -/
def toEndE : Mat D m →ₐ[E] Module.End E (Vec D m) where
  toFun A := (toEnd A).restrictScalars E
  map_one' := LinearMap.ext fun x => Matrix.one_mulVec x
  map_mul' A B := LinearMap.ext fun x => (Matrix.mulVec_mulVec x A B).symm
  map_zero' := LinearMap.ext fun x => Matrix.zero_mulVec x
  map_add' A B := LinearMap.ext fun x => Matrix.add_mulVec A B x
  commutes' c := LinearMap.ext fun x => funext fun i => by
    simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal, Algebra.smul_def]

/-- The determinant over the centre. -/
def detE : Mat D m →* E := LinearMap.det.comp (toEndE (E := E)).toMonoidHom

theorem detE_apply (A : Mat D m) : detE (E := E) A = LinearMap.det (toEndE (E := E) A) := rfl

theorem detE_eq [Algebra.IsCentral E D] (hd : 1 ≤ d) (hD : finrank E D = d ^ 2)
    (φ : Splitting E D d m) (A : Mat D m) :
    algebraMap E (AlgebraicClosure E) (detE A) = (φ A).det ^ d := by
  have : Module.Finite E D := Module.finite_of_finrank_pos (by rw [hD]; positivity)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (Vec D 0) := inferInstance
    rw [detE_apply, LinearMap.det_eq_one_of_subsingleton]
    simp [Matrix.det_isEmpty]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin (m * d)) := ⟨⟨0, Nat.mul_pos hm hd⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let b : Basis (Fin (m * d) × Fin d) E (Vec D m) :=
    (Module.finBasis E (Vec D m)).reindex (Fintype.equivOfCardEq (by
      simp [Module.finrank_pi_fintype, hD]; ring))
  let f : Mat D m →ₐ[E] Matrix (Fin (m * d) × Fin d) (Fin (m * d) × Fin d) (AlgebraicClosure E) :=
    (Algebra.ofId E _).mapMatrix.comp ((LinearMap.toMatrixAlgEquiv b)
    |>.toAlgHom.comp toEndE)
  rw [← det_dupHom, ← det_eq_of_algHom f, detE_apply, ← LinearMap.det_toMatrix b]
  exact (algebraMap E (AlgebraicClosure E)).map_det _

end

end ReductionTheory
