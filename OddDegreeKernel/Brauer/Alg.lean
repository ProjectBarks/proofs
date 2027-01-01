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

public import OddDegreeKernel.Brauer.Coc
public import OddDegreeKernel.Orders.Basic
public import TauCeti.Algebra.BrauerGroup.Splitting
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.Algebra.CrossedProduct.Splitting.Class
public import TauCeti.Algebra.CrossedProduct.Injectivity
public import TauCeti.Algebra.CrossedProduct.BaseChange.Algebra
public import TauCeti.Algebra.CentralSimple.FiniteGalois
import all OddDegreeKernel.Brauer.Coc
import all OddDegreeKernel.Orders.Basic
import all TauCeti.Algebra.BrauerGroup.BaseChange
import all TauCeti.Algebra.BrauerGroup.Basic
import all TauCeti.Algebra.BrauerGroup.Centralizer
import all TauCeti.Algebra.BrauerGroup.Group
import all TauCeti.Algebra.BrauerGroup.Splitting
import all TauCeti.Algebra.BrauerGroup.Trivial
import all TauCeti.Algebra.CentralSimple.BaseChange
import all TauCeti.Algebra.CentralSimple.End
import all TauCeti.Algebra.CentralSimple.FiniteGalois
import all TauCeti.Algebra.CentralSimple.FiniteSeparable
import all TauCeti.Algebra.CentralSimple.Opposite
import all TauCeti.Algebra.CentralSimple.SplittingDescent
import all TauCeti.Algebra.CrossedProduct.BaseChange.Algebra
import all TauCeti.Algebra.CrossedProduct.BrauerClass
import all TauCeti.Algebra.CrossedProduct.CentralSimple
import all TauCeti.Algebra.CrossedProduct.Congr
import all TauCeti.Algebra.CrossedProduct.Injectivity
import all TauCeti.Algebra.CrossedProduct.Restriction
import all TauCeti.Algebra.CrossedProduct.RingCongr
import all TauCeti.Algebra.CrossedProduct.Splitting.Class
import all TauCeti.Algebra.CrossedProduct.TensorProduct
import all TauCeti.LinearAlgebra.Matrix.TensorProduct
import all TauCeti.RingTheory.Length
import all TauCeti.RingTheory.Semisimple.MatrixDivisionRing

/-!  # The cocycle of a central division algebra -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.EM

open TauCeti TensorProduct Polynomial

noncomputable section

/-! ## Generic facts -/

section Gen

variable {n : ℕ} [NeZero n]

variable {K A E L : Type} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A]

theorem split_of_triv [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Field L] [Algebra K L] [Algebra L E] [IsScalarTower K L E]
    (Φ : E ⊗[K] A ≃ₐ[E] Mt n E)
    (h : (1 : TwoCocycle L E).Cohomologous ((cocycleOfSplitting Φ).restrict L)) :
    TauCeti.Algebra.IsSplittingField K A L := by
  have := FiniteDimensional.right K L E
  have := IsGalois.tower_top_of_isGalois K L E
  rw [← BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField, MonoidHom.mem_ker,
    ← BrauerGroup.crossedProductClass_cocycleOfSplitting Φ,
    BrauerGroup.baseChange_crossedProductClass]
  exact BrauerGroup.crossedProductClass_eq_one_iff.2 h

theorem split_self_of_triv [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (Φ : E ⊗[K] A ≃ₐ[E] Mt n E)
    (h : (1 : TwoCocycle K E).Cohomologous (cocycleOfSplitting Φ)) :
    TauCeti.Algebra.IsSplittingField K A K := by
  rw [← BrauerGroup.mk_eq_one_iff_isSplittingField,
    ← BrauerGroup.crossedProductClass_cocycleOfSplitting Φ]
  exact BrauerGroup.crossedProductClass_eq_one_iff.2 h

theorem split_up {M : Type} [Field L] [Algebra K L] [Field M] [Algebra K M] (ι : L →ₐ[K] M)
    (h : TauCeti.Algebra.IsSplittingField K A L) : TauCeti.Algebra.IsSplittingField K A M :=
  let _ : Algebra L M := ι.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algHom ι
  TauCeti.Algebra.IsSplittingField.of_isScalarTower K A L h M

variable (K A) in
/-- A finite Galois splitting field containing a given finite separable extension. -/
theorem exists_galois [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ E : IntermediateField K (SeparableClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      TauCeti.Algebra.IsSplittingField K A E ∧ Nonempty (L →ₐ[K] E) := by
  obtain ⟨E₀, _, _, h₀⟩ := TauCeti.Algebra.exists_finiteGalois_splittingField K A
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have : FiniteDimensional K σ.fieldRange := σ.toLinearMap.finiteDimensional_range
  let E := E₀ ⊔ IntermediateField.normalClosure K σ.fieldRange (SeparableClosure K)
  have : IsGalois K E := IsGalois.mk
  have hL : σ.fieldRange ≤ E := σ.fieldRange.le_normalClosure.trans le_sup_right
  exact ⟨E, inferInstance, inferInstance,
    split_up (IntermediateField.inclusion (le_sup_left : E₀ ≤ E)) h₀,
    ⟨(IntermediateField.inclusion hL).comp σ.equivFieldRange.toAlgHom⟩⟩

end Gen

/-! ## Division algebras -/

variable {n : ℕ} [NeZero n] {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

theorem nonempty_mat (hD : Module.finrank K D = n ^ 2) {L : Type} [Field L] [Algebra K L]
    (h : TauCeti.Algebra.IsSplittingField K D L) : Nonempty (L ⊗[K] D ≃ₐ[L] Mt n L) := by
  have := h.nonempty_algEquiv_matrix_deg
  rwa [TauCeti.Algebra.deg_eq_of_finrank_eq_sq hD] at this

/-- Postcompose with an algebra homomorphism. -/
def push {L M : Type} [Field L] [Algebra K L] [Field M] [Algebra K M] (f : L →ₐ[K] M)
    (φ : D →ₐ[K] Mt n L) : D →ₐ[K] Mt n M := f.mapMatrix.comp φ

theorem exists_scalar (hD : Module.finrank K D = n ^ 2) {M : Type} [Field M] [Algebra K M]
    (ψ : D →ₐ[K] Mt n M) (z : Mt n M) (hz : ∀ a, ψ a * z = z * ψ a) : ∃ s : M, z = s • 1 := by
  have key : ∀ t : M ⊗[K] D, Ord.extendHom ψ t * z = z * Ord.extendHom ψ t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul k a => rw [Ord.extendHom_tmul, smul_mul_assoc, mul_smul_comm, hz]
    | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  obtain ⟨s, hs⟩ := Matrix.mem_range_scalar_of_commute_single (M := z) fun i j _ ↦ by
    obtain ⟨t, ht⟩ := (Ord.extendHom_bijective hD ψ).2 (Matrix.single i j 1)
    rw [← ht]; exact key t
  exact ⟨s, by rw [← hs, smul_one_eq]⟩

theorem dies (hD : Module.finrank K D = n ^ 2) {E F : Type} [Field E] [Algebra K E] [Field F]
    [Algebra K F] (Φ : E ⊗[K] D ≃ₐ[E] Mt n E) (ψ : D →ₐ[K] Mt n F) :
    Dies (cocycleOfSplitting Φ) F := by
  intro M _ _ _ _ ι r hr
  let φ' := push ι (Ord.restrictHom Φ)
  let ψ' := push (IsScalarTower.toAlgHom K F M) ψ
  obtain ⟨u, hu⟩ := Ord.exists_conj ψ' φ'
  refine dies_of Φ (ι : E →+* M) r hr ψ u u.isUnit (fun a ↦ ?_) fun w hw ↦ ?_
  · change φ' a * u = u * ψ' a
    rw [hu, Units.inv_mul_cancel_right]
  · obtain ⟨s, hs⟩ := exists_scalar hD ψ' (((u⁻¹ : (Mt n M)ˣ) : Mt n M) * w) fun a ↦ by
      have h1 : φ' a * w = w * ψ' a := hw a
      rw [hu] at h1
      rw [mul_assoc, ← h1]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    exact ⟨s, by rw [← mul_one (u : Mt n M), ← mul_smul_comm, ← hs, Units.mul_inv_cancel_left]⟩

/-- If the base change of the cocycle of `Φ` to `M/F` dies, then `F` splits `D`. -/
theorem split_of_bc (hD : Module.finrank K D = n ^ 2) {E F M : Type} [Field E] [Algebra K E]
    [Field F] [Algebra K F] [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    [Algebra K M] [IsScalarTower K F M] (Φ : E ⊗[K] D ≃ₐ[E] Mt n E) (ι : E →ₐ[K] M)
    (r : (M ≃ₐ[F] M) →* (E ≃ₐ[K] E)) (hr : ∀ σ x, ι (r σ x) = σ (ι x)) (c : TwoCocycle F M)
    (hc : ∀ σ τ, (c.toFun σ τ : M) = ι ((cocycleOfSplitting Φ).toFun (r σ) (r τ)))
    (h : (1 : TwoCocycle F M).Cohomologous c) : TauCeti.Algebra.IsSplittingField K D F := by
  let Ψ : M ⊗[F] (F ⊗[K] D) ≃ₐ[M] Mt n M :=
    (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv K F D M).trans
      (Ord.extendEquiv hD (push ι (Ord.restrictHom Φ)))
  have hΨ : ∀ (x : F) (a : D), Ψ (1 ⊗ₜ (x ⊗ₜ a)) = algebraMap F M x • (Φ (1 ⊗ₜ a)).map ι := by
    intro x a
    simp only [Ψ, AlgEquiv.trans_apply,
      TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_tmul, Ord.extendEquiv_tmul,
      Algebra.smul_def x, mul_one]
    rfl
  refine (TauCeti.Algebra.isSplittingField_baseChange_self_iff K D F).1
    (split_self_of_triv Ψ (h.trans (coh_of_conj Φ (ι : E →+* M) r hr c hc Ψ fun σ b ↦ ?_)))
  induction b using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [tmul_add, map_add, Matrix.map_add _ (map_add σ), mul_add, add_mul, hx, hy]
  | tmul x a =>
    have e1 : ((algebraMap F M x • (Φ (1 ⊗ₜ a)).map ι).map σ) =
        algebraMap F M x • ((Φ (1 ⊗ₜ a)).map ι).map σ := by
      rw [show ∀ (y : M) (m : Mt n M), (y • m).map σ = σ y • m.map σ from
        map_smul' (σ : M →+* M), σ.commutes]
    have e2 : ((Φ (1 ⊗ₜ a)).map ι).map σ = ((Φ (1 ⊗ₜ a)).map (r σ)).map ι := by
      ext i j; exact (hr σ _).symm
    change ((cj Φ (r σ)).map ι) * _ = _ * (cj Φ (r σ)).map ι
    rw [hΨ, e1, e2, mul_smul_comm, smul_mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, cj_mul]

/-- A root of `p` in a splitting field of degree `n` gives a root in `D`. -/
theorem exists_root (hD : Module.finrank K D = n ^ 2) {L : Type} [Field L] [Algebra K L]
    (hL : Module.finrank K L = n) (ψ : D →ₐ[K] Mt n L) {p : K[X]} {θ : L}
    (hθ : aeval θ p = 0) : ∃ x : D, aeval x p = 0 := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hL ▸ Nat.pos_of_ne_zero (NeZero.ne n))
  let e : Fin n → L := Pi.single 0 1
  let ev : D →ₗ[K] (Fin n → L) :=
    { toFun := fun x ↦ (ψ x).mulVec e
      map_add' := fun x y ↦ by rw [map_add, Matrix.add_mulVec]
      map_smul' := fun q x ↦ by
        rw [map_smul, ← algebraMap_smul L q (ψ x), Matrix.smul_mulVec, algebraMap_smul]; rfl

 }
  have hev : ∀ x, ev x = (ψ x).mulVec e := fun _ ↦ rfl
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h0
    have : (ψ (x⁻¹ * x)).mulVec e = 0 := by
      rw [map_mul, ← Matrix.mulVec_mulVec, ← hev, hx, Matrix.mulVec_zero]
    rw [inv_mul_cancel₀ h0, map_one, Matrix.one_mulVec] at this
    simpa [e] using congrFun this 0
  have hsurj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hD, Module.finrank_pi_fintype]; simp [hL, sq])).1 hinj
  obtain ⟨y, hy⟩ := hsurj (θ • e)
  have hpow : ∀ n : ℕ, ev (y ^ n) = θ ^ n • e := by
    intro n
    induction n with
    | zero => rw [hev, pow_zero, pow_zero, map_one, Matrix.one_mulVec, one_smul]
    | succ n ih =>
      rw [pow_succ', hev, map_mul, ← Matrix.mulVec_mulVec, ← hev, ih, Matrix.mulVec_smul, ← hev,
        hy, smul_smul, ← pow_succ]
  have hall : ∀ q : K[X], ev (aeval y q) = aeval θ q • e := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_smul]
    | monomial n a => rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, map_smul, hpow,
        ← Algebra.smul_def, smul_assoc]
  exact ⟨y, hinj (by rw [hall, hθ, zero_smul, map_zero])⟩

end

end LayerPart.EM
