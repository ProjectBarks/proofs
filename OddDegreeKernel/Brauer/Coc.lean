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
public import TauCeti.Algebra.CrossedProduct.Splitting.Basic
public import TauCeti.Algebra.CrossedProduct.Cohomology
import all TauCeti.Algebra.Central.Quaternion
import all TauCeti.Algebra.Central.TensorProduct
import all TauCeti.Algebra.CentralSimple.Bimodule
import all TauCeti.Algebra.CentralSimple.SkolemNoether
import all TauCeti.Algebra.CentralSimple.TensorProduct
import all TauCeti.Algebra.CrossedProduct.Basic
import all TauCeti.Algebra.CrossedProduct.Cohomologous
import all TauCeti.Algebra.CrossedProduct.Cohomology
import all TauCeti.Algebra.CrossedProduct.Splitting.Basic
import all TauCeti.Algebra.Quaternion.Basic
import all TauCeti.Algebra.TensorProduct.Module
import all TauCeti.Algebra.TensorProduct.Mul
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import all TauCeti.RingTheory.Semisimple.SimpleArtinian
import all TauCeti.RingTheory.SimpleRing.FiniteDimensional

/-!  # Cocycles of splittings into `n × n` matrices -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.EM

open TauCeti TensorProduct groupCohomology

noncomputable section

variable {n : ℕ} [NeZero n]

/-- `n × n` matrices. -/
abbrev Mt (n : ℕ) (R : Type) : Type := Matrix (Fin n) (Fin n) R

theorem smul_one_eq {R : Type} [CommRing R] (r : R) :
    Matrix.scalar (Fin n) r = r • (1 : Mt n R) := by
  rw [Matrix.smul_one_eq_diagonal]; rfl

theorem smul_inj {R : Type} [CommRing R] {u : Mt n R} (hu : IsUnit u) {r s : R}
    (h : r • u = s • u) : r = s := by
  obtain ⟨u, rfl⟩ := hu
  have h2 := congrArg (· * ((u⁻¹ : (Mt n R)ˣ) : Mt n R)) h
  simp only [smul_mul_assoc, Units.mul_inv] at h2
  simpa using congrFun (congrFun h2 0) 0

theorem map_smul' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) (m : Mt n R) :
    (r • m).map f = f r • m.map f := by
  ext i j; simp

theorem det_ne {R : Type} [Field R] {u : Mt n R} (hu : IsUnit u) : u.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det u).1 hu).ne_zero

theorem isUnit_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {u : Mt n R}
    (hu : IsUnit u) : IsUnit (u.map f) := hu.map f.mapMatrix

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem cls_one : (1 : TwoCocycle K E).cohomologyClass = 0 := by
  rw [TwoCocycle.cohomologyClass_def,
    show (1 : TwoCocycle K E).toCocycles₂ = 0 from cocycles₂_ext fun _ _ ↦ rfl, map_zero]

theorem cls_pow (c : TwoCocycle K E) (m : ℕ) : (c ^ m).cohomologyClass = m • c.cohomologyClass := by
  rw [TwoCocycle.cohomologyClass_def, TwoCocycle.cohomologyClass_def, ← map_nsmul]
  congr 1

theorem cls_eq_zero_iff (c : TwoCocycle K E) :
    c.cohomologyClass = 0 ↔ (1 : TwoCocycle K E).Cohomologous c := by
  rw [← cls_one, eq_comm, TwoCocycle.cohomologyClass_eq_iff]

/-- Coboundary criterion in the form `c(σ, τ) · σ(b τ) · b σ = b(στ)`. -/
theorem triv_of (c : TwoCocycle K E) (b : (E ≃ₐ[K] E) → E) (hb : ∀ σ, b σ ≠ 0)
    (h : ∀ σ τ, (c.toFun σ τ : E) * (σ (b τ) * b σ) = b (σ * τ)) :
    (1 : TwoCocycle K E).Cohomologous c := by
  refine TwoCocycle.cohomologous_iff.2 ⟨fun σ ↦ (Units.mk0 _ (hb σ))⁻¹, fun σ τ ↦ ?_⟩
  simp only [TwoCocycle.toFun_one, Units.val_one, one_mul, inv_inv, Units.val_mk0,
    Units.val_inv_eq_inv_val, map_inv₀, ← h]
  have h1 : σ (b τ) ≠ 0 := (map_ne_zero σ).2 (hb τ)
  have h2 := hb σ
  field_simp

/-- The cocycle `c` dies on every extension `M/F` receiving `E`. -/
def Dies (c : TwoCocycle K E) (F : Type) [Field F] [Algebra K F] : Prop :=
  ∀ (M : Type) [Field M] [Algebra F M] [Algebra K M] [IsScalarTower K F M] (ι : E →ₐ[K] M) (r : (M ≃ₐ[F] M) →* (E ≃ₐ[K] E)),
    (∀ σ x, ι (r σ x) = σ (ι x)) →
    ∃ b : (M ≃ₐ[F] M) → M, (∀ σ, b σ ≠ 0) ∧
      ∀ σ τ, ι (c.toFun (r σ) (r τ)) * (σ (b τ) * b σ) = b (σ * τ)

variable {A : Type} [Ring A] [Algebra K A] (Φ : E ⊗[K] A ≃ₐ[E] Mt n E)

/-- The conjugator of `σ`. -/
def cj (σ : E ≃ₐ[K] E) : Mt n E := (splittingConjugator Φ σ : Mt n E)

theorem cj_unit (σ : E ≃ₐ[K] E) : IsUnit (cj Φ σ) := (splittingConjugator Φ σ).isUnit

theorem cj_mul (σ : E ≃ₐ[K] E) (a : A) :
    cj Φ σ * (Φ (1 ⊗ₜ a)).map σ = Φ (1 ⊗ₜ a) * cj Φ σ := by
  have h := splittingConjugator_mul_mul_inv Φ σ ((Φ (1 ⊗ₜ a)).map σ)
  rw [splittingAut_map, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one, ← Matrix.coe_units_inv] at h
  rw [cj, ← Units.mul_inv_eq_iff_eq_mul, h]; rfl

theorem cj_coc (σ τ : E ≃ₐ[K] E) :
    ((cocycleOfSplitting Φ).toFun σ τ : E) • (cj Φ σ * (cj Φ τ).map σ) = cj Φ (σ * τ) := by
  have h := congrArg Units.val (scalar_cocycleOfSplitting_mul Φ σ τ)
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, smul_one_eq,
    smul_mul_assoc, one_mul] at h
  exact h

/-- The `n`-th power of the cocycle of a splitting into `n × n` matrices is a coboundary. -/
theorem pow_triv : (1 : TwoCocycle K E).Cohomologous (cocycleOfSplitting Φ ^ n) := by
  refine triv_of _ (fun σ ↦ (cj Φ σ).det) (fun σ ↦ det_ne (cj_unit Φ σ)) fun σ τ ↦ ?_
  have h := congrArg Matrix.det (cj_coc Φ σ τ)
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at h
  have hd : σ (cj Φ τ).det = ((cj Φ τ).map σ).det := (σ : E →+* E).map_det _
  rw [hd, mul_comm ((cj Φ τ).map σ).det, ← h]
  simp

/-- The cocycle dies over `F` once the splitting is conjugate to one defined over `F`. -/
theorem dies_of {F M : Type} [Field F] [Field M] [Algebra F M] (ι : E →+* M)
    (r : (M ≃ₐ[F] M) →* (E ≃ₐ[K] E)) (hr : ∀ σ x, ι (r σ x) = σ (ι x))
    (ψ : A → Mt n F) (u : Mt n M) (hu : IsUnit u)
    (hint : ∀ a, (Φ (1 ⊗ₜ a)).map ι * u = u * (ψ a).map (algebraMap F M))
    (huniq : ∀ w : Mt n M, (∀ a, (Φ (1 ⊗ₜ a)).map ι * w = w * (ψ a).map (algebraMap F M)) →
      ∃ s : M, w = s • u) :
    ∃ b : (M ≃ₐ[F] M) → M, (∀ σ, b σ ≠ 0) ∧
      ∀ σ τ, ι ((cocycleOfSplitting Φ).toFun (r σ) (r τ)) * (σ (b τ) * b σ) = b (σ * τ) := by
  have hcomm : ∀ (σ : M ≃ₐ[F] M) (m : Mt n E), (m.map (r σ)).map ι = (m.map ι).map σ :=
    fun σ m ↦ by ext i j; exact hr σ _
  have hfix : ∀ (σ : M ≃ₐ[F] M) a, ((ψ a).map (algebraMap F M)).map σ =
      (ψ a).map (algebraMap F M) := fun σ a ↦ by ext i j; exact σ.commutes _
  have key : ∀ σ : M ≃ₐ[F] M, ∃ s : M, (cj Φ (r σ)).map ι * u.map σ = s • u := fun σ ↦
    huniq _ fun a ↦ by
      rw [← mul_assoc, ← Matrix.map_mul, ← cj_mul, Matrix.map_mul, hcomm, mul_assoc,
        ← Matrix.map_mul, hint, Matrix.map_mul, hfix, mul_assoc]
  choose b hb using key
  refine ⟨b, fun σ h0 ↦ ?_, fun σ τ ↦ ?_⟩
  · have h := (isUnit_map ι (cj_unit Φ (r σ))).mul (isUnit_map (σ : M →+* M) hu)
    change IsUnit ((cj Φ (r σ)).map ι * u.map σ) at h
    rw [hb, h0, zero_smul] at h
    exact not_isUnit_zero h
  · refine smul_inj hu ?_
    rw [← hb, map_mul, ← cj_coc, map_smul', Matrix.map_mul, hcomm,
      show u.map (σ * τ) = (u.map τ).map σ from rfl, mul_smul, smul_mul_assoc, mul_assoc, ← Matrix.map_mul, hb]
    have : (b τ • u).map σ = σ (b τ) • u.map σ := map_smul' (σ : M →+* M) _ _
    rw [this, mul_smul_comm, hb, smul_smul (σ (b τ))]

/-- If the conjugators of `Φ`, pushed to `M`, are conjugators for a splitting `Ψ` over `F`,
then the cocycle of `Ψ` is cohomologous to the base change of that of `Φ`. -/
theorem coh_of_conj {F M B : Type} [Field F] [Field M] [Algebra F M] [Ring B] [Algebra F B]
    (ι : E →+* M) (r : (M ≃ₐ[F] M) →* (E ≃ₐ[K] E)) (hr : ∀ σ x, ι (r σ x) = σ (ι x))
    (c : TwoCocycle F M)
    (hc : ∀ σ τ, (c.toFun σ τ : M) = ι ((cocycleOfSplitting Φ).toFun (r σ) (r τ)))
    (Ψ : M ⊗[F] B ≃ₐ[M] Mt n M)
    (h : ∀ σ (b : B), (cj Φ (r σ)).map ι * (Ψ (1 ⊗ₜ b)).map σ = Ψ (1 ⊗ₜ b) * (cj Φ (r σ)).map ι) :
    c.Cohomologous (cocycleOfSplitting Ψ) := by
  let g : (M ≃ₐ[F] M) → GL (Fin n) M := fun σ ↦
    Matrix.GeneralLinearGroup.map ι (splittingConjugator Φ (r σ))
  have hg0 : ∀ σ, (g σ : Mt n M) = (cj Φ (r σ)).map ι := fun _ ↦ rfl
  have hcomm : ∀ (σ : M ≃ₐ[F] M) (m : Mt n E), (m.map (r σ)).map ι = (m.map ι).map σ :=
    fun σ m ↦ by ext i j; exact hr σ _
  have hg : ∀ σ m, (g σ : Mt n M) * m * ((g σ)⁻¹ : GL (Fin n) M) = splittingAut Ψ σ m := by
    intro σ m
    obtain ⟨m, rfl⟩ := σ.mapMatrix.surjective m
    rw [AlgEquiv.mapMatrix_apply, splittingAut_map, Units.mul_inv_eq_iff_eq_mul, hg0]
    obtain ⟨t, rfl⟩ := Ψ.surjective m
    rw [AlgEquiv.symm_apply_apply]
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Matrix.map_add _ (map_add σ), mul_add, add_mul, hx, hy]
    | tmul x b =>
      have e : ∀ y : M, Ψ (y ⊗ₜ b) = y • Ψ (1 ⊗ₜ b) := fun y ↦ by
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have : ((x • Ψ (1 ⊗ₜ b)).map σ) = σ x • (Ψ (1 ⊗ₜ b)).map σ := map_smul' (σ : M →+* M) _ _
      change _ * (Ψ (x ⊗ₜ b)).map σ = Ψ (σ x ⊗ₜ b) * _
      rw [e x, e (σ x), this, mul_smul_comm, smul_mul_assoc, h]

  have hceq : TwoCocycle.ofConjugators Ψ g hg = c := TwoCocycle.ext (funext₂ fun σ τ ↦
    (TwoCocycle.ofConjugators_toFun_eq_iff Ψ g hg σ τ _).2 (Units.ext (by
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, smul_one_eq,
        smul_mul_assoc, one_mul, hc, hg0]
      change _ • (_ * ((cj Φ (r τ)).map ι).map σ) = _
      rw [map_mul, ← cj_coc, map_smul', Matrix.map_mul, hcomm])))
  rw [← hceq]
  exact TwoCocycle.cohomologous_ofConjugators Ψ g _ hg _

end

end LayerPart.EM
