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

-- These proofs unfold definitions of the Tau Ceti library that are not exposed.
import all TauCeti.Algebra.CrossedProduct.Cohomologous
import all TauCeti.Algebra.CrossedProduct.Cohomology
import all TauCeti.Algebra.CrossedProduct.Splitting.Basic
public import CubicKernel.Base

@[expose] public section

/-! # Cocycles of splittings into `3 × 3` matrices -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.EM

open TauCeti TensorProduct groupCohomology

noncomputable section

/-- `3 × 3` matrices. -/
abbrev Mat (R : Type) : Type := Matrix (Fin 3) (Fin 3) R

theorem smul_one_eq {R : Type} [CommRing R] (r : R) :
    Matrix.scalar (Fin 3) r = r • (1 : Mat R) := by
  rw [Matrix.smul_one_eq_diagonal]; rfl

theorem smul_inj {R : Type} [CommRing R] {u : Mat R} (hu : IsUnit u) {r s : R}
    (h : r • u = s • u) : r = s := by
  obtain ⟨u, rfl⟩ := hu
  have h2 := congrArg (· * ((u⁻¹ : (Mat R)ˣ) : Mat R)) h
  simp only [smul_mul_assoc, Units.mul_inv] at h2
  simpa using congrFun (congrFun h2 0) 0

theorem map_smul' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) (m : Mat R) :
    (r • m).map f = f r • m.map f := by
  ext i j; simp

theorem det_ne {R : Type} [Field R] {u : Mat R} (hu : IsUnit u) : u.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det u).1 hu).ne_zero

theorem isUnit_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {u : Mat R}
    (hu : IsUnit u) : IsUnit (u.map f) := hu.map f.mapMatrix

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem cls_one : (1 : TwoCocycle K E).cohomologyClass = 0 := by
  rw [TwoCocycle.cohomologyClass_def,
    show (1 : TwoCocycle K E).toCocycles₂ = 0 from cocycles₂_ext fun _ _ ↦ rfl, map_zero]

theorem cls_cube (c : TwoCocycle K E) : (c ^ 3).cohomologyClass = 3 • c.cohomologyClass := by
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
def Dies (c : TwoCocycle K E) (F : Type) [Field F] : Prop :=
  ∀ (M : Type) [Field M] [Algebra F M] (ι : E →+* M) (r : (M ≃ₐ[F] M) →* (E ≃ₐ[K] E)),
    (∀ σ x, ι (r σ x) = σ (ι x)) →
    ∃ b : (M ≃ₐ[F] M) → M, (∀ σ, b σ ≠ 0) ∧
      ∀ σ τ, ι (c.toFun (r σ) (r τ)) * (σ (b τ) * b σ) = b (σ * τ)

variable {A : Type} [Ring A] [Algebra K A] (Φ : E ⊗[K] A ≃ₐ[E] Mat E)

/-- The conjugator of `σ`. -/
def cj (σ : E ≃ₐ[K] E) : Mat E := (splittingConjugator Φ σ : Mat E)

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

/-- The cube of the cocycle of a splitting into `3 × 3` matrices is a coboundary. -/
theorem cube_triv : (1 : TwoCocycle K E).Cohomologous (cocycleOfSplitting Φ ^ 3) := by
  refine triv_of _ (fun σ ↦ (cj Φ σ).det) (fun σ ↦ det_ne (cj_unit Φ σ)) fun σ τ ↦ ?_
  have h := congrArg Matrix.det (cj_coc Φ σ τ)
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at h
  have hd : σ (cj Φ τ).det = ((cj Φ τ).map σ).det := (σ : E →+* E).map_det _
  rw [hd, mul_comm ((cj Φ τ).map σ).det, ← h]
  simp

/-- The cocycle dies over `F` once the splitting is conjugate to one defined over `F`. -/
theorem dies_of {F M : Type} [Field F] [Field M] [Algebra F M] (ι : E →+* M)
    (r : (M ≃ₐ[F] M) →* (E ≃ₐ[K] E)) (hr : ∀ σ x, ι (r σ x) = σ (ι x))
    (ψ : A → Mat F) (u : Mat M) (hu : IsUnit u)
    (hint : ∀ a, (Φ (1 ⊗ₜ a)).map ι * u = u * (ψ a).map (algebraMap F M))
    (huniq : ∀ w : Mat M, (∀ a, (Φ (1 ⊗ₜ a)).map ι * w = w * (ψ a).map (algebraMap F M)) →
      ∃ s : M, w = s • u) :
    ∃ b : (M ≃ₐ[F] M) → M, (∀ σ, b σ ≠ 0) ∧
      ∀ σ τ, ι ((cocycleOfSplitting Φ).toFun (r σ) (r τ)) * (σ (b τ) * b σ) = b (σ * τ) := by
  have hcomm : ∀ (σ : M ≃ₐ[F] M) (m : Mat E), (m.map (r σ)).map ι = (m.map ι).map σ :=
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

end

end CubicKernel.Layers.EM
