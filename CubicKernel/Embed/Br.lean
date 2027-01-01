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
import all TauCeti.Algebra.CrossedProduct.Basic
import all TauCeti.Algebra.CrossedProduct.Cohomologous
import all TauCeti.Algebra.CrossedProduct.Cohomology
import all TauCeti.Algebra.CrossedProduct.Restriction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.Galois.Quotient
import all TauCeti.FieldTheory.Galois.Restriction
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.GaloisCohomology.Inflation
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import all TauCeti.RepresentationTheory.Continuous.TopRep.RestrictScalars
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CochainComparison
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CocycleComparison
import all TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Homogeneous
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import all TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import all TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import CubicKernel.Base
public import CubicKernel.Embed.Coc

@[expose] public section

/-! # Brauer classes of cocycles and their base change -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.EM

open TauCeti TauCeti.ClassFieldTheory groupCohomology NumberField IsDedekindDomain
open scoped AdicCompletionExtension

noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

/-- The Brauer class of a cocycle. -/
def br (c : TwoCocycle K E) : Br K := relBrInfl K E IsSepClosed.lift c.cohomologyClass

theorem br_eq_zero_iff (c : TwoCocycle K E) : br c = 0 ↔ (1 : TwoCocycle K E).Cohomologous c := by
  rw [br, map_eq_zero_iff _ (relBrInfl_injective K E _), cls_eq_zero_iff]

theorem br_cube (c : TwoCocycle K E) (h : (1 : TwoCocycle K E).Cohomologous (c ^ 3)) :
    3 • br c = 0 := by
  rw [br, ← map_nsmul, ← cls_cube, (cls_eq_zero_iff _).2 h, map_zero]

section BC

variable (F M : Type) [Field F] [Algebra K F] [Field M] [Algebra F M] [FiniteDimensional F M]
  [IsGalois F M] [Algebra K M] [IsScalarTower K F M] [Algebra E M] [IsScalarTower K E M]

variable (K E) in
/-- Restriction of automorphisms. -/
def res : (M ≃ₐ[F] M) →* (E ≃ₐ[K] E) :=
  (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K)

theorem res_comm (σ : M ≃ₐ[F] M) (x : E) :
    algebraMap E M (res K E F M σ x) = σ (algebraMap E M x) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) E x

/-- The base change of a cocycle. -/
def bc (c : TwoCocycle K E) : TwoCocycle F M :=
  c.comap (res K E F M) (algebraMap E M) (res_comm F M)

theorem bc_apply (c : TwoCocycle K E) (σ τ : M ≃ₐ[F] M) :
    ((bc F M c).toFun σ τ : M) = algebraMap E M (c.toFun (res K E F M σ) (res K E F M τ)) := by exact rfl

theorem baseChange_br (c : TwoCocycle K E) :
    brBaseChange K F (br c) = relBrInfl F M IsSepClosed.lift (bc F M c).cohomologyClass := by
  rw [br, brBaseChange_relBrInfl K F E M _ IsSepClosed.lift, TwoCocycle.cohomologyClass_def,
    TwoCocycle.cohomologyClass_def, H2π_comp_map_apply]
  congr 2

theorem baseChange_br_eq_zero_iff (c : TwoCocycle K E) :
    brBaseChange K F (br c) = 0 ↔ (1 : TwoCocycle F M).Cohomologous (bc F M c) := by
  rw [baseChange_br F M, map_eq_zero_iff _ (relBrInfl_injective F M _), cls_eq_zero_iff]

include M in
theorem baseChange_br_of_dies (c : TwoCocycle K E) (h : Dies c F) :
    brBaseChange K F (br c) = 0 := by
  obtain ⟨b, hb, h⟩ := h M (algebraMap E M) (res K E F M) (res_comm F M)
  exact (baseChange_br_eq_zero_iff F M c).2 (triv_of _ b hb h)

end BC

theorem restrict_triv (L : Type) [Field L] [Algebra K L] [Algebra L E] [IsScalarTower K L E]
    (c : TwoCocycle K E) (h : brBaseChange K L (br c) = 0) :
    (1 : TwoCocycle L E).Cohomologous (c.restrict L) := by
  have := FiniteDimensional.right K L E
  have := IsGalois.tower_top_of_isGalois K L E
  have hr : ∀ σ, res K E L E σ = σ.restrictScalars K := fun σ ↦
    AlgEquiv.ext fun x ↦ res_comm L E σ x
  have : bc L E c = c.restrict L := TwoCocycle.ext (funext₂ fun σ τ ↦ Units.ext (by
    rw [bc_apply, hr, hr]; rfl))
  exact this ▸ (baseChange_br_eq_zero_iff L E c).1 h

theorem baseChange_br_loc [NumberField K] [NumberField E] (c : TwoCocycle K E)
    (v : HeightOneSpectrum (𝓞 K)) (h : Dies c (v.adicCompletion K)) :
    brBaseChange K (v.adicCompletion K) (br c) = 0 := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 E) v
  exact baseChange_br_of_dies _ (w.adicCompletion E) c h

end

end CubicKernel.Layers.EM
