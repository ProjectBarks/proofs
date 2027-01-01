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

public import Mathlib

@[expose] public section

section
/-!
# Elementary operators on `L²` spaces
-/

set_option linter.unusedSectionVars false

namespace GapLabelling.Oper

open MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-- Complex `L²`. -/
abbrev L2C {α : Type*} [MeasurableSpace α] (ν : Measure α) : Type _ := Lp ℂ 2 ν

section General

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {c : α → ℂ} {C : ℝ}

theorem mul_memLp (hc : AEStronglyMeasurable c ν) (hC : ∀ a, ‖c a‖ ≤ C) (ξ : Lp ℂ 2 ν) :
    MemLp (fun a => c a * ξ a) 2 ν :=
  (Lp.memLp ξ).of_le_mul (c := C) (hc.mul (Lp.aestronglyMeasurable ξ))
    (Filter.Eventually.of_forall fun a => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC a) (norm_nonneg _))

/-- The product of an `L²` function with a bounded measurable function. -/
def mulLp (hc : AEStronglyMeasurable c ν) (hC : ∀ a, ‖c a‖ ≤ C)
    (ξ : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  (mul_memLp hc hC ξ).toLp _

theorem coeFn_mulLp (hc : AEStronglyMeasurable c ν) (hC : ∀ a, ‖c a‖ ≤ C) (ξ : Lp ℂ 2 ν) :
    (mulLp hc hC ξ : α → ℂ) =ᵐ[ν] fun a => c a * ξ a :=
  MemLp.coeFn_toLp _

/-- Multiplication by a bounded measurable function on `L²`. -/
def mulOp (hc : AEStronglyMeasurable c ν) (hC : ∀ a, ‖c a‖ ≤ C) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := mulLp hc hC
      map_add' := fun ξ η => by
        apply Lp.ext
        filter_upwards [coeFn_mulLp hc hC (ξ + η),
          Lp.coeFn_add (mulLp hc hC ξ) (mulLp hc hC η),
          coeFn_mulLp hc hC ξ, coeFn_mulLp hc hC η, Lp.coeFn_add ξ η] with a h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun r ξ => by
        apply Lp.ext
        filter_upwards [coeFn_mulLp hc hC (r • ξ), Lp.coeFn_smul r (mulLp hc hC ξ),
          coeFn_mulLp hc hC ξ, Lp.coeFn_smul r ξ] with a h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] } C
    fun ξ => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [coeFn_mulLp hc hC ξ] with a h
      change ‖mulLp hc hC ξ a‖ ≤ _
      rw [h, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC a) (norm_nonneg _))

theorem coeFn_mulOp (hc : AEStronglyMeasurable c ν) (hC : ∀ a, ‖c a‖ ≤ C) (ξ : Lp ℂ 2 ν) :
    (mulOp hc hC ξ : α → ℂ) =ᵐ[ν] fun a => c a * ξ a :=
  coeFn_mulLp hc hC ξ

theorem norm_mulOp_le (hc : AEStronglyMeasurable c ν) (hC : ∀ a, ‖c a‖ ≤ C) (h0 : 0 ≤ C) :
    ‖mulOp hc hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ h0 _

/-- `T` acts by multiplication with `c`. -/
def ActsMul (c : α → ℂ) (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : Prop :=
  ∀ ξ : Lp ℂ 2 ν, (T ξ : α → ℂ) =ᵐ[ν] fun a => c a * ξ a

/-- `T` acts by composition with `φ`. -/
def ActsComp (φ : α → α) (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : Prop :=
  ∀ ξ : Lp ℂ 2 ν, (T ξ : α → ℂ) =ᵐ[ν] fun a => ξ (φ a)

theorem inner_congr_left {ξ : Lp ℂ 2 ν} {F : α → ℂ} (h : (ξ : α → ℂ) =ᵐ[ν] F) (η : Lp ℂ 2 ν) :
    ⟪ξ, η⟫_ℂ = ∫ a, conj (F a) * η a ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with a ha
  rw [ha]; simp [mul_comm]

theorem inner_congr_right (ξ : Lp ℂ 2 ν) {η : Lp ℂ 2 ν} {F : α → ℂ}
    (h : (η : α → ℂ) =ᵐ[ν] F) : ⟪ξ, η⟫_ℂ = ∫ a, conj (ξ a) * F a ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with a ha
  rw [ha]; simp [mul_comm]

theorem star_eq_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S T : E →L[ℂ] E} (h : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, T y⟫_ℂ) : star T = S := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact ((ContinuousLinearMap.eq_adjoint_iff S T).2 h).symm

theorem ActsMul.unique {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : ActsMul c S) (hT : ActsMul c T) :
    S = T := by
  ext1 ξ; exact Lp.ext ((hS ξ).trans (hT ξ).symm)

theorem ActsComp.unique {φ : α → α} {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : ActsComp φ S)
    (hT : ActsComp φ T) : S = T := by
  ext1 ξ; exact Lp.ext ((hS ξ).trans (hT ξ).symm)

theorem ActsMul.star {d : α → ℂ} {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : ActsMul c S)
    (hT : ActsMul d T) (hcd : ∀ a, conj (c a) = d a) : star T = S := by
  refine star_eq_of_inner fun x y => ?_
  rw [inner_congr_left (hS x), inner_congr_right x (hT y)]
  congr 1; funext a
  rw [map_mul, hcd]; ring

theorem ActsMul.mul {d : α → ℂ} {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : ActsMul c S)
    (hT : ActsMul d T) : ActsMul (fun a => c a * d a) (S * T) := by
  intro ξ
  filter_upwards [hS (T ξ), hT ξ] with a h1 h2
  change S (T ξ) a = _
  rw [h1, h2, mul_assoc]

theorem ActsMul.congr {d : α → ℂ} {S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : ActsMul c S)
    (h : ∀ a, c a = d a) : ActsMul d S := by
  have : c = d := funext h
  rwa [← this]

/-- Composition with a measure preserving map. -/
def compOp {φ : α → α} (hφ : MeasurePreserving φ ν ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ φ hφ).toContinuousLinearMap

theorem actsComp_compOp {φ : α → α} (hφ : MeasurePreserving φ ν ν) : ActsComp φ (compOp hφ) :=
  fun ξ => Lp.coeFn_compMeasurePreserving ξ hφ

theorem ActsComp.norm_apply {φ : α → α} {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hT : ActsComp φ T)
    (hφ : MeasurePreserving φ ν ν) (ξ : Lp ℂ 2 ν) : ‖T ξ‖ = ‖ξ‖ := by
  rw [hT.unique (actsComp_compOp hφ)]
  exact Lp.norm_compMeasurePreserving ξ hφ

theorem ActsComp.mul {φ ψ : α → α} {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : ActsComp φ S)
    (hT : ActsComp ψ T) (hφ : MeasurePreserving φ ν ν) :
    ActsComp (fun a => ψ (φ a)) (S * T) := by
  intro ξ
  filter_upwards [hS (T ξ), hφ.quasiMeasurePreserving.ae (hT ξ)] with a h1 h2
  change S (T ξ) a = _
  rw [h1, h2]

theorem ActsComp.star {e : α ≃ᵐ α} {S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hS : ActsComp e.symm S)
    (hT : ActsComp e T) (he : MeasurePreserving e ν ν) : star T = S := by
  refine star_eq_of_inner fun x y => ?_
  rw [inner_congr_left (hS x), inner_congr_right x (hT y),
    ← he.integral_comp' (f := e) fun a => conj (x (e.symm a)) * y a]
  simp

/-- The indicator of a measurable set of finite measure, as an `L²` vector. -/
def indVec (s : Set α) (hs : MeasurableSet s) (hfin : ν s ≠ ∞) : Lp ℂ 2 ν :=
  indicatorConstLp 2 hs hfin (1 : ℂ)

theorem coeFn_indVec (s : Set α) (hs : MeasurableSet s) (hfin : ν s ≠ ∞) :
    (indVec s hs hfin : α → ℂ) =ᵐ[ν] s.indicator fun _ => 1 :=
  indicatorConstLp_coeFn

theorem inner_indVec_left {s : Set α} (hs : MeasurableSet s) (hfin : ν s ≠ ∞) (η : Lp ℂ 2 ν) :
    ⟪indVec s hs hfin, η⟫_ℂ = ∫ a in s, η a ∂ν := by
  rw [inner_congr_left (coeFn_indVec s hs hfin), ← integral_indicator hs]
  congr 1; funext a
  by_cases ha : a ∈ s <;> simp [ha]

end General

/-! ### Products with counting measure -/

section Count

variable {Y Γ : Type*} [MeasurableSpace Y] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [Countable Γ] {μ : Measure Y} [SFinite μ]

/-- The slice `Y × {g}`. -/
def slice (g : Γ) : Set (Y × Γ) := Set.univ ×ˢ {g}

@[simp] theorem mem_slice {g : Γ} {q : Y × Γ} : q ∈ slice g ↔ q.2 = g := by
  simp [slice]

theorem measurableSet_slice (g : Γ) : MeasurableSet (slice (Y := Y) g) :=
  MeasurableSet.univ.prod (measurableSet_singleton g)

theorem restrict_prod_count (s : Set Y) (g : Γ) :
    (μ.prod (Measure.count : Measure Γ)).restrict (s ×ˢ {g}) =
      (μ.restrict s).map fun x => (x, g) := by
  rw [← Measure.prod_restrict, Measure.restrict_singleton, Measure.count_singleton, one_smul,
    Measure.prod_dirac]

theorem embedding_mk (g : Γ) : MeasurableEmbedding (fun x : Y => ((x, g) : Y × Γ)) :=
  MeasurableEmbedding.prodMk_right MeasurableEmbedding.id g

theorem measurePreserving_mk (s : Set Y) (g : Γ) :
    MeasurePreserving (fun x : Y => (x, g)) (μ.restrict s)
      ((μ.prod (Measure.count : Measure Γ)).restrict (s ×ˢ {g})) :=
  ⟨(embedding_mk g).measurable, (restrict_prod_count s g).symm⟩

theorem ae_slice {p : Y × Γ → Prop} (h : ∀ᵐ q ∂μ.prod (Measure.count : Measure Γ), p q)
    (g : Γ) : ∀ᵐ x ∂μ, p (x, g) := by
  have := (measurePreserving_mk (μ := μ) Set.univ g).quasiMeasurePreserving.ae
    (ae_restrict_of_ae h)
  rwa [Measure.restrict_univ] at this

theorem ae_of_ae_slice {p : Y × Γ → Prop} (h : ∀ g, ∀ᵐ x ∂μ, p (x, g)) :
    ∀ᵐ q ∂μ.prod (Measure.count : Measure Γ), p q := by
  have h' : ∀ᵐ x ∂μ, ∀ g, p (x, g) := ae_all_iff.2 h
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := (Measure.count : Measure Γ))).ae h'] with q hq using hq q.2

theorem setIntegral_prod_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set Y) (g : Γ) (F : Y × Γ → E) :
    ∫ q in s ×ˢ {g}, F q ∂μ.prod (Measure.count : Measure Γ) = ∫ x in s, F (x, g) ∂μ :=
  ((measurePreserving_mk s g).integral_comp (embedding_mk g) F).symm

theorem integrableOn_prod_count {E : Type*} [NormedAddCommGroup E]
    (s : Set Y) (g : Γ) (F : Y × Γ → E) :
    IntegrableOn F (s ×ˢ {g}) (μ.prod (Measure.count : Measure Γ)) ↔
      IntegrableOn (fun x => F (x, g)) s μ :=
  ((measurePreserving_mk s g).integrable_comp_emb (embedding_mk g)).symm

theorem measurePreserving_count_equiv (e : Γ ≃ Γ) :
    MeasurePreserving e Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, Measure.count_apply hs,
    Measure.count_apply ((measurable_of_countable e) hs)]
  rw [Set.encard_preimage_of_bijective e.bijective s]

end Count

end

end GapLabelling.Oper
end
