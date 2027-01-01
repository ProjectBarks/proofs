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

public import GapLabelling.Oper.L2

@[expose] public section

section
/-!
# Isometric embeddings between `L²` spaces induced by partial measure isomorphisms
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

section Generic

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α}
  {ρ : Measure β}

/-- Multiplication by the indicator of `s`. -/
def mask (s : Set β) (hs : MeasurableSet s) : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  mulOp (c := s.indicator fun _ => 1) (C := 1)
    (aestronglyMeasurable_const.indicator hs) fun b => by
      by_cases h : b ∈ s <;> simp [h]

theorem coeFn_mask {s : Set β} (hs : MeasurableSet s) (ξ : Lp ℂ 2 ρ) :
    (mask s hs ξ : β → ℂ) =ᵐ[ρ] s.indicator ξ := by
  filter_upwards [coeFn_mulOp (c := s.indicator fun _ => (1 : ℂ)) (C := 1)
    (aestronglyMeasurable_const.indicator hs) (fun b => by
      by_cases h : b ∈ s <;> simp [h]) ξ] with b hb
  unfold mask; rw [hb]
  by_cases h : b ∈ s <;> simp [h]

theorem actsMul_mask {s : Set β} (hs : MeasurableSet s) :
    ActsMul (s.indicator fun _ => 1) (mask (ρ := ρ) s hs) := coeFn_mulOp _ _

theorem star_mask {s : Set β} (hs : MeasurableSet s) : star (mask (ρ := ρ) s hs) = mask s hs :=
  ActsMul.star (actsMul_mask hs) (actsMul_mask hs) fun b => by
    by_cases h : b ∈ s <;> simp [h]

theorem inner_mask_right {s : Set β} (hs : MeasurableSet s) (ξ η : Lp ℂ 2 ρ) :
    ⟪ξ, mask s hs η⟫_ℂ = ∫ b in s, conj (ξ b) * η b ∂ρ := by
  rw [inner_congr_right ξ (coeFn_mask hs η), ← integral_indicator hs]
  congr 1; funext b
  by_cases h : b ∈ s <;> simp [h]

theorem norm_sq_eq_integral (ξ : Lp ℂ 2 ρ) : ‖ξ‖ ^ 2 = ∫ b, ‖ξ b‖ ^ 2 ∂ρ := by
  have h : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ξ
  rw [← h, L2.inner_def]
  refine (integral_re (L2.integrable_inner (𝕜 := ℂ) ξ ξ)).symm.trans ?_
  congr 1; funext b
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (ξ b)

theorem integrable_norm_sq (ξ : Lp ℂ 2 ρ) : Integrable (fun b => ‖ξ b‖ ^ 2) ρ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ξ)).1 (Lp.memLp ξ)

theorem norm_sq_mask {s : Set β} (hs : MeasurableSet s) (ξ : Lp ℂ 2 ρ) :
    ‖mask s hs ξ‖ ^ 2 = ∫ b in s, ‖ξ b‖ ^ 2 ∂ρ := by
  rw [norm_sq_eq_integral, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mask hs ξ] with b hb
  rw [hb]; by_cases h : b ∈ s <;> simp [h]

/-- Pulling back along `φ : α → β`, which carries `ν` to `ρ` restricted to `s`. -/
def pullOp {φ : α → β} {s : Set β} (hφ : MeasurePreserving φ ν (ρ.restrict s)) :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ φ hφ).toContinuousLinearMap ∘L
    LpToLpRestrictCLM β ℂ ℂ ρ 2 s

theorem coeFn_pullOp {φ : α → β} {s : Set β} (hφ : MeasurePreserving φ ν (ρ.restrict s))
    (ξ : Lp ℂ 2 ρ) : (pullOp hφ ξ : α → ℂ) =ᵐ[ν] fun a => ξ (φ a) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving (LpToLpRestrictCLM β ℂ ℂ ρ 2 s ξ) hφ,
    hφ.quasiMeasurePreserving.ae (LpToLpRestrictCLM_coeFn ℂ s ξ)] with a h1 h2
  exact h1.trans h2

theorem ae_pull {φ : α → β} {s : Set β} (hφ : MeasurePreserving φ ν (ρ.restrict s))
    {p : β → Prop} (h : ∀ᵐ b ∂ρ, p b) : ∀ᵐ a ∂ν, p (φ a) :=
  hφ.quasiMeasurePreserving.ae (ae_restrict_of_ae h)

/-- A measure isomorphism between `(α, ν)` and `s ⊆ β`. -/
structure Piece (ν : Measure α) (ρ : Measure β) where
  /-- The image. -/
  s : Set β
  meas : MeasurableSet s
  /-- The embedding. -/
  up : α → β
  /-- Its inverse on `s`. -/
  down : β → α
  mp_up : MeasurePreserving up ν (ρ.restrict s)
  mp_down : MeasurePreserving down (ρ.restrict s) ν
  down_up : ∀ᵐ a ∂ν, down (up a) = a

namespace Piece

variable (P : Piece ν ρ)

/-- Restriction to the piece. -/
def get : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ν := pullOp P.mp_up

/-- Extension by zero from the piece. -/
def put : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ρ := adjoint P.get

theorem coeFn_get (ξ : Lp ℂ 2 ρ) : (P.get ξ : α → ℂ) =ᵐ[ν] fun a => ξ (P.up a) :=
  coeFn_pullOp _ ξ

theorem inner_get (ξ η : Lp ℂ 2 ρ) : ⟪P.get ξ, P.get η⟫_ℂ = ⟪ξ, mask P.s P.meas η⟫_ℂ := by
  rw [inner_mask_right, ← P.mp_up.map_eq, integral_map P.mp_up.measurable.aemeasurable,
    inner_congr_left (P.coeFn_get ξ)]
  · refine integral_congr_ae ?_
    filter_upwards [P.coeFn_get η] with a ha
    rw [ha]
  · exact ((Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable ξ)).mul (Lp.aestronglyMeasurable η)).mono_measure
      (by rw [P.mp_up.map_eq]; exact Measure.restrict_le_self)

theorem put_get (ξ : Lp ℂ 2 ρ) : P.put (P.get ξ) = mask P.s P.meas ξ :=
  ext_inner_left ℂ fun η => by rw [put, adjoint_inner_right, inner_get]

theorem get_surjective : Function.Surjective P.get := by
  intro η
  have hm : MemLp (P.s.indicator fun b => η (P.down b)) 2 ρ :=
    (memLp_indicator_iff_restrict P.meas.nullMeasurableSet).2
      ((Lp.memLp η).comp_measurePreserving P.mp_down)
  refine ⟨hm.toLp _, Lp.ext ?_⟩
  have hin : ∀ᵐ a ∂ν, P.up a ∈ P.s :=
    P.mp_up.quasiMeasurePreserving.ae (ae_restrict_mem P.meas)
  filter_upwards [P.coeFn_get (hm.toLp _), ae_pull P.mp_up hm.coeFn_toLp, hin, P.down_up]
    with a h1 h2 h3 h4
  rw [h1, h2, Set.indicator_of_mem h3, h4]

@[simp] theorem get_put (η : Lp ℂ 2 ν) : P.get (P.put η) = η := by
  obtain ⟨ξ, rfl⟩ := P.get_surjective η
  rw [put_get]
  refine ext_inner_left ℂ fun ζ => ?_
  obtain ⟨ζ, rfl⟩ := P.get_surjective ζ
  rw [inner_get, inner_get]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_mask P.meas (mask P.s P.meas ξ), coeFn_mask P.meas ξ] with b h1 h2
  rw [h1]; by_cases h : b ∈ P.s <;> simp [h, h2]

theorem inner_put (x y : Lp ℂ 2 ν) : ⟪P.put x, P.put y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [put, adjoint_inner_left, ← put, get_put]

theorem mask_put (x : Lp ℂ 2 ν) : mask P.s P.meas (P.put x) = P.put x := by
  rw [← put_get, get_put]

theorem norm_sq_get (ξ : Lp ℂ 2 ρ) : ‖P.get ξ‖ ^ 2 = ∫ b in P.s, ‖ξ b‖ ^ 2 ∂ρ := by
  rw [← norm_sq_mask P.meas, ← put_get]
  have h1 : (⟪P.put (P.get ξ), P.put (P.get ξ)⟫_ℂ).re = _ :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h2 : (⟪P.get ξ, P.get ξ⟫_ℂ).re = _ := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h1, ← h2, inner_put]

theorem coeFn_put_of_notMem (x : Lp ℂ 2 ν) : ∀ᵐ b ∂ρ, b ∉ P.s → P.put x b = 0 := by
  have := coeFn_mask P.meas (P.put x)
  rw [mask_put] at this
  filter_upwards [this] with b hb hn
  rw [hb, Set.indicator_of_notMem hn]

theorem coeFn_put_up (x : Lp ℂ 2 ν) : ∀ᵐ a ∂ν, P.put x (P.up a) = x a := by
  have := P.coeFn_get (P.put x)
  rw [get_put] at this
  exact this.symm

theorem inner_put_of_disjoint (Q : Piece ν ρ) (h : Disjoint P.s Q.s) (x y : Lp ℂ 2 ν) :
    ⟪P.put x, Q.put y⟫_ℂ = 0 := by
  rw [← Q.mask_put y, inner_mask_right, ← integral_indicator Q.meas]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [P.coeFn_put_of_notMem x] with b hb
  by_cases hq : b ∈ Q.s
  · simp [hq, hb (Set.disjoint_right.1 h hq)]
  · simp [hq]

end Piece

end Generic

/-! ### Maps between products with counting measure -/

section Count

variable {Y Z Γ Δ : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace Γ]
  [MeasurableSpace Δ] [MeasurableSingletonClass Γ] [MeasurableSingletonClass Δ]
  [Countable Γ] [Countable Δ] {μ : Measure Y} {μ' : Measure Z} [SFinite μ] [SFinite μ']

theorem prod_count_apply {A : Set (Y × Γ)} (hA : MeasurableSet A) :
    μ.prod (Measure.count : Measure Γ) A = ∑' g, μ ((fun y => (y, g)) ⁻¹' A) := by
  rw [Measure.prod_apply_symm hA, lintegral_count]

/-- A criterion for a map `Y × Γ → Z × Δ` to carry `μ ⊗ count` onto the restriction of
`μ' ⊗ count` to `s`: it translates the first coordinate by a measure preserving `f` and, for
each fixed first coordinate, maps `Γ` bijectively onto the fibre of `s`. -/
theorem measurePreserving_piece {f : Y → Z} {t : Set Z} (ht : MeasurableSet t)
    (hf : MeasurePreserving f μ (μ'.restrict t)) {k : Y → Γ → Δ}
    (hk : Measurable fun q : Y × Γ => k q.1 q.2) {s : Set (Z × Δ)} (hs : MeasurableSet s)
    (hst : ∀ q ∈ s, q.1 ∈ t) (hinj : ∀ y, Function.Injective (k y))
    (hrange : ∀ᵐ y ∂μ, ∀ d, (f y, d) ∈ s ↔ ∃ g, k y g = d) :
    MeasurePreserving (fun q : Y × Γ => (f q.1, k q.1 q.2)) (μ.prod Measure.count)
      ((μ'.prod Measure.count).restrict s) := by
  have hm : Measurable fun q : Y × Γ => (f q.1, k q.1 q.2) :=
    (hf.measurable.comp measurable_fst).prodMk hk
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply hA, Measure.prod_apply (hm hA),
    Measure.prod_apply (hA.inter hs)]
  have hmeas := measurable_measure_prodMk_left (ν := (Measure.count : Measure Δ))
    (hA.inter hs)
  have e : ∫⁻ z, Measure.count (Prod.mk z ⁻¹' (A ∩ s)) ∂μ' =
      ∫⁻ y, Measure.count (Prod.mk (f y) ⁻¹' (A ∩ s)) ∂μ := by
    rw [hf.lintegral_comp hmeas, ← lintegral_indicator ht]
    congr 1; funext z
    by_cases hz : z ∈ t
    · simp [hz]
    · have : Prod.mk z ⁻¹' (A ∩ s) = ∅ := by
        ext d; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun _ h => hz (hst _ h)
      simp [hz, this]
  rw [e]
  refine lintegral_congr_ae ?_
  filter_upwards [hrange] with y hy
  rw [Measure.count_apply (MeasurableSet.of_discrete),
    Measure.count_apply MeasurableSet.of_discrete,
    ← (hinj y).encard_image]
  congr 2; ext d
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg, (hy _).2 ⟨g, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨g, rfl⟩ := (hy d).1 h2
    exact ⟨g, h1, rfl⟩

/-- The inverse of a measure preserving bijection is measure preserving. -/
theorem measurePreserving_inv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ρ : Measure β} {φ : α → β} {ψ : β → α} (hφ : MeasurePreserving φ ν ρ)
    (hψ : Measurable ψ) (h : ∀ᵐ a ∂ν, ψ (φ a) = a) : MeasurePreserving ψ ρ ν := by
  refine ⟨hψ, ?_⟩
  rw [← hφ.map_eq, Measure.map_map hψ hφ.measurable]
  exact (Measure.map_congr h).trans Measure.map_id

end Count

end

end GapLabelling.Oper
end
