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

public import GapLabelling.Oper.Halving
public import GapLabelling.Oper.Cone

@[expose] public section

section
/-!
# Vector valued `L²` spaces and frames on sums of them

`fldOp F hF` is multiplication by a bounded measurable field of operators on `Lp H 2 ν`.
`tens v` embeds scalar `L²` along the vector `v`. `nestFrame n μ σ κ` is the frame on
`ℓ²(σ, L²(X × ℤⁿ, ℓ²(κ)))`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-- Complex conjugation. -/
def cConj : AntiInv ℂ where
  toFun := (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  invol x := star_star x
  norm_map x := norm_star x

@[simp] theorem cConj_apply (z : ℂ) : cConj.toFun z = conj z := rfl

/-- The standard conjugation on `ℓ²(κ)`. -/
abbrev kConj (κ : Type) : AntiInv (HSum κ ℂ) := cConj.pi κ

section Field

variable {α H : Type} [MeasurableSpace α] {ν : Measure α}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded measurable field of operators. -/
def BddFld (ν : Measure α) (F : α → H →L[ℂ] H) : Prop :=
  AEStronglyMeasurable F ν ∧ ∃ C, 0 ≤ C ∧ ∀ a, ‖F a‖ ≤ C

theorem BddFld.bound {F : α → H →L[ℂ] H} (h : BddFld ν F) : ∀ a, ‖F a‖ ≤ h.2.choose :=
  h.2.choose_spec.2

theorem fld_memLp {F : α → H →L[ℂ] H} (h : BddFld ν F) (ξ : Lp H 2 ν) :
    MemLp (fun a => F a (ξ a)) 2 ν :=
  (Lp.memLp ξ).of_le_mul (c := h.2.choose)
    (Continuous.comp_aestronglyMeasurable₂ (g := fun (B : H →L[ℂ] H) (x : H) => B x)
      isBoundedBilinearMap_apply.continuous h.1 (Lp.aestronglyMeasurable ξ))
    (.of_forall fun a => ((F a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.bound a) (norm_nonneg _)))

def fldLp {F : α → H →L[ℂ] H} (h : BddFld ν F) (ξ : Lp H 2 ν) : Lp H 2 ν :=
  (fld_memLp h ξ).toLp _

theorem coeFn_fldLp {F : α → H →L[ℂ] H} (h : BddFld ν F) (ξ : Lp H 2 ν) :
    (fldLp h ξ : α → H) =ᵐ[ν] fun a => F a (ξ a) := MemLp.coeFn_toLp _

/-- Multiplication by a bounded measurable field of operators. -/
def fldOp {F : α → H →L[ℂ] H} (h : BddFld ν F) : Lp H 2 ν →L[ℂ] Lp H 2 ν :=
  LinearMap.mkContinuous
    { toFun := fldLp h
      map_add' := fun ξ η => by
        apply Lp.ext
        filter_upwards [coeFn_fldLp h (ξ + η), Lp.coeFn_add (fldLp h ξ) (fldLp h η),
          coeFn_fldLp h ξ, coeFn_fldLp h η, Lp.coeFn_add ξ η] with a h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
      map_smul' := fun r ξ => by
        apply Lp.ext
        filter_upwards [coeFn_fldLp h (r • ξ), Lp.coeFn_smul r (fldLp h ξ),
          coeFn_fldLp h ξ, Lp.coeFn_smul r ξ] with a h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul] }
    h.2.choose fun ξ => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [coeFn_fldLp h ξ] with a ha
      change ‖fldLp h ξ a‖ ≤ _
      rw [ha]
      exact ((F a).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (h.bound a) (norm_nonneg _)))

theorem coeFn_fldOp {F : α → H →L[ℂ] H} (h : BddFld ν F) (ξ : Lp H 2 ν) :
    (fldOp h ξ : α → H) =ᵐ[ν] fun a => F a (ξ a) := coeFn_fldLp h ξ

/-- Composition with a measure preserving map on vector valued `L²`. -/
def vcomp {φ : α → α} (hφ : MeasurePreserving φ ν ν) : Lp H 2 ν →L[ℂ] Lp H 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ φ hφ).toContinuousLinearMap

theorem coeFn_vcomp {φ : α → α} (hφ : MeasurePreserving φ ν ν) (ξ : Lp H 2 ν) :
    (vcomp hφ ξ : α → H) =ᵐ[ν] fun a => ξ (φ a) := Lp.coeFn_compMeasurePreserving ξ hφ

theorem vinner_congr_left {ξ : Lp H 2 ν} {F : α → H} (h : (ξ : α → H) =ᵐ[ν] F)
    (η : Lp H 2 ν) : ⟪ξ, η⟫_ℂ = ∫ a, ⟪F a, η a⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  exact integral_congr_ae (h.mono fun a ha => by simp only [ha])

theorem vinner_congr_right (ξ : Lp H 2 ν) {η : Lp H 2 ν} {F : α → H}
    (h : (η : α → H) =ᵐ[ν] F) : ⟪ξ, η⟫_ℂ = ∫ a, ⟪ξ a, F a⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  exact integral_congr_ae (h.mono fun a ha => by simp only [ha])

theorem vnorm_sq (ξ : Lp H 2 ν) : ‖ξ‖ ^ 2 = ∫ a, ‖ξ a‖ ^ 2 ∂ν := by
  rw [← re_inner_self, L2.inner_def]
  refine (integral_re (L2.integrable_inner (𝕜 := ℂ) ξ ξ)).symm.trans ?_
  congr 1; funext a
  exact re_inner_self (ξ a)

theorem vintegrable_sq (ξ : Lp H 2 ν) : Integrable (fun a => ‖ξ a‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ξ)).1 (Lp.memLp ξ)

variable (ν) in
/-- Embedding scalar `L²` along a fixed vector. -/
def tens : H →L[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp H 2 ν) :=
  compLpL₂ 2 ν ((lsmul ℂ ℂ : ℂ →L[ℂ] H →L[ℂ] H).flip)

theorem coeFn_tens (v : H) (x : Lp ℂ 2 ν) :
    (tens ν v x : α → H) =ᵐ[ν] fun a => x a • v :=
  coeFn_compLp _ x

theorem norm_tens_le (v : H) (x : Lp ℂ 2 ν) : ‖tens ν v x‖ ≤ ‖v‖ * ‖x‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [coeFn_tens v x] with a ha
    rw [ha, norm_smul, mul_comm])

/-- Pointwise conjugation on vector valued `L²`. -/
def vConj (c : AntiInv H) : AntiInv (Lp H 2 ν) where
  toFun := c.toFun.compLpL 2 ν
  invol ξ := Lp.ext (by
    filter_upwards [c.toFun.coeFn_compLpL (p := 2) (c.toFun.compLpL 2 ν ξ),
      c.toFun.coeFn_compLpL (p := 2) ξ] with a h1 h2
    rw [h1, h2, c.invol])
  norm_map ξ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae
      (f := ((c.toFun.compLpL 2 ν ξ : Lp H 2 ν) : α → H))
      (g := (ξ : α → H)) (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)]
    filter_upwards [c.toFun.coeFn_compLpL (p := 2) ξ] with a ha
    rw [ha, c.norm_map]

theorem coeFn_vConj (c : AntiInv H) (ξ : Lp H 2 ν) :
    ((vConj c).toFun ξ : α → H) =ᵐ[ν] fun a => c.toFun (ξ a) := c.toFun.coeFn_compLpL ξ

end Field

section Coord

variable {α κ : Type} [MeasurableSpace α] {ν : Measure α}

/-- The `i`-th coordinate of a vector valued `L²` function. -/
def coord (i : κ) : Lp (HSum κ ℂ) 2 ν →L[ℂ] Lp ℂ 2 ν := (evl i).compLpL 2 ν

theorem coeFn_coord (i : κ) (ξ : Lp (HSum κ ℂ) 2 ν) :
    (coord i ξ : α → ℂ) =ᵐ[ν] fun a => ξ a i := coeFn_compLp _ ξ

theorem adjoint_tens (i : κ) : adjoint (tens ν (incl i (1 : ℂ))) = coord i := by
  refine ((eq_adjoint_iff _ _).2 fun ξ x => ?_).symm
  rw [inner_congr_left (coeFn_coord i ξ), vinner_congr_right ξ (coeFn_tens _ x)]
  congr 1; funext a
  rw [inner_smul_right, inner_incl_right]
  simp [mul_comm]

theorem inner_tens_same (i : κ) (x y : Lp ℂ 2 ν) :
    ⟪tens ν (incl i (1 : ℂ)) x, tens ν (incl i (1 : ℂ)) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [vinner_congr_left (coeFn_tens _ x), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tens (incl i (1 : ℂ)) y] with a ha
  rw [ha, inner_smul_left, inner_smul_right, inner_incl_left, incl_apply_self]
  simp [mul_comm]

theorem inner_tens_ne {i j : κ} (h : i ≠ j) (x y : Lp ℂ 2 ν) :
    ⟪tens ν (incl i (1 : ℂ)) x, tens ν (incl j (1 : ℂ)) y⟫_ℂ = 0 := by
  rw [vinner_congr_left (coeFn_tens _ x)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_tens (incl j (1 : ℂ)) y] with a ha
  rw [ha, inner_smul_left, inner_smul_right, inner_incl_left, incl_apply_ne h]
  simp

theorem hasSum_coord [Countable κ] (ξ : Lp (HSum κ ℂ) 2 ν) :
    HasSum (fun i => ‖coord i ξ‖ ^ 2) (‖ξ‖ ^ 2) := by
  let F : κ → α → ℝ := fun i a => ‖ξ a i‖ ^ 2
  have hae : ∀ i, (fun a => ‖coord i ξ a‖ ^ 2) =ᵐ[ν] F i := fun i =>
    (coeFn_coord i ξ).mono fun a ha => by simp only [F, ha]
  have hint : ∀ i, Integrable (F i) ν := fun i => (vintegrable_sq _).congr (hae i)
  have hF : ∀ i, ∫ a, F i a ∂ν = ‖coord i ξ‖ ^ 2 := fun i => by
    rw [vnorm_sq, integral_congr_ae (hae i)]
  have hle : ∀ s : Finset κ, ∑ i ∈ s, ‖coord i ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := fun s => by
    simp only [← hF]
    rw [← integral_finsetSum s fun i _ => hint i, vnorm_sq]
    exact integral_mono (integrable_finsetSum s fun i _ => hint i) (vintegrable_sq ξ)
      fun a => sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_sq (ξ a))
  have hs : Summable fun i => ∫ a, ‖F i a‖ ∂ν := by
    have : ∀ i a, ‖F i a‖ = F i a := fun i a => Real.norm_of_nonneg (sq_nonneg _)
    simp only [this, hF]
    exact summable_of_sum_le (fun _ => sq_nonneg _) hle
  have := hasSum_integral_of_summable_integral_norm hint hs
  simp only [hF] at this
  rw [vnorm_sq]
  have e : (fun a => ‖ξ a‖ ^ 2) = fun a => ∑' i, F i a :=
    funext fun a => (hasSum_sq (ξ a)).tsum_eq.symm
  rwa [e]

theorem vConj_tens (i : κ) (x : Lp ℂ 2 ν) :
    (vConj (kConj κ)).toFun (tens ν (incl i (1 : ℂ)) x) =
      tens ν (incl i (1 : ℂ)) (lpConj.toFun x) := by
  apply Lp.ext
  filter_upwards [coeFn_vConj (kConj κ) (tens ν (incl i (1 : ℂ)) x),
    coeFn_tens (incl i (1 : ℂ)) x, coeFn_tens (incl i (1 : ℂ)) (lpConj.toFun x),
    coeFn_lpConj x] with a h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smulₛₗ, AntiInv.pi_incl]
  simp

end Coord

theorem hasSum_prod_nonneg {α β : Type*} {f : α × β → ℝ} {g : α → ℝ} {r : ℝ}
    (hf : ∀ x, 0 ≤ f x) (h : ∀ a, HasSum (fun b => f (a, b)) (g a)) (hg : HasSum g r) :
    HasSum f r := by
  have hs : Summable f := (summable_prod_of_nonneg hf).2 ⟨fun a => (h a).summable, by
    simpa only [fun a => (h a).tsum_eq] using hg.summable⟩
  rw [← (hs.hasSum.prod_fiberwise h).unique hg]
  exact hs.hasSum

/-! ### The nested frame -/

variable (n : ℕ) {X : Type} [MeasurableSpace X] (μ : Measure X) (σ κ : Type)

/-- `ℓ²(σ, L²(X × ℤⁿ, ℓ²(κ)))`. -/
abbrev NestH : Type := HSum σ (Lp (HSum κ ℂ) 2 (productMeasure n μ))

/-- The frame on `NestH`. -/
def nestFrame [Countable κ] : Frame n μ (σ × κ) (NestH n μ σ κ) where
  V a := incl a.1 ∘L tens _ (incl a.2 (1 : ℂ))
  supp := 1
  inner_same a x y := by
    change ⟪incl a.1 (tens _ _ x), incl a.1 (tens _ _ y)⟫_ℂ = _
    rw [inner_incl_left, incl_apply_self, inner_tens_same]
  inner_ne a b h x y := by
    change ⟪incl a.1 (tens _ _ x), incl b.1 (tens _ _ y)⟫_ℂ = _
    rw [inner_incl_left]
    by_cases h1 : a.1 = b.1
    · rw [h1, incl_apply_self]
      exact inner_tens_ne (fun h2 => h (Prod.ext h1 h2)) _ _
    · rw [incl_apply_ne h1, inner_zero_right]
  supp_V _ _ := rfl
  star_supp := star_one _
  parseval x := by
    have h : ∀ a : σ × κ, adjoint (incl a.1 ∘L tens (productMeasure n μ)
        (incl a.2 (1 : ℂ))) x = coord a.2 (x a.1) := fun a => by
      rw [adjoint_comp, adjoint_incl, adjoint_tens]; rfl
    simp only [h]
    exact hasSum_prod_nonneg (fun _ => sq_nonneg _) (fun a => hasSum_coord (x a))
      (hasSum_sq x)

variable {n μ σ κ} [Countable κ]

theorem nestFrame_C (a : σ × κ) (x : NestH n μ σ κ) :
    (nestFrame n μ σ κ).C a x = coord a.2 (x a.1) := by
  change adjoint (incl a.1 ∘L tens _ (incl a.2 (1 : ℂ))) x = _
  rw [adjoint_comp, adjoint_incl, adjoint_tens]; rfl

theorem nestFrame_V (a : σ × κ) (x : Hilbert n μ) :
    (nestFrame n μ σ κ).V a x = incl a.1 (tens _ (incl a.2 (1 : ℂ)) x) := rfl

theorem nestFrame_blk (a b : σ) (i j : κ) (T : NestH n μ σ κ →L[ℂ] NestH n μ σ κ) :
    (nestFrame n μ σ κ).blk (a, i) (b, j) T =
      coord i ∘L ent a b T ∘L tens _ (incl j (1 : ℂ)) := by
  ext1 x
  rw [Frame.blk_apply, nestFrame_C]; rfl

/-- The rank one (in the fibre) operator `x ↦ incl a (tens v (S (C b x)))`. -/
def colOp (a : σ) (b : σ × κ) (S : Op n μ) : HSum κ ℂ →L[ℂ] (NestH n μ σ κ →L[ℂ] NestH n μ σ κ) :=
  compL ℂ _ _ _ (incl a) ∘L (compL ℂ _ _ _).flip ((S ∘L (nestFrame n μ σ κ).C b)) ∘L tens _

theorem colOp_apply (a : σ) (b : σ × κ) (S : Op n μ) (v : HSum κ ℂ) (x : NestH n μ σ κ) :
    colOp a b S v x = incl a (tens _ v (S ((nestFrame n μ σ κ).C b x))) := rfl

theorem colOp_incl (a : σ) (b : σ × κ) (S : Op n μ) (i : κ) :
    colOp a b S (incl i (1 : ℂ)) = (nestFrame n μ σ κ).single (a, i) b S := rfl

variable [TopologicalSpace X] [AddAction (Lattice n) X]

theorem colOp_mem_loc (a : σ) (b : σ × κ) {S : Op n μ} (hS : S ∈ crossedProduct n μ)
    (v : HSum κ ℂ) : colOp a b S v ∈ (nestFrame n μ σ κ).Loc := by
  refine Frame.isClosed_loc.mem_of_tendsto ((colOp a b S).hasSum (hasSum_incl v))
    (.of_forall fun s => Frame.sum_mem_loc s fun i _ => ?_)
  have : incl i (v i) = v i • incl i (1 : ℂ) := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, colOp_incl]
  exact Frame.smul_mem_loc _ (Frame.single_mem_loc _ _ hS)

/-- A criterion for membership in `Mult` of the nested frame. -/
theorem nest_mem_mult {T : NestH n μ σ κ →L[ℂ] NestH n μ σ κ}
    (hl : ∀ b, T * (nestFrame n μ σ κ).cut {b} ∈ (nestFrame n μ σ κ).Loc)
    (hr : ∀ b, star T * (nestFrame n μ σ κ).cut {b} ∈ (nestFrame n μ σ κ).Loc) :
    T ∈ (nestFrame n μ σ κ).Mult :=
  Frame.mem_mult_of_cut (Frame.mul_cut_mem_loc hl) fun F => by
    have := Frame.loc_star (Frame.mul_cut_mem_loc hr F)
    rwa [star_mul, star_star, Frame.star_cut] at this

theorem slot_mul_cut {a c : σ} {E : Lp (HSum κ ℂ) 2 (productMeasure n μ) →L[ℂ] _}
    (b : σ × κ) (hb : c ≠ b.1) : slot a c E * (nestFrame n μ σ κ).cut {b} = 0 := by
  ext1 x
  rw [mul_ap, Frame.cut_apply, Finset.sum_singleton, nestFrame_V, slot_apply,
    incl_apply_ne hb, map_zero, map_zero]; rfl

theorem slot_mul_cut_self {a : σ} {E : Lp (HSum κ ℂ) 2 (productMeasure n μ) →L[ℂ] _}
    (b : σ × κ) {ι : Type} (s : Finset ι) (v : ι → HSum κ ℂ) (S : ι → Op n μ)
    (h : E ∘L tens _ (incl b.2 (1 : ℂ)) = ∑ i ∈ s, tens _ (v i) ∘L S i) :
    slot a b.1 E * (nestFrame n μ σ κ).cut {b} = ∑ i ∈ s, colOp a b (S i) (v i) := by
  ext1 x
  rw [mul_ap, Frame.cut_apply, Finset.sum_singleton, nestFrame_V, slot_apply,
    incl_apply_self]
  have := congrArg (fun L => L ((nestFrame n μ σ κ).C b x)) h
  simp only [comp_apply, sum_apply] at this
  rw [this, map_sum, sum_apply]; rfl

theorem slot_mul_cut_mem_loc {a c : σ} {E : Lp (HSum κ ℂ) 2 (productMeasure n μ) →L[ℂ] _}
    (h : ∀ j, ∃ (ι : Type) (s : Finset ι) (v : ι → HSum κ ℂ) (S : ι → Op n μ),
      (∀ i, S i ∈ crossedProduct n μ) ∧
      E ∘L tens _ (incl j (1 : ℂ)) = ∑ i ∈ s, tens _ (v i) ∘L S i)
    (b : σ × κ) : slot a c E * (nestFrame n μ σ κ).cut {b} ∈ (nestFrame n μ σ κ).Loc := by
  by_cases hb : c = b.1
  · subst hb
    obtain ⟨ι, s, v, S, hS, he⟩ := h b.2
    rw [slot_mul_cut_self b s v S he]
    exact Frame.sum_mem_loc s fun i _ => colOp_mem_loc a b (hS i) _
  · rw [slot_mul_cut b hb]; exact Frame.loc_zero

variable [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

variable (n μ σ κ) in
/-- The conjugation of the nested frame. -/
def nestConj : (nestFrame n μ σ κ).Conj :=
  Frame.Conj.of_V ((vConj (kConj κ)).pi σ) fun a x => by
    rw [nestFrame_V, nestFrame_V, AntiInv.pi_incl, vConj_tens]

end

end GapLabelling.Oper
end
