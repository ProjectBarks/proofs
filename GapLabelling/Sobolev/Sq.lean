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

public import GapLabelling.Sobolev.Prof

@[expose] public section

section
/-!
# Square integrable functions on the unit square
-/


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Sobolev

open GapLabelling.Oper MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Function

noncomputable section

/-- Lebesgue measure on the unit square. -/
abbrev mu2 : Measure (ℝ × ℝ) := mu1.prod mu1


/-- `L²` of the unit square. -/
abbrev L2s : Type := Lp ℂ 2 mu2

theorem memLp_tp (a b : Bf) : MemLp (fun z : ℝ × ℝ => ((a z.1 * b z.2 : ℝ) : ℂ)) 2 mu2 := by
  obtain ⟨C, h0, hC⟩ := a.ex_bound; obtain ⟨D, hD⟩ := b.bdd
  refine MemLp.of_bound ?_ (C * D) (.of_forall fun z => ?_)
  · exact (Complex.measurable_ofReal.comp ((a.meas.comp measurable_fst).mul
      (b.meas.comp measurable_snd))).aestronglyMeasurable
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC _) (hD _) (abs_nonneg _) h0

/-- The tensor product `a(x) b(y)`. -/
def tp (a b : Bf) : L2s := (memLp_tp a b).toLp _

theorem coeFn_tp (a b : Bf) : (tp a b : ℝ × ℝ → ℂ) =ᵐ[mu2] fun z => ((a z.1 * b z.2 : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

theorem tp_congr {a b a' b' : Bf}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, a x * b y = a' x * b' y) :
    tp a b = tp a' b' := by
  refine MemLp.toLp_congr _ _ ?_
  have h1 : ∀ᵐ z ∂mu2, z.1 ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae ae_mu1
  have h2 : ∀ᵐ z ∂mu2, z.2 ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae ae_mu1
  filter_upwards [h1, h2] with z hz1 hz2
  rw [h _ hz1 _ hz2]

theorem integrable_L2s (u : L2s) : Integrable u mu2 := (Lp.memLp u).integrable one_le_two

/-- The pairing `∫ a(x) b(y) u(x,y)`. -/
def pr (a b : Bf) : L2s →L[ℂ] ℂ := innerSL ℂ (tp a b)

theorem pr_def (a b : Bf) (u : L2s) : pr a b u = ⟪tp a b, u⟫_ℂ := rfl

theorem pr_eq (a b : Bf) (u : L2s) :
    pr a b u = ∫ z, ((a z.1 * b z.2 : ℝ) : ℂ) * u z ∂mu2 := by
  rw [pr_def, vinner_congr_left (coeFn_tp a b)]
  simp [mul_comm]

theorem integrable_pr (a b : Bf) (u : L2s) :
    Integrable (fun z => ((a z.1 * b z.2 : ℝ) : ℂ) * u z) mu2 := by
  refine (L2.integrable_inner (𝕜 := ℂ) (tp a b) u).congr ?_
  filter_upwards [coeFn_tp a b] with z hz
  simp [hz, mul_comm]

theorem inner_tp (a b a' b' : Bf) : ⟪tp a b, tp a' b'⟫_ℂ = (((a * a').I * (b * b').I : ℝ) : ℂ) := by
  rw [← pr_def, pr_eq]
  have : ∫ z, ((a z.1 * b z.2 : ℝ) : ℂ) * tp a' b' z ∂mu2 =
      ∫ z : ℝ × ℝ, ((((a * a') z.1 * (b * b') z.2 : ℝ)) : ℂ) ∂mu2 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_tp a' b'] with z hz
    rw [hz]; simp only [Bf.mul_apply]; push_cast; ring
  rw [this, integral_complex_ofReal, mu2, integral_prod_mul (a * a').f (b * b').f]; rfl

theorem pr_tp (a b a' b' : Bf) : pr a b (tp a' b') = (((a * a').I * (b * b').I : ℝ) : ℂ) :=
  inner_tp a b a' b'

theorem tp_add_left (a a' b : Bf) : tp (a + a') b = tp a b + tp a' b := by
  apply Lp.ext
  filter_upwards [coeFn_tp (a + a') b, coeFn_tp a b, coeFn_tp a' b,
    Lp.coeFn_add (tp a b) (tp a' b)] with z h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]; simp [add_mul]

theorem tp_add_right (a b b' : Bf) : tp a (b + b') = tp a b + tp a b' := by
  apply Lp.ext
  filter_upwards [coeFn_tp a (b + b'), coeFn_tp a b, coeFn_tp a b',
    Lp.coeFn_add (tp a b) (tp a b')] with z h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]; simp [mul_add]

theorem tp_smul_left (r : ℝ) (a b : Bf) : tp (a.smul r) b = (r : ℂ) • tp a b := by
  apply Lp.ext
  filter_upwards [coeFn_tp (a.smul r) b, coeFn_tp a b, Lp.coeFn_smul (r : ℂ) (tp a b)]
    with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]; simp [mul_assoc]

theorem tp_smul_right (r : ℝ) (a b : Bf) : tp a (b.smul r) = (r : ℂ) • tp a b := by
  rw [← tp_smul_left]; exact tp_congr fun x _ y _ => by simp; ring

theorem tp_sub_left (a a' b : Bf) : tp (a - a') b = tp a b - tp a' b := by
  rw [eq_sub_iff_add_eq, ← tp_add_left]; congr 1; ext x; simp

theorem tp_sub_right (a b b' : Bf) : tp a (b - b') = tp a b - tp a b' := by
  rw [eq_sub_iff_add_eq, ← tp_add_right]; congr 1; ext x; simp

theorem pr_add_left (a a' b : Bf) (u : L2s) : pr (a + a') b u = pr a b u + pr a' b u := by
  simp only [pr_def, tp_add_left, inner_add_left]
theorem pr_add_right (a b b' : Bf) (u : L2s) : pr a (b + b') u = pr a b u + pr a b' u := by
  simp only [pr_def, tp_add_right, inner_add_left]
theorem pr_sub_left (a a' b : Bf) (u : L2s) : pr (a - a') b u = pr a b u - pr a' b u := by
  simp only [pr_def, tp_sub_left, inner_sub_left]
theorem pr_sub_right (a b b' : Bf) (u : L2s) : pr a (b - b') u = pr a b u - pr a b' u := by
  simp only [pr_def, tp_sub_right, inner_sub_left]
theorem pr_smul_left (r : ℝ) (a b : Bf) (u : L2s) : pr (a.smul r) b u = r * pr a b u := by
  simp only [pr_def, tp_smul_left, inner_smul_left, Complex.conj_ofReal]
theorem pr_smul_right (r : ℝ) (a b : Bf) (u : L2s) : pr a (b.smul r) u = r * pr a b u := by
  simp only [pr_def, tp_smul_right, inner_smul_left, Complex.conj_ofReal]

theorem Bf.const_eq_smul (c : ℝ) : Bf.const c = (Bf.const 1).smul c := by ext; simp

theorem pr_const_left (c : ℝ) (b : Bf) (u : L2s) : pr (Bf.const c) b u = c * pr (Bf.const 1) b u := by
  rw [Bf.const_eq_smul c, pr_smul_left]
theorem pr_const_right (c : ℝ) (a : Bf) (u : L2s) : pr a (Bf.const c) u = c * pr a (Bf.const 1) u := by
  rw [Bf.const_eq_smul c, pr_smul_right]

theorem norm_pr_le (a b : Bf) (u : L2s) : ‖pr a b u‖ ≤ ‖tp a b‖ * ‖u‖ :=
  norm_inner_le_norm (𝕜 := ℂ) (tp a b) u

theorem norm_tp_sq (a b : Bf) : ‖tp a b‖ ^ 2 = (a * a).I * (b * b).I := by
  rw [← re_inner_self, inner_tp, Complex.ofReal_re]

/-! ### Totality -/

theorem pr_ind {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (u : L2s) :
    pr (Bf.ind s hs) (Bf.ind t ht) u = ∫ z in s ×ˢ t, u z ∂mu2 := by
  rw [pr_eq, ← integral_indicator (hs.prod ht)]
  congr 1; funext z
  by_cases h1 : z.1 ∈ s <;> by_cases h2 : z.2 ∈ t <;> simp [Bf.ind_apply, h1, h2]

/-- Vanishing is detected on a generating π-system. -/
theorem L2s_eq_zero_of_pi {C : Set (Set (ℝ × ℝ))}
    (hC : (inferInstance : MeasurableSpace (ℝ × ℝ)) = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) {u : L2s} (hu : ∫ z, u z ∂mu2 = 0)
    (h : ∀ s ∈ C, ∫ z in s, u z ∂mu2 = 0) : u = 0 := by
  have hi := integrable_L2s u
  have key : ∀ s, MeasurableSet s → ∫ z in s, u z ∂mu2 = 0 := by
    refine MeasurableSpace.induction_on_inter (C := fun s _ => ∫ z in s, u z ∂mu2 = 0) hC hpi
      (by simp) h (fun t ht h0 => ?_) (fun f hd hf h0 => ?_)
    · rw [setIntegral_compl ht hi, hu, h0, sub_zero]
    · rw [integral_iUnion hf hd hi.integrableOn]; simp [h0]
  exact Lp.eq_zero_iff_ae_eq_zero.2
    (hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => key s hs)

theorem pr_one (u : L2s) : pr (Bf.const 1) (Bf.const 1) u = ∫ z, u z ∂mu2 := by
  rw [pr_eq]; simp

theorem L2s_eq_zero {u : L2s} (h : ∀ a b : Bf, pr a b u = 0) : u = 0 := by
  refine L2s_eq_zero_of_pi generateFrom_prod.symm isPiSystem_prod (by rw [← pr_one, h]) ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩
  rw [← pr_ind hs ht, h]

theorem L2s_ext {u v : L2s} (h : ∀ a b : Bf, pr a b u = pr a b v) : u = v :=
  sub_eq_zero.1 (L2s_eq_zero fun a b => by rw [map_sub, h, sub_self])


/-! ### Multiplication and transposition -/

theorem bddFld_tp (a b : Bf) :
    BddFld mu2 fun z => ((a z.1 * b z.2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  obtain ⟨C, h0, hC⟩ := a.ex_bound; obtain ⟨D, h1, hD⟩ := b.ex_bound
  refine ⟨(memLp_tp a b).aestronglyMeasurable.smul_const _, C * D, mul_nonneg h0 h1, fun z => ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_one, mul_one]
  exact mul_le_mul (hC _) (hD _) (abs_nonneg _) h0

/-- Multiplication by `a(x) b(y)`. -/
def mulT (a b : Bf) : L2s →L[ℂ] L2s := fldOp (bddFld_tp a b)

theorem coeFn_mulT (a b : Bf) (u : L2s) :
    (mulT a b u : ℝ × ℝ → ℂ) =ᵐ[mu2] fun z => ((a z.1 * b z.2 : ℝ) : ℂ) * u z :=
  coeFn_fldOp _ u

theorem pr_mulT (a b c d : Bf) (u : L2s) : pr a b (mulT c d u) = pr (a * c) (b * d) u := by
  rw [pr_eq, pr_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulT c d u] with z hz
  rw [hz]; simp only [Bf.mul_apply]; push_cast; ring

theorem mp_swap : MeasurePreserving Prod.swap mu2 mu2 := Measure.measurePreserving_swap

/-- Transposition of the coordinates. -/
def swp : L2s →L[ℂ] L2s := vcomp mp_swap

theorem coeFn_swp (u : L2s) : (swp u : ℝ × ℝ → ℂ) =ᵐ[mu2] fun z => u z.swap := coeFn_vcomp _ u

theorem swp_tp (a b : Bf) : swp (tp a b) = tp b a := by
  apply Lp.ext
  filter_upwards [coeFn_swp (tp a b), coeFn_tp b a, mp_swap.quasiMeasurePreserving.ae_eq_comp
    (coeFn_tp a b)] with z h1 h2 h3
  rw [h1, h2]; simp only [Function.comp] at h3; rw [h3, mul_comm]; rfl

theorem swp_swp (u : L2s) : swp (swp u) = u := by
  apply Lp.ext
  filter_upwards [coeFn_swp (swp u), mp_swap.quasiMeasurePreserving.ae_eq_comp (coeFn_swp u)]
    with z h1 h2
  rw [h1]; exact h2

theorem inner_swp (u v : L2s) : ⟪swp u, swp v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ mp_swap).inner_map_map u v

theorem pr_swp (a b : Bf) (u : L2s) : pr a b (swp u) = pr b a u := by
  rw [pr_def, pr_def, ← swp_tp, inner_swp]

end
end GapLabelling.Sobolev
end
