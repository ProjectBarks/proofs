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

public import GapLabelling.Defs
public import GapLabelling.Oper.L2

@[expose] public section

section
/-!
# Operators of the crossed product

Explicit multiplication and translation operators on `L²(X, μ) ⊗ ℓ²(ℤⁿ)`, the trace vector,
traciality, and the inclusion of `μ(C(X, ℤ))` in `τ_μ(K₀(C(X) ⋊ ℤⁿ))`.
-/

set_option linter.unusedSectionVars false

namespace GapLabelling.Oper

open MeasureTheory 
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-- The measure `μ` is invariant under the action of `ℤⁿ`. -/
class Invariant (n : ℕ) {X : Type} [MeasurableSpace X] [AddAction (Lattice n) X]
    (μ : Measure X) : Prop where
  preserving : ∀ g : Lattice n, MeasurePreserving (fun x : X => g +ᵥ x) μ μ

/-- Bounded operators on `L²(X, μ) ⊗ ℓ²(ℤⁿ)`. -/
abbrev Op (n : ℕ) {X : Type} [MeasurableSpace X] (μ : Measure X) : Type :=
  Hilbert n μ →L[ℂ] Hilbert n μ

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem productMeasure_eq : productMeasure n μ = μ.prod Measure.count := rfl

/-! ### The trace vector -/

section TraceVector

variable [IsFiniteMeasure μ]

theorem slice_ne_top (g : Lattice n) : productMeasure n μ (slice g) ≠ ∞ := by
  rw [productMeasure, slice, Measure.prod_prod, Measure.count_singleton, mul_one]
  exact measure_ne_top _ _

variable (n μ) in
/-- The vector `1_X ⊗ δ₀`. -/
def traceVec : Hilbert n μ := indVec (slice 0) (measurableSet_slice 0) (slice_ne_top 0)

theorem isTraceVector_traceVec : IsTraceVector (traceVec n μ) := by
  filter_upwards [coeFn_indVec (ν := productMeasure n μ) (slice 0) (measurableSet_slice 0)
    (slice_ne_top 0)] with q hq
  change indVec _ _ _ q = _
  rw [hq]
  by_cases h : q.2 = 0 <;> simp [Set.indicator, h]

theorem traceVec_unique {Ω Ω' : Hilbert n μ} (h : IsTraceVector Ω) (h' : IsTraceVector Ω') :
    Ω = Ω' := Lp.ext (Filter.EventuallyEq.trans h (Filter.EventuallyEq.symm h'))

/-- The complex-valued trace `⟪Ω, T Ω⟫`. -/
def ctrace (T : Op n μ) : ℂ := ⟪traceVec n μ, T (traceVec n μ)⟫_ℂ

theorem trace_eq_re (T : Op n μ) : trace (traceVec n μ) T = (ctrace T).re := rfl

theorem inner_traceVec (η : Hilbert n μ) : ⟪traceVec n μ, η⟫_ℂ = ∫ x, η (x, 0) ∂μ := by
  rw [traceVec, inner_indVec_left]
  have := setIntegral_prod_count (μ := μ) Set.univ (0 : Lattice n) η
  rwa [Measure.restrict_univ] at this

/-- The complex trace is the integral of `T Ω` over the slice `X × {0}`. -/
theorem ctrace_eq_integral (T : Op n μ) :
    ctrace T = ∫ x, T (traceVec n μ) (x, 0) ∂μ := inner_traceVec _

theorem integrable_slice (η : Hilbert n μ) (g : Lattice n) :
    Integrable (fun x => η (x, g)) μ := by
  have hfin : IsFiniteMeasure ((productMeasure n μ).restrict (slice g)) :=
    isFiniteMeasure_restrict.2 (slice_ne_top g)
  have h : IntegrableOn (η : X × Lattice n → ℂ) (slice g) (productMeasure n μ) :=
    ((Lp.memLp η).restrict _).integrable one_le_two
  have := (integrableOn_prod_count (μ := μ) Set.univ g _).1 h
  rwa [integrableOn_univ] at this

theorem trace_eq_integral (T : Op n μ) :
    trace (traceVec n μ) T = ∫ x, (T (traceVec n μ) (x, 0)).re ∂μ := by
  rw [trace_eq_re, ctrace_eq_integral]
  exact (integral_re (integrable_slice _ 0)).symm

theorem ctrace_add (S T : Op n μ) : ctrace (S + T) = ctrace S + ctrace T := by
  simp [ctrace, inner_add_right]

theorem ctrace_sub (S T : Op n μ) : ctrace (S - T) = ctrace S - ctrace T := by
  simp [ctrace, inner_sub_right]

theorem ctrace_smul (r : ℂ) (T : Op n μ) : ctrace (r • T) = r * ctrace T := by
  simp [ctrace, inner_smul_right]

@[simp] theorem ctrace_zero : ctrace (0 : Op n μ) = 0 := by simp [ctrace]

theorem ctrace_sum {ι : Type*} (s : Finset ι) (T : ι → Op n μ) :
    ctrace (∑ i ∈ s, T i) = ∑ i ∈ s, ctrace (T i) := by
  simp [ctrace, inner_sum]

theorem ctrace_star (T : Op n μ) : ctrace (star T) = conj (ctrace T) := by
  rw [ctrace, ctrace, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

theorem ctrace_star_mul_self (T : Op n μ) :
    ctrace (star T * T) = ((‖T (traceVec n μ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [ctrace, ContinuousLinearMap.star_eq_adjoint]
  change ⟪_, ContinuousLinearMap.adjoint T (T _)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

theorem continuous_ctrace : Continuous (ctrace (n := n) (μ := μ)) := by
  unfold ctrace; fun_prop

theorem norm_traceVec_sq : ‖traceVec n μ‖ ^ 2 = μ.real Set.univ := by
  have h := ctrace_star_mul_self (1 : Op n μ)
  rw [star_one, one_mul, ctrace_eq_integral] at h
  have h2 : ∫ x, (1 : Op n μ) (traceVec n μ) (x, 0) ∂μ = ∫ _x, (1 : ℂ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_slice (isTraceVector_traceVec (n := n) (μ := μ)) 0] with x hx
    simpa using hx
  rw [h2] at h
  have h3 : ((μ.real Set.univ : ℝ) : ℂ) = ((‖traceVec n μ‖ ^ 2 : ℝ) : ℂ) := by simpa using h
  exact_mod_cast h3.symm

theorem norm_ctrace_le (T : Op n μ) : ‖ctrace T‖ ≤ μ.real Set.univ * ‖T‖ := by
  rw [← norm_traceVec_sq (n := n)]
  calc ‖ctrace T‖ ≤ ‖traceVec n μ‖ * ‖T (traceVec n μ)‖ := norm_inner_le_norm _ _
    _ ≤ ‖traceVec n μ‖ * (‖T‖ * ‖traceVec n μ‖) := by
      gcongr; exact T.le_opNorm _
    _ = _ := by ring

end TraceVector

/-! ### Multiplication operators -/

section Mult

variable [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]

variable (n μ) in
/-- Multiplication by `f ∈ C(X)`. -/
def mult (f : C(X, ℂ)) : Op n μ :=
  mulOp (c := fun q : X × Lattice n => f q.1) (C := ‖f‖)
    (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    fun q => f.norm_coe_le_norm q.1

theorem coeFn_mult (f : C(X, ℂ)) (ξ : Hilbert n μ) :
    (mult n μ f ξ : X × Lattice n → ℂ) =ᵐ[productMeasure n μ] fun q => f q.1 * ξ q :=
  coeFn_mulOp _ _ ξ

theorem isMultiplication_mult (f : C(X, ℂ)) : IsMultiplication f (mult n μ f) :=
  coeFn_mult f

theorem eq_mult {f : C(X, ℂ)} {T : Op n μ} (hT : IsMultiplication f T) : T = mult n μ f :=
  ActsMul.unique hT (coeFn_mult f)

theorem mult_mul (f g : C(X, ℂ)) : mult n μ (f * g) = mult n μ f * mult n μ g :=
  ActsMul.unique (coeFn_mult _) (ActsMul.mul (coeFn_mult f) (coeFn_mult g))

theorem mult_add (f g : C(X, ℂ)) : mult n μ (f + g) = mult n μ f + mult n μ g := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_mult (f + g) ξ, coeFn_mult f ξ, coeFn_mult g ξ,
    Lp.coeFn_add (mult n μ f ξ) (mult n μ g ξ)] with q h1 h2 h3 h4
  change mult n μ (f + g) ξ q = (mult n μ f ξ + mult n μ g ξ) q
  rw [h1, h4, Pi.add_apply, h2, h3, ContinuousMap.add_apply, add_mul]

theorem mult_one : mult n μ (1 : C(X, ℂ)) = 1 := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_mult (1 : C(X, ℂ)) ξ] with q h1
  change mult n μ 1 ξ q = ξ q
  rw [h1, ContinuousMap.one_apply, one_mul]

theorem mult_zero : mult n μ (0 : C(X, ℂ)) = 0 := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_mult (0 : C(X, ℂ)) ξ, Lp.coeFn_zero ℂ 2 (productMeasure n μ)]
    with q h1 h2
  change mult n μ 0 ξ q = (0 : Hilbert n μ) q
  rw [h1, h2, ContinuousMap.zero_apply, zero_mul, Pi.zero_apply]

theorem mult_smul (r : ℂ) (f : C(X, ℂ)) : mult n μ (r • f) = r • mult n μ f := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_mult (r • f) ξ, coeFn_mult f ξ, Lp.coeFn_smul r (mult n μ f ξ)]
    with q h1 h2 h3
  change mult n μ (r • f) ξ q = (r • mult n μ f ξ) q
  rw [h1, h3, Pi.smul_apply, h2, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem mult_star (f : C(X, ℂ)) : mult n μ (star f) = star (mult n μ f) :=
  (ActsMul.star (coeFn_mult (star f)) (coeFn_mult f) fun q => by simp).symm

variable (n μ) in
/-- The representation of `C(X)` by multiplication operators. -/
def multHom : C(X, ℂ) →⋆ₐ[ℂ] Op n μ where
  toFun := mult n μ
  map_one' := mult_one
  map_mul' := mult_mul
  map_zero' := mult_zero
  map_add' := mult_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mult_smul, mult_one]
  map_star' := mult_star

@[simp] theorem multHom_apply (f : C(X, ℂ)) : multHom n μ f = mult n μ f := rfl

theorem norm_mult_le (f : C(X, ℂ)) : ‖mult n μ f‖ ≤ ‖f‖ :=
  norm_mulOp_le _ _ (norm_nonneg _)

theorem ctrace_mult [IsFiniteMeasure μ] (f : C(X, ℂ)) :
    ctrace (mult n μ f) = ∫ x, f x ∂μ := by
  rw [ctrace_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_slice (coeFn_mult f (traceVec n μ)) 0,
    ae_slice (isTraceVector_traceVec (n := n) (μ := μ)) 0] with x h1 h2
  rw [h1, h2]; simp

end Mult

/-! ### Translation operators -/

section Trans

variable [AddAction (Lattice n) X] [SFinite μ] [Invariant n μ]

/-- The map `(x, g) ↦ (x - h, g - h)`. -/
def back (h : Lattice n) (q : X × Lattice n) : X × Lattice n := ((-h) +ᵥ q.1, q.2 - h)

theorem back_back (h k : Lattice n) (q : X × Lattice n) :
    back k (back h q) = back (h + k) q := by
  simp only [back, vadd_vadd, neg_add, sub_sub, add_comm (-k)]

theorem back_zero (q : X × Lattice n) : back 0 q = q := by simp [back]

theorem measurePreserving_back (h : Lattice n) :
    MeasurePreserving (back h) (productMeasure n μ) (productMeasure n μ) :=
  (Invariant.preserving (μ := μ) (-h)).prod (measurePreserving_count_equiv (Equiv.subRight h))

variable (μ) in
/-- The measurable equivalence `(x, g) ↦ (x - h, g - h)`. -/
def backEquiv (h : Lattice n) : X × Lattice n ≃ᵐ X × Lattice n where
  toFun := back h
  invFun := back (-h)
  left_inv q := by rw [back_back, add_neg_cancel, back_zero]
  right_inv q := by rw [back_back, neg_add_cancel, back_zero]
  measurable_toFun := (measurePreserving_back (μ := μ) h).measurable
  measurable_invFun := (measurePreserving_back (μ := μ) (-h)).measurable

variable (μ) in
/-- The unitary `(U_h ξ)(x, g) = ξ(x - h, g - h)`. -/
def trans (h : Lattice n) : Op n μ := compOp (measurePreserving_back h)

theorem coeFn_trans (h : Lattice n) (ξ : Hilbert n μ) :
    (trans μ h ξ : X × Lattice n → ℂ) =ᵐ[productMeasure n μ] fun q => ξ (back h q) :=
  actsComp_compOp _ ξ

theorem isTranslation_trans (h : Lattice n) : IsTranslation h (trans μ h) := coeFn_trans h

theorem eq_trans {h : Lattice n} {T : Op n μ} (hT : IsTranslation h T) : T = trans μ h :=
  ActsComp.unique hT (coeFn_trans h)

theorem ae_back {p : X × Lattice n → Prop} (h : Lattice n)
    (hp : ∀ᵐ q ∂productMeasure n μ, p q) : ∀ᵐ q ∂productMeasure n μ, p (back h q) :=
  (measurePreserving_back h).quasiMeasurePreserving.ae hp

theorem trans_zero : trans μ (0 : Lattice n) = 1 := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_trans 0 ξ] with q h1
  change trans μ 0 ξ q = ξ q
  rw [h1, back_zero]

theorem trans_add (h k : Lattice n) : trans μ (h + k) = trans μ h * trans μ k := by
  refine ActsComp.unique (coeFn_trans _) ?_
  have := ActsComp.mul (coeFn_trans (μ := μ) h) (coeFn_trans k) (measurePreserving_back h)
  simpa only [back_back] using this

theorem star_trans (h : Lattice n) : star (trans μ h) = trans μ (-h) :=
  ActsComp.star (e := backEquiv μ h) (coeFn_trans (-h)) (coeFn_trans h)
    (measurePreserving_back h)

theorem norm_trans_apply (h : Lattice n) (ξ : Hilbert n μ) : ‖trans μ h ξ‖ = ‖ξ‖ :=
  Lp.norm_compMeasurePreserving ξ (measurePreserving_back h)

theorem norm_trans_le (h : Lattice n) : ‖trans μ h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [norm_trans_apply, one_mul]

theorem trans_mem_unitary (h : Lattice n) : trans μ h ∈ unitary (Op n μ) := by
  rw [Unitary.mem_iff, star_trans, ← trans_add, ← trans_add, neg_add_cancel, add_neg_cancel,
    trans_zero]
  exact ⟨rfl, rfl⟩

/-! ### Covariance -/

section Cov

variable [TopologicalSpace X] [ContinuousVAdd (Lattice n) X]

/-- The action on `C(X)`: `(α_h f)(x) = f(x - h)`. -/
def act (h : Lattice n) (f : C(X, ℂ)) : C(X, ℂ) :=
  ⟨fun x => f ((-h) +ᵥ x), f.continuous.comp (continuous_const_vadd _)⟩

@[simp] theorem act_apply (h : Lattice n) (f : C(X, ℂ)) (x : X) : act h f x = f ((-h) +ᵥ x) :=
  rfl

theorem act_zero (f : C(X, ℂ)) : act (0 : Lattice n) f = f := by ext x; simp

theorem act_add (h k : Lattice n) (f : C(X, ℂ)) : act (h + k) f = act h (act k f) := by
  ext x; simp [vadd_vadd, add_comm]

theorem act_mul (h : Lattice n) (f g : C(X, ℂ)) : act h (f * g) = act h f * act h g := rfl

theorem act_star (h : Lattice n) (f : C(X, ℂ)) : act h (star f) = star (act h f) := rfl

variable [OpensMeasurableSpace X] [CompactSpace X]

theorem trans_mul_mult (h : Lattice n) (f : C(X, ℂ)) :
    trans μ h * mult n μ f = mult n μ (act h f) * trans μ h := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_trans h (mult n μ f ξ), ae_back h (coeFn_mult f ξ),
    coeFn_mult (act h f) (trans μ h ξ), coeFn_trans h ξ] with q h1 h2 h3 h4
  change trans μ h (mult n μ f ξ) q = mult n μ (act h f) (trans μ h ξ) q
  rw [h1, h2, h3, h4]; rfl

variable (μ) in
/-- The monomial `f u_h`. -/
def mono (h : Lattice n) (f : C(X, ℂ)) : Op n μ := mult n μ f * trans μ h

theorem coeFn_mono (h : Lattice n) (f : C(X, ℂ)) (ξ : Hilbert n μ) :
    (mono μ h f ξ : X × Lattice n → ℂ) =ᵐ[productMeasure n μ]
      fun q => f q.1 * ξ (back h q) := by
  filter_upwards [coeFn_mult f (trans μ h ξ), coeFn_trans h ξ] with q h1 h2
  change mult n μ f (trans μ h ξ) q = _
  rw [h1, h2]

theorem mono_mul_mono (h k : Lattice n) (f g : C(X, ℂ)) :
    mono μ h f * mono μ k g = mono μ (h + k) (f * act h g) := by
  unfold mono
  rw [mult_mul, trans_add, mul_assoc, ← mul_assoc (trans μ h), trans_mul_mult]
  simp only [mul_assoc]

theorem star_mono (h : Lattice n) (f : C(X, ℂ)) :
    star (mono μ h f) = mono μ (-h) (act (-h) (star f)) := by
  unfold mono
  rw [star_mul, star_trans, ← mult_star, trans_mul_mult]

theorem mono_zero_left (f : C(X, ℂ)) : mono μ (0 : Lattice n) f = mult n μ f := by
  rw [mono, trans_zero, mul_one]

theorem mono_one (h : Lattice n) : mono μ h (1 : C(X, ℂ)) = trans μ h := by
  rw [mono, mult_one, one_mul]

theorem mono_add (h : Lattice n) (f g : C(X, ℂ)) :
    mono μ h (f + g) = mono μ h f + mono μ h g := by
  rw [mono, mult_add, add_mul]; rfl

theorem mono_smul (h : Lattice n) (r : ℂ) (f : C(X, ℂ)) :
    mono μ h (r • f) = r • mono μ h f := by
  rw [mono, mult_smul, smul_mul_assoc]; rfl

theorem mono_zero (h : Lattice n) : mono μ h (0 : C(X, ℂ)) = 0 := by
  rw [mono, mult_zero, zero_mul]

theorem norm_mono_le (h : Lattice n) (f : C(X, ℂ)) : ‖mono μ h f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => by
    change ‖mult n μ f (trans μ h ξ)‖ ≤ _
    calc _ ≤ ‖mult n μ f‖ * ‖trans μ h ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖f‖ * ‖ξ‖ := by
        rw [norm_trans_apply]
        exact mul_le_mul_of_nonneg_right (norm_mult_le f) (norm_nonneg _)

theorem ctrace_mono [IsFiniteMeasure μ] (h : Lattice n) (f : C(X, ℂ)) :
    ctrace (mono μ h f) = if h = 0 then ∫ x, f x ∂μ else 0 := by
  split_ifs with hh
  · rw [hh, mono_zero_left, ctrace_mult]
  · rw [ctrace_eq_integral]
    have : (fun x => mono μ h f (traceVec n μ) (x, 0)) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [ae_slice (coeFn_mono h f (traceVec n μ)) 0,
        ae_slice (ae_back h (isTraceVector_traceVec (n := n) (μ := μ))) 0] with x h1 h2
      rw [h1, h2]
      simp [back, hh]
    rw [integral_congr_ae this, integral_zero]

end Cov

end Trans

/-! ### Membership in the crossed product -/

section Member

variable [TopologicalSpace X] [AddAction (Lattice n) X]

theorem isClosed_crossedProduct : IsClosed (crossedProduct n μ : Set (Op n μ)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem mem_of_isMultiplication {f : C(X, ℂ)} {T : Op n μ} (h : IsMultiplication f T) :
    T ∈ crossedProduct n μ :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨f, h⟩))

theorem mem_of_isTranslation {h : Lattice n} {T : Op n μ} (hT : IsTranslation h T) :
    T ∈ crossedProduct n μ :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨h, hT⟩))

theorem tsum_mem_crossedProduct {ι : Type*} {T : ι → Op n μ}
    (h : ∀ i, T i ∈ crossedProduct n μ) : ∑' i, T i ∈ crossedProduct n μ :=
  tsum_mem isClosed_crossedProduct h

theorem trans_mem [SFinite μ] [Invariant n μ] (h : Lattice n) :
    trans μ h ∈ crossedProduct n μ :=
  mem_of_isTranslation (isTranslation_trans h)

variable [OpensMeasurableSpace X] [CompactSpace X]

theorem mult_mem (f : C(X, ℂ)) : mult n μ f ∈ crossedProduct n μ :=
  mem_of_isMultiplication (isMultiplication_mult f)

theorem mono_mem [SFinite μ] [Invariant n μ] [ContinuousVAdd (Lattice n) X] (h : Lattice n)
    (f : C(X, ℂ)) : mono μ h f ∈ crossedProduct n μ :=
  mul_mem (mult_mem f) (trans_mem h)

end Member

/-! ### Traciality -/

section Tracial

variable [TopologicalSpace X] [AddAction (Lattice n) X] [IsFiniteMeasure μ] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X] [OpensMeasurableSpace X] [CompactSpace X]

variable (n μ) in
/-- The span of the monomials `f u_h`. -/
def algSpan : Submodule ℂ (Op n μ) :=
  Submodule.span ℂ {T | ∃ h f, T = mono μ h f}

theorem mono_mem_algSpan (h : Lattice n) (f : C(X, ℂ)) : mono μ h f ∈ algSpan n μ :=
  Submodule.subset_span ⟨h, f, rfl⟩

theorem mul_mem_algSpan {S T : Op n μ} (hS : S ∈ algSpan n μ) (hT : T ∈ algSpan n μ) :
    S * T ∈ algSpan n μ := by
  induction hS using Submodule.span_induction with
  | mem S hS =>
    obtain ⟨h, f, rfl⟩ := hS
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨k, g, rfl⟩ := hT
      rw [mono_mul_mono]; exact mono_mem_algSpan _ _
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r _ _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h1
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul r _ _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h1

theorem star_mem_algSpan {S : Op n μ} (hS : S ∈ algSpan n μ) : star S ∈ algSpan n μ := by
  induction hS using Submodule.span_induction with
  | mem S hS =>
    obtain ⟨h, f, rfl⟩ := hS
    rw [star_mono]; exact mono_mem_algSpan _ _
  | zero => rw [star_zero (Op n μ)]; exact zero_mem _
  | add a b _ _ h1 h2 => rw [star_add (R := Op n μ) a b]; exact add_mem h1 h2
  | smul r _ _ h1 => rw [star_smul]; exact Submodule.smul_mem _ _ h1

theorem one_mem_algSpan : (1 : Op n μ) ∈ algSpan n μ := by
  rw [← mult_one, ← mono_zero_left]; exact mono_mem_algSpan _ _

variable (n μ) in
/-- The algebraic crossed product. -/
def algCrossed : StarSubalgebra ℂ (Op n μ) where
  carrier := algSpan n μ
  mul_mem' := mul_mem_algSpan
  add_mem' := add_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_algSpan
  star_mem' := star_mem_algSpan

theorem mem_closure_algSpan {T : Op n μ} (hT : T ∈ crossedProduct n μ) :
    T ∈ closure (algSpan n μ : Set (Op n μ)) := by
  have : crossedProduct n μ ≤ (algCrossed n μ).topologicalClosure := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
      (StarSubalgebra.isClosed_topologicalClosure _)
    rintro S (⟨f, hf⟩ | ⟨h, hh⟩)
    · rw [eq_mult hf, ← mono_zero_left]
      exact StarSubalgebra.le_topologicalClosure _ (mono_mem_algSpan _ _)
    · rw [eq_trans hh, ← mono_one]
      exact StarSubalgebra.le_topologicalClosure _ (mono_mem_algSpan _ _)
  exact this hT

/-- A closed property of all elements of the algebraic crossed product holds on the
crossed product. -/
theorem crossedProduct_induction {P : Op n μ → Prop} (hP : IsClosed {T | P T})
    (h : ∀ T ∈ algSpan n μ, P T) {T : Op n μ} (hT : T ∈ crossedProduct n μ) : P T :=
  closure_minimal h hP (mem_closure_algSpan hT)

theorem integral_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Lattice n)
    (F : X → E) : ∫ x, F (h +ᵥ x) ∂μ = ∫ x, F x ∂μ := by
  let e : X ≃ᵐ X :=
    { toFun := fun x => h +ᵥ x
      invFun := fun x => (-h) +ᵥ x
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      measurable_toFun := (Invariant.preserving (μ := μ) h).measurable
      measurable_invFun := (Invariant.preserving (μ := μ) (-h)).measurable }
  exact MeasurePreserving.integral_comp' (f := e) (Invariant.preserving h) F

theorem ctrace_mono_comm (h k : Lattice n) (f g : C(X, ℂ)) :
    ctrace (mono μ h f * mono μ k g) = ctrace (mono μ k g * mono μ h f) := by
  rw [mono_mul_mono, mono_mul_mono, ctrace_mono, ctrace_mono, add_comm k h]
  split_ifs with hk
  · obtain rfl : k = -h := eq_neg_of_add_eq_zero_right hk
    rw [← integral_vadd (μ := μ) (-h) fun x => (g * act (-h) f) x]
    congr 1; funext x
    simp [mul_comm]
  · rfl

theorem ctrace_comm_of_mem_algSpan {S T : Op n μ} (hS : S ∈ algSpan n μ)
    (hT : T ∈ algSpan n μ) : ctrace (S * T) = ctrace (T * S) := by
  induction hS using Submodule.span_induction with
  | mem S hS =>
    obtain ⟨h, f, rfl⟩ := hS
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨k, g, rfl⟩ := hT
      exact ctrace_mono_comm h k f g
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [mul_add, add_mul, ctrace_add, ctrace_add, h1, h2]
    | smul r _ _ h1 => rw [mul_smul_comm, smul_mul_assoc, ctrace_smul, ctrace_smul, h1]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [mul_add, add_mul, ctrace_add, ctrace_add, h1, h2]
  | smul r _ _ h1 => rw [mul_smul_comm, smul_mul_assoc, ctrace_smul, ctrace_smul, h1]

/-- Traciality of the complex trace on the crossed product. -/
theorem ctrace_comm {S T : Op n μ} (hS : S ∈ crossedProduct n μ)
    (hT : T ∈ crossedProduct n μ) : ctrace (S * T) = ctrace (T * S) := by
  have hc := continuous_ctrace (n := n) (μ := μ)
  refine crossedProduct_induction (P := fun S => ctrace (S * T) = ctrace (T * S))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun S hS => ?_) hS
  exact crossedProduct_induction (P := fun T => ctrace (S * T) = ctrace (T * S))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun T hT => ctrace_comm_of_mem_algSpan hS hT) hT

/-- Traciality of `τ_μ` on the crossed product. -/
theorem trace_comm {S T : Op n μ} (hS : S ∈ crossedProduct n μ)
    (hT : T ∈ crossedProduct n μ) :
    trace (traceVec n μ) (S * T) = trace (traceVec n μ) (T * S) := by
  rw [trace_eq_re, trace_eq_re, ctrace_comm hS hT]

theorem norm_star_apply_traceVec {T : Op n μ} (hT : T ∈ crossedProduct n μ) :
    ‖(star T) (traceVec n μ)‖ = ‖T (traceVec n μ)‖ := by
  have h := ctrace_comm (star_mem hT) hT
  have h2 := ctrace_star_mul_self (star T)
  rw [star_star] at h2
  rw [ctrace_star_mul_self, h2] at h
  have h3 : ‖T (traceVec n μ)‖ ^ 2 = ‖(star T) (traceVec n μ)‖ ^ 2 := by exact_mod_cast h
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3).symm

end Tracial

/-! ### The trace range -/

section Range

variable [TopologicalSpace X] [AddAction (Lattice n) X] [IsFiniteMeasure μ]

/-- The trace of a projection matrix over the crossed product, indexed by any finite type,
lies in `traceRange`. -/
theorem mem_traceRange {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι (Op n μ))
    (hmem : ∀ i j, p i j ∈ crossedProduct n μ) (hp : IsStarProjection p) :
    ∑ i, trace (traceVec n μ) (p i i) ∈ traceRange n μ := by
  let e := Fintype.equivFin ι
  refine AddSubgroup.subset_closure ⟨Fintype.card ι, p.submatrix e.symm e.symm, traceVec n μ,
    isTraceVector_traceVec, fun i j => hmem _ _, ⟨?_, ?_⟩, ?_⟩
  · change _ * _ = _
    rw [Matrix.submatrix_mul_equiv, hp.isIdempotentElem.eq]
  · change star _ = _
    have : star (p.submatrix e.symm e.symm) = (star p).submatrix e.symm e.symm := rfl
    rw [this, hp.isSelfAdjoint.star_eq]
  · exact (e.symm.sum_comp fun i => trace (traceVec n μ) (p i i)).symm

theorem mem_traceRange_single {T : Op n μ} (hmem : T ∈ crossedProduct n μ)
    (hT : IsStarProjection T) : trace (traceVec n μ) T ∈ traceRange n μ := by
  have := mem_traceRange (ι := Unit) (Matrix.of fun _ _ => T) (fun _ _ => hmem) ⟨?_, ?_⟩
  · simpa using this
  · ext1 i j; simpa [Matrix.mul_apply] using hT.isIdempotentElem.eq
  · ext1 i j; simpa using hT.isSelfAdjoint.star_eq

end Range

section Freq

variable [TopologicalSpace X] [CompactSpace X]

/-- The indicator of a clopen set as a continuous complex function. -/
def clopenInd (U : Set X) (hU : IsClopen U) : C(X, ℂ) := by
  classical
  exact ⟨U.indicator fun _ => 1, hU.continuous_indicator continuous_const⟩

theorem clopenInd_apply (U : Set X) (hU : IsClopen U) (x : X) :
    clopenInd U hU x = U.indicator (fun _ => (1 : ℂ)) x := by
  classical
  rfl

theorem isClopen_fiber (f : C(X, ℤ)) (k : ℤ) : IsClopen {x | f x = k} :=
  (isClopen_discrete ({k} : Set ℤ)).preimage f.continuous

theorem finite_range_int (f : C(X, ℤ)) : (Set.range f).Finite :=
  (isCompact_range f.continuous).finite_of_discrete

variable [BorelSpace X] [IsFiniteMeasure μ]

/-- The integral of a continuous integer valued function, as a combination of measures of
clopen sets. -/
theorem integral_int_eq_sum (f : C(X, ℤ)) :
    ∫ x, (f x : ℝ) ∂μ = ∑ k ∈ (finite_range_int f).toFinset, (k : ℝ) * μ.real {x | f x = k} := by
  have h : (fun x => (f x : ℝ)) = fun x => ∑ k ∈ (finite_range_int f).toFinset,
      ({x | f x = k} : Set X).indicator (fun _ => (k : ℝ)) x := by
    funext x
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro k _ hk; simp [Set.indicator, Ne.symm hk]
    · intro hx; exact absurd (by simp) hx
  rw [h, integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator_const _ (isClopen_fiber f k).isOpen.measurableSet, smul_eq_mul,
      mul_comm]
  · intro k _
    exact (integrable_const _).indicator (isClopen_fiber f k).isOpen.measurableSet

/-- To contain the frequency module it suffices to contain the measures of clopen sets. -/
theorem frequencyModule_le {A : AddSubgroup ℝ}
    (h : ∀ U : Set X, IsClopen U → μ.real U ∈ A) : frequencyModule μ ≤ A := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨f, rfl⟩
  rw [integral_int_eq_sum]
  refine sum_mem fun k _ => ?_
  rw [← zsmul_eq_mul]
  exact zsmul_mem (h _ (isClopen_fiber f k)) k

variable [AddAction (Lattice n) X]

theorem measure_mem_traceRange {U : Set X} (hU : IsClopen U) : μ.real U ∈ traceRange n μ := by
  have hp : IsStarProjection (clopenInd U hU) := by
    constructor
    · ext x
      change clopenInd U hU x * clopenInd U hU x = clopenInd U hU x
      rw [clopenInd_apply]; by_cases hx : x ∈ U <;> simp [hx]
    · ext x
      change star (clopenInd U hU x) = clopenInd U hU x
      rw [clopenInd_apply]; by_cases hx : x ∈ U <;> simp [hx]
  have := mem_traceRange_single (mult_mem (n := n) (μ := μ) (clopenInd U hU))
    (hp.map (multHom n μ))
  convert this using 1
  rw [trace_eq_re, ctrace_mult]
  simp only [clopenInd_apply]
  rw [integral_indicator_const _ hU.isOpen.measurableSet]
  simp

/-- `μ(C(X, ℤ)) ⊆ τ_μ(K₀(C(X) ⋊ ℤⁿ))`. -/
theorem frequencyModule_le_traceRange : frequencyModule μ ≤ traceRange n μ :=
  frequencyModule_le fun _ hU => measure_mem_traceRange hU

end Freq

end

end GapLabelling.Oper
end
