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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Sh.Spec
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Finite combinations of translates -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Sh

noncomputable section

open Finset MeasureTheory Complex

/-- The character `e^{i⟨ξ, v⟩}`. -/
def ch (ξ v : Pl) : ℂ := exp (inner ℝ ξ v * I)

theorem ch_add (ξ v w : Pl) : ch ξ (v + w) = ch ξ v * ch ξ w := by
  simp only [ch, inner_add_right, ofReal_add, add_mul, exp_add]

theorem ch_zero (ξ : Pl) : ch ξ 0 = 1 := by simp [ch]

theorem ch_zero_left (v : Pl) : ch 0 v = 1 := by simp [ch]

theorem norm_ch (ξ v : Pl) : ‖ch ξ v‖ = 1 := norm_exp_ofReal_mul_I _

theorem conj_ch (ξ v : Pl) : (starRingEnd ℂ) (ch ξ v) = ch ξ (-v) := by
  rw [ch, ch, ← exp_conj]; simp

theorem cont_ch (v : Pl) : Continuous fun ξ ↦ ch ξ v := by unfold ch; fun_prop

/-- A finite combination of translates. -/
abbrev Cb := List (Pl × ℝ)

namespace Cb

/-- The multiplier. -/
def mul (c : Cb) (ξ : Pl) : ℂ := (c.map fun p ↦ (p.2 : ℂ) * ch ξ p.1).sum

@[simp] theorem mul_nil (ξ : Pl) : mul [] ξ = 0 := rfl
@[simp] theorem mul_cons (p : Pl × ℝ) (c : Cb) (ξ : Pl) :
    mul (p :: c) ξ = p.2 * ch ξ p.1 + mul c ξ := rfl

theorem mul_append (c c' : Cb) (ξ : Pl) : mul (c ++ c') ξ = mul c ξ + mul c' ξ := by
  simp [mul]

theorem cont_mul (c : Cb) : Continuous (mul c) := by
  induction c with
  | nil => exact continuous_const
  | cons p c ih => exact (continuous_const.mul (cont_ch p.1)).add ih

/-- Total absolute weight. -/
def wt (c : Cb) : ℝ := (c.map fun p ↦ |p.2|).sum

theorem norm_mul_le (c : Cb) (ξ : Pl) : ‖mul c ξ‖ ≤ wt c := by
  induction c with
  | nil => simp [wt]
  | cons p c ih =>
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    simp [norm_ch]

/-- Composition. -/
def comp (c c' : Cb) : Cb := c.flatMap fun p ↦ c'.map fun q ↦ (p.1 + q.1, p.2 * q.2)

theorem mul_shift (p : Pl × ℝ) (c : Cb) (ξ : Pl) :
    mul (c.map fun q ↦ (p.1 + q.1, p.2 * q.2)) ξ = p.2 * ch ξ p.1 * mul c ξ := by
  induction c with
  | nil => simp
  | cons q c ih => simp only [List.map_cons, mul_cons, ih, ch_add, ofReal_mul]; ring

theorem mul_comp (c c' : Cb) (ξ : Pl) : mul (comp c c') ξ = mul c ξ * mul c' ξ := by
  induction c with
  | nil => simp [comp]
  | cons p c ih =>
    rw [comp, List.flatMap_cons, mul_append, mul_shift, ← comp, ih, mul_cons]; ring

/-- Scaling. -/
def sc (a : ℝ) (c : Cb) : Cb := c.map fun q ↦ (q.1, a * q.2)

theorem mul_sc (a : ℝ) (c : Cb) (ξ : Pl) : mul (sc a c) ξ = a * mul c ξ := by
  induction c with
  | nil => simp [sc]
  | cons q c ih =>
    simp only [sc, List.map_cons, mul_cons, ofReal_mul] at ih ⊢; rw [ih]; ring

theorem mul_sub (c c' : Cb) (ξ : Pl) : mul (c ++ sc (-1) c') ξ = mul c ξ - mul c' ξ := by
  rw [mul_append, mul_sc]; push_cast; ring

end Cb

namespace Rep

variable {E : Type} [AddCommGroup E] [Module ℝ E] (R : PRep E)

/-- Apply a combination to a vector. -/
def ev (x : E) (c : Cb) : E := (c.map fun p ↦ p.2 • R.tr p.1 x).sum

@[simp] theorem ev_nil (x : E) : R.ev x [] = 0 := rfl
@[simp] theorem ev_cons (x : E) (p : Pl × ℝ) (c : Cb) :
    R.ev x (p :: c) = p.2 • R.tr p.1 x + R.ev x c := rfl

theorem ev_append (x : E) (c c' : Cb) : R.ev x (c ++ c') = R.ev x c + R.ev x c' := by simp [ev]

theorem ev_sc (x : E) (a : ℝ) (c : Cb) : R.ev x (Cb.sc a c) = a • R.ev x c := by
  induction c with
  | nil => simp [Cb.sc]
  | cons q c ih =>
    simp only [Cb.sc, List.map_cons, ev_cons] at ih ⊢; rw [ih, smul_add, mul_smul]

theorem ev_sub (x : E) (c c' : Cb) : R.ev x (c ++ Cb.sc (-1) c') = R.ev x c - R.ev x c' := by
  rw [ev_append, ev_sc, neg_one_smul, sub_eq_add_neg]

theorem ev_shift (x : E) (p : Pl × ℝ) (c : Cb) :
    R.ev x (c.map fun q ↦ (p.1 + q.1, p.2 * q.2)) = p.2 • R.tr p.1 (R.ev x c) := by
  induction c with
  | nil => simp [tr]
  | cons q c ih =>
    simp only [List.map_cons, ev_cons, ih, tr_add, mul_smul, smul_add]
    simp [tr]

theorem ev_comp (x : E) (c c' : Cb) : R.ev x (Cb.comp c c') = R.ev (R.ev x c') c := by
  induction c with
  | nil => rfl
  | cons p c ih => rw [Cb.comp, List.flatMap_cons, ev_append, ev_shift, ← Cb.comp, ih, ev_cons]

theorem ev_one (x : E) : R.ev x [(0, 1)] = x := by simp [tr_zero]

variable {R}

theorem int_bdd {μ : Measure Pl} [IsFiniteMeasure μ] {f : Pl → ℂ} (hf : Continuous f) (C : ℝ)
    (h : ∀ ξ, ‖f ξ‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)

theorem int_mul (μ : Measure Pl) [IsFiniteMeasure μ] (c c' : Cb) :
    Integrable (fun ξ ↦ Cb.mul c ξ * (starRingEnd ℂ) (Cb.mul c' ξ)) μ :=
  int_bdd ((Cb.cont_mul c).mul (continuous_conj.comp (Cb.cont_mul c'))) (Cb.wt c * Cb.wt c')
    fun ξ ↦ by
      rw [norm_mul, norm_conj]
      exact mul_le_mul (Cb.norm_mul_le _ _) (Cb.norm_mul_le _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (Cb.norm_mul_le c ξ))

theorem int_ch_mul (μ : Measure Pl) [IsFiniteMeasure μ] (p : Pl × ℝ) (c' : Cb) :
    Integrable (fun ξ ↦ (p.2 : ℂ) * ch ξ p.1 * (starRingEnd ℂ) (Cb.mul c' ξ)) μ := by
  simpa using int_mul μ [p] c'

theorem ip_ev_aux (hc : R.Cont) (x : E) (p : Pl × ℝ) (c' : Cb) :
    R.ip (p.2 • R.tr p.1 x) (R.ev x c') =
      (∫ ξ, (p.2 : ℂ) * ch ξ p.1 * (starRingEnd ℂ) (Cb.mul c' ξ) ∂R.spec x).re := by
  induction c' with
  | nil => simp
  | cons q c' ih =>
    have e : ∀ ξ, (p.2 : ℂ) * ch ξ p.1 * (starRingEnd ℂ) (Cb.mul (q :: c') ξ) =
        ((p.2 * q.2 : ℝ) : ℂ) * ch ξ (p.1 - q.1) +
          (p.2 : ℂ) * ch ξ p.1 * (starRingEnd ℂ) (Cb.mul c' ξ) := fun ξ ↦ by
      rw [Cb.mul_cons, map_add, map_mul, conj_ofReal, conj_ch, sub_eq_add_neg, ch_add]
      push_cast; ring
    simp only [e]
    have hi : Integrable (fun ξ ↦ ((p.2 * q.2 : ℝ) : ℂ) * ch ξ (p.1 - q.1)) (R.spec x) :=
      (TauCeti.integrable_exp_inner_mul_I _).const_mul _
    rw [integral_add hi (int_ch_mul _ _ _), add_re, ← ih, integral_const_mul]
    have : ∫ ξ, ch ξ (p.1 - q.1) ∂R.spec x = R.cf x x (p.1 - q.1) :=
      congrFun (charFun_spec hc x) _
    rw [this, ← ofReal_mul, ofReal_re, ev_cons, map_add, ← ip_tr_tr]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

theorem ip_ev (hc : R.Cont) (x : E) (c c' : Cb) :
    R.ip (R.ev x c) (R.ev x c') =
      (∫ ξ, Cb.mul c ξ * (starRingEnd ℂ) (Cb.mul c' ξ) ∂R.spec x).re := by
  induction c with
  | nil => simp
  | cons p c ih =>
    simp only [Cb.mul_cons, add_mul]
    rw [integral_add (int_ch_mul _ _ _) (int_mul _ _ _), add_re, ← ih, ← ip_ev_aux hc, ev_cons]
    simp

theorem n2_ev (hc : R.Cont) (x : E) (c : Cb) :
    R.n2 (R.ev x c) = ∫ ξ, ‖Cb.mul c ξ‖ ^ 2 ∂R.spec x := by
  rw [n2, ip_ev hc]
  simp only [mul_conj, normSq_eq_norm_sq]
  rw [integral_complex_ofReal, ofReal_re]

end Rep

end

end LatticeDecay.Sh
end
