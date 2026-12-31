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

public import Fried.Defs.Statements
public import Fried.Core.Conjugates

/-! Later variants of the definition of a bi-Perron number and their relation to `IsBiPerron`. -/

@[expose] public section


set_option linter.all false

namespace Fried.Full.Variants
open Fried.Core Polynomial IntermediateField

theorem eq_pm_of_real {z : ℂ} {r : ℝ} (hr : 0 < r) (him : z.im = 0) (hn : ‖z‖ = r) :
    z = (r : ℂ) ∨ z = ((-r : ℝ) : ℂ) := by
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hz, Complex.norm_real, Real.norm_eq_abs] at hn
  rcases abs_eq hr.le |>.1 hn with h | h
  · left; rw [hz, h]
  · right; rw [hz, h]

theorem im_eq_zero_of_conj {z : ℂ} (h : starRingEnd ℂ z = z) : z.im = 0 := by
  have := congrArg Complex.im h
  simp at this; linarith

/-- Closed-annulus variant (Do–Schmidt, Baik–Rafiqi–Wu): a Perron unit whose
conjugates all have modulus at least `1/x`, with no uniqueness clause. -/
def ClosedHyp (x : ℝ) : Prop :=
  1 < x ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ ∧
    ∀ z : ℂ, Fried.IsConj x z → x⁻¹ ≤ ‖z‖ ∧ (z ≠ (x : ℂ) → ‖z‖ < x)

noncomputable abbrev Qb := algebraicClosure ℚ ℂ

noncomputable def mkQ {x : ℝ} (hx : IsIntegral ℚ x) {z : ℂ} (hz : Fried.IsConj x z) : Qb :=
  ⟨z, mem_algebraicClosure_iff'.2 (isConj_isIntegral hx hz)⟩

theorem aeval_Qb (a : Qb) (p : ℚ[X]) : aeval a p = 0 ↔ aeval (a : ℂ) p = 0 := by
  have := aeval_algHom_apply (algebraicClosure ℚ ℂ).val a p
  change aeval (a : ℂ) p = ((aeval a p : Qb) : ℂ) at this
  rw [this]; simp

/-- A nonreal conjugate of a Perron number cannot have modulus `1/x`. -/
theorem no_nonreal_inner {x : ℝ} (h : IsPerron x) {z : ℂ} (hz : Fried.IsConj x z) (hn : ‖z‖ = x⁻¹)
    (hne : starRingEnd ℂ z ≠ z) : False := by
  have hq : IsIntegral ℚ x := h.2.1.tower_top
  have h0 : 0 < x := by linarith [h.1]
  let a : Qb := mkQ hq (isConj_self x)
  let b : Qb := mkQ hq hz
  let c : Qb := mkQ hq (isConj_conj hz)
  have hrel : b * c * a ^ 2 = 1 := by
    apply Subtype.ext
    change z * starRingEnd ℂ z * (x : ℂ) ^ 2 = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    have : x⁻¹ ^ 2 * x ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0.ne', one_pow]
    exact_mod_cast this
  have hmin : minpoly ℚ a = minpoly ℚ x := by
    rw [IntermediateField.minpoly_eq]
    exact ((isConj_iff_minpoly_eq hq).1 (isConj_self x)).symm
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (x := b) (y := a)
    (Algebra.IsAlgebraic.isAlgebraic a) (by rw [hmin, aeval_Qb]; exact hz)
  have hcj : ∀ d : Qb, Fried.IsConj x d → Fried.IsConj x (σ d) := fun d hd => by
    have := (aeval_Qb d _).2 hd
    rw [Fried.IsConj, ← aeval_Qb]
    change aeval (σ.toAlgHom d) _ = 0
    rw [aeval_algHom_apply, this, map_zero]
  have le : ∀ d : Qb, Fried.IsConj x d → ‖(d : ℂ)‖ ≤ x := fun d hd => by
    by_cases e : (d : ℂ) = x
    · rw [e, norm_ofReal_of_pos h0]
    · exact (h.2.2 _ hd e).le
  have eqx : ∀ d : Qb, Fried.IsConj x d → x ≤ ‖(d : ℂ)‖ → (d : ℂ) = x := fun d hd hl => by
    by_contra e; exact absurd (h.2.2 _ hd e) (not_lt.2 hl)
  have hb := hcj b hz
  have hc := hcj c (isConj_conj hz)
  have hrel' := congrArg (fun d : Qb => ‖((σ d : Qb) : ℂ)‖) hrel
  simp only [map_mul, map_pow, map_one, hσ, IntermediateField.coe_mul, norm_mul, norm_pow] at hrel'
  have hbz : ‖(b : ℂ)‖ = x⁻¹ := hn
  push_cast at hrel'
  rw [norm_pow, hbz, norm_one] at hrel'
  have l1 := le _ hb
  have l2 := le _ hc
  have n1 := norm_nonneg ((σ b : Qb) : ℂ)
  have n2 := norm_nonneg ((σ c : Qb) : ℂ)
  have prod : x ^ 2 = ‖((σ b : Qb) : ℂ)‖ * ‖((σ c : Qb) : ℂ)‖ := by
    field_simp at hrel'; linarith
  have e1 := eqx _ hb (by nlinarith)
  have e2 := eqx _ hc (by nlinarith)
  exact hne (congrArg Subtype.val (σ.injective (Subtype.ext (e2.trans e1.symm))))

/-- The closed-annulus variant defines the same numbers as `IsBiPerron`. -/
theorem closed_iff (x : ℝ) : ClosedHyp x ↔ IsBiPerron x := by
  constructor
  · rintro ⟨h1, h2, h3, hb⟩
    have h0 : 0 < x := by linarith
    have hp : IsPerron x := ⟨h1, h2, fun z hz => (hb z hz).2⟩
    refine ⟨h1, h2, h3, fun z hz hne => ?_⟩
    obtain ⟨lo, hi⟩ := hb z hz
    rcases lt_or_eq_of_le lo with lo | lo
    · exact Or.inr (Or.inr ⟨lo, hi hne⟩)
    · have him : z.im = 0 := im_eq_zero_of_conj (by
        by_contra e; exact no_nonreal_inner hp hz lo.symm e)
      rcases eq_pm_of_real (inv_pos.2 h0) him lo.symm with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, fun z hz =>
      ⟨(IsBiPerron.norm_bounds h hz).1, (IsBiPerron.isPerron h).2.2 z hz⟩⟩

/-- Narrow variant (Strenner, Yazdi, Margalit): only `+1/x` is excepted. -/
def NarrowHyp (x : ℝ) : Prop :=
  1 < x ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ ∧
    ∀ z : ℂ, Fried.IsConj x z → z ≠ (x : ℂ) → z = ((x⁻¹ : ℝ) : ℂ) ∨ (x⁻¹ < ‖z‖ ∧ ‖z‖ < x)

/-- On the narrow class Theorem 1 gives the form without powers: `x` itself is realized. -/
theorem realizes_of_narrowHyp (T : ∀ lam : ℝ, IsBiPerron lam → Realizes (mu lam)) {x : ℝ} (h : NarrowHyp x) :
    Realizes x := by
  have hb : IsBiPerron x := ⟨h.1, h.2.1, h.2.2.1, fun z hz hne =>
    (h.2.2.2 z hz hne).imp_right Or.inr⟩
  have h0 := IsBiPerron.pos hb
  have hn : ¬ Fried.IsConj x ((-x⁻¹ : ℝ) : ℂ) := fun hc => by
    have hne : (((-x⁻¹ : ℝ) : ℂ)) ≠ (x : ℂ) := fun e => by
      have := Complex.ofReal_injective e; have := inv_pos.2 h0; linarith
    rcases h.2.2.2 _ hc hne with e | ⟨e, -⟩
    · have := Complex.ofReal_injective e; have := inv_pos.2 h0; linarith
    · rw [Complex.ofReal_neg, norm_neg, norm_ofReal_of_pos (inv_pos.2 h0)] at e
      exact lt_irrefl _ e
  simpa [mu_of_not hn] using T x hb

end Fried.Full.Variants
