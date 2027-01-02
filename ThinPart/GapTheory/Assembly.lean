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

set_option linter.all false

/-!
# Numerical assembly of the power saving

The last step of the proof of Theorem 1.1 (Section 7), stated for an abstract family of
instances.  `vol i` is the covolume, `deg i` the degree of the trace field, `iso i` says that the
defining group is isotropic, `thin i R` is the volume of the set of points moved by at most `R`
by a nontrivial element, and `tr i R` is the partial trace over good elements.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Real

/-- For `a < b` and any constant `C`, `C * V ^ a ≤ V ^ b` for all large `V`. -/
theorem eventually_mul_rpow_le (C : ℝ) {a b : ℝ} (h : a < b) :
    ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ V : ℝ, V₀ ≤ V → C * V ^ a ≤ V ^ b := by
  have hpos : 0 < b - a := sub_pos.2 h
  set M := max C 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_max_left _ _
  refine ⟨exp (log M / (b - a)), ?_, ?_⟩
  · exact one_le_exp (div_nonneg (log_nonneg hM1) hpos.le)
  · intro V hV
    have hV1 : 1 ≤ V := le_trans (one_le_exp (div_nonneg (log_nonneg hM1) hpos.le)) hV
    have hV0 : 0 < V := lt_of_lt_of_le one_pos hV1
    have hlog : log M / (b - a) ≤ log V := by
      rw [← log_exp (log M / (b - a))]
      exact log_le_log (exp_pos _) hV
    have h1 : M ≤ V ^ (b - a) := by
      rw [rpow_def_of_pos hV0, ← exp_log (lt_of_lt_of_le one_pos hM1)]
      apply exp_le_exp.2
      rw [div_le_iff₀ hpos] at hlog
      exact hlog
    calc C * V ^ a ≤ V ^ (b - a) * V ^ a :=
          mul_le_mul_of_nonneg_right (hCM.trans h1) (rpow_nonneg hV0.le _)
      _ = V ^ b := by rw [← rpow_add hV0]; ring_nf

/-- `exp (c * log V) * V ^ a = V ^ (c + a)`. -/
theorem exp_mul_log_mul_rpow {V : ℝ} (hV : 0 < V) (c a : ℝ) :
    exp (c * log V) * V ^ a = V ^ (c + a) := by
  rw [rpow_def_of_pos hV, rpow_def_of_pos hV, ← exp_add]; ring_nf

/-- **Assembly of Theorem 1.1.**  The trace bound of Proposition 7.1, the reduction of
Theorem 2.8 and the bound of Corollary 2.9 give the power saving. -/
theorem power_saving_of_bounds {ι : Type*} (vol deg : ι → ℝ) (iso : ι → Prop)
    (thin tr : ι → ℝ → ℝ)
    {C₁ α₀ C₂ δ C₃ c η D₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (hα₀ : 0 < α₀) (hC₂ : 0 ≤ C₂) (hδ : 0 < δ) (hc : 0 < c) (hη : 0 < η)
    (hdeg : ∀ i, 0 ≤ deg i)
    (hmono : ∀ i, Monotone (thin i))
    (htr : ∀ i R, 0 ≤ R → tr i R ≤ exp (C₁ * (R + deg i)) * vol i ^ (1 - α₀))
    (hred : ∀ i R L, 0 ≤ R → 1 ≤ L → thin i R ≤ tr i (C₂ * (R + L)) + C₂ * exp (-δ * L) * vol i)
    (hiso : ∀ i, iso i → deg i ≤ D₀)
    (haniso : ∀ i, ¬ iso i → thin i (η * deg i) ≤ C₃ * exp (-c * deg i) * vol i) :
    ∃ α β V₀ : ℝ, 0 < α ∧ 0 < β ∧ 0 < V₀ ∧
      ∀ i, V₀ ≤ vol i → thin i (β * log (vol i)) ≤ vol i ^ (1 - α) := by
  -- constants
  set A₁ := C₁ + 1 with hA₁
  set A₂ := C₂ + 1 with hA₂
  have hA₁p : 0 < A₁ := by positivity
  have hA₂p : 0 < A₂ := by positivity
  set K := 4 * A₁ / α₀ with hK
  have hKp : 0 < K := by positivity
  have hCK : C₁ ≤ α₀ / 4 * K := by
    have : α₀ / 4 * K = A₁ := by rw [hK]; field_simp
    rw [this, hA₁]; linarith
  set β := min (η / K) (α₀ / (8 * A₁ * A₂)) with hβ
  have hβp : 0 < β := lt_min (by positivity) (by positivity)
  have hβ1 : β ≤ η / K := min_le_left _ _
  have hβ2 : β ≤ α₀ / (8 * A₁ * A₂) := min_le_right _ _
  have hβC : C₁ * (C₂ * (β + β)) ≤ α₀ / 4 := by
    rw [le_div_iff₀ (by positivity)] at hβ2
    have h1 : C₁ * C₂ ≤ A₁ * A₂ := mul_le_mul (by linarith) (by linarith) hC₂ hA₁p.le
    have h2 : C₁ * C₂ * β ≤ A₁ * A₂ * β := mul_le_mul_of_nonneg_right h1 hβp.le
    nlinarith
  set γ := min (α₀ / 2) (min (δ * β) (c / K)) with hγ
  have hγp : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hγ1 : γ ≤ α₀ / 2 := min_le_left _ _
  have hγ2 : γ ≤ δ * β := (min_le_right _ _).trans (min_le_left _ _)
  have hγ3 : γ ≤ c / K := (min_le_right _ _).trans (min_le_right _ _)
  set B := exp (C₁ * max D₀ 0) + C₂ + max C₃ 0 with hB
  have hB0 : 0 ≤ max C₃ 0 := le_max_right _ _
  have hE : 0 < exp (C₁ * max D₀ 0) := exp_pos _
  obtain ⟨V₁, hV₁, hV₁'⟩ := eventually_mul_rpow_le B (a := 1 - γ) (b := 1 - γ / 2) (by linarith)
  refine ⟨γ / 2, β, max V₁ (exp (1 / β)), by positivity, hβp,
    lt_of_lt_of_le one_pos (hV₁.trans (le_max_left _ _)), ?_⟩
  intro i hi
  set V := vol i with hVdef
  have hVa : V₁ ≤ V := (le_max_left _ _).trans hi
  have hVb : exp (1 / β) ≤ V := (le_max_right _ _).trans hi
  have hV1 : 1 ≤ V := hV₁.trans hVa
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV1
  set l := log V with hl
  have hl0 : 0 ≤ l := log_nonneg hV1
  have hR1 : 1 ≤ β * l := by
    have : 1 / β ≤ l := by rw [hl, ← log_exp (1 / β)]; exact log_le_log (exp_pos _) hVb
    rw [div_le_iff₀ hβp] at this; linarith
  have hR0 : 0 ≤ β * l := by linarith
  have hVl : V = exp l := (exp_log hV0).symm
  have hpow : ∀ e, V ^ e = exp (e * l) := fun e => by rw [rpow_def_of_pos hV0, mul_comm]
  have hmonoexp : ∀ e, γ ≤ e → exp ((1 - e) * l) ≤ V ^ (1 - γ) := fun e he => by
    rw [hpow]; exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hl0)
  refine le_trans ?_ (hV₁' V hVa)
  have hP0 : 0 ≤ V ^ (1 - γ) := rpow_nonneg hV0.le _
  have hd := hdeg i
  by_cases hcase : l < K * deg i ∧ ¬ iso i
  · obtain ⟨hlt, hni⟩ := hcase
    have hle : β * l ≤ η * deg i := by
      calc β * l ≤ (η / K) * (K * deg i) := mul_le_mul hβ1 hlt.le hl0 (by positivity)
        _ = η * deg i := by field_simp
    refine (hmono i hle).trans ((haniso i hni).trans ?_)
    have hcd : c / K * l ≤ c * deg i := by
      have : l / K ≤ deg i := by rw [div_le_iff₀ hKp]; linarith
      calc c / K * l = c * (l / K) := by ring
        _ ≤ c * deg i := mul_le_mul_of_nonneg_left this hc.le
    have h3 : exp (-c * deg i) * V ≤ V ^ (1 - γ) := by
      refine le_trans ?_ (hmonoexp _ hγ3)
      rw [hVl, ← exp_add]; apply exp_le_exp.2; linarith
    calc C₃ * exp (-c * deg i) * V = C₃ * (exp (-c * deg i) * V) := by ring
      _ ≤ max C₃ 0 * (exp (-c * deg i) * V) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ B * V ^ (1 - γ) := mul_le_mul (by rw [hB]; linarith) h3 (by positivity) (by positivity)
  · -- the generic case
    have hdl : C₁ * deg i ≤ C₁ * max D₀ 0 + α₀ / 4 * l := by
      by_cases hiso' : iso i
      · have : C₁ * deg i ≤ C₁ * max D₀ 0 :=
          mul_le_mul_of_nonneg_left ((hiso i hiso').trans (le_max_left _ _)) hC₁
        have : 0 ≤ α₀ / 4 * l := by positivity
        linarith
      · have hge : K * deg i ≤ l := by
          by_contra h; exact hcase ⟨not_le.1 h, hiso'⟩
        have : 0 ≤ C₁ * max D₀ 0 := mul_nonneg hC₁ (le_max_right _ _)
        have h4 : C₁ * deg i ≤ α₀ / 4 * K * deg i := mul_le_mul_of_nonneg_right hCK hd
        have h5 : α₀ / 4 * (K * deg i) ≤ α₀ / 4 * l :=
          mul_le_mul_of_nonneg_left hge (by positivity)
        linarith
    have hfirst : tr i (C₂ * (β * l + β * l)) ≤ exp (C₁ * max D₀ 0) * V ^ (1 - γ) := by
      refine (htr i _ (by positivity)).trans ?_
      rw [hpow, ← exp_add, hpow, ← exp_add]
      apply exp_le_exp.2
      have h6 : C₁ * (C₂ * (β + β)) * l ≤ α₀ / 4 * l := mul_le_mul_of_nonneg_right hβC hl0
      have h7 : γ * l ≤ α₀ / 2 * l := mul_le_mul_of_nonneg_right hγ1 hl0
      nlinarith
    have hsecond : C₂ * exp (-δ * (β * l)) * V ≤ C₂ * V ^ (1 - γ) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hmonoexp _ hγ2)) hC₂
      rw [hVl, ← exp_add]; apply exp_le_exp.2; apply le_of_eq; ring
    refine (hred i _ _ hR0 hR1).trans ?_
    have : 0 ≤ max C₃ 0 * V ^ (1 - γ) := mul_nonneg hB0 hP0
    rw [hB]; nlinarith

end GapTheory
