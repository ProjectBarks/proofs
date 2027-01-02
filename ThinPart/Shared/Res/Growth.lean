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

public import ThinPart.Shared.Res.Zeta

@[expose] public section

set_option linter.all false

/-!
# Growth of `ζ(1+u)` as `u → 0`

The excess `ψ = y θ - 1` of a theta series over the density of its lattice is nonnegative and
does not decrease under dilation. Hence its Mellin transform over `y ≤ 1` at `u` is at most
`O(1/u)` times its mass on `(1/2, 1]`, which is controlled by the Mellin transform at any fixed
`v`. Consequently `log ζ(1+u) ≤ log (C/u) + v log |disc| + C_v [K:ℚ]`.
-/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2000000

noncomputable section

namespace Shared.Res

open MeasureTheory Set Real Filter Topology Module NumberField NumberField.mixedEmbedding
  Shared.Zf
open scoped ENNReal

section abstract

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {y θ : X → ℝ} {κ : ℝ} {T : X → X}

/-- `∫ f`. -/
def li (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ := ∫⁻ x, .ofReal (f x) ∂μ

/-- A pointwise bound integrates. -/
theorem li_le {f g h : X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : Measurable g)
    (hle : ∀ᵐ x ∂μ, f x ≤ a * g x + b * h x) :
    li μ f ≤ .ofReal a * li μ g + .ofReal b * li μ h := by
  simp only [li, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_add_left (hg.ennreal_ofReal.const_mul _)]
  refine lintegral_mono_ae (hle.mono fun x hx => ?_)
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
  exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_add_le

theorem li_le' {f g : X → ℝ} {a : ℝ} (ha : 0 ≤ a) (hle : ∀ᵐ x ∂μ, f x ≤ a * g x) :
    li μ f ≤ .ofReal a * li μ g := by
  simp only [li, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hle.mono fun x hx => ?_)
  rw [← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal hx

/-- `t^(u-1)` on `(0,c]`. -/
def low (c u t : ℝ) : ℝ := if t ≤ c then t ^ (u - 1) else 0

theorem measurable_low (c u : ℝ) : Measurable (low c u) :=
  Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

theorem low_nonneg (c u : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ low c u t := by
  unfold low; split_ifs <;> positivity

theorem low_of_le {c u t : ℝ} (h : t ≤ c) : low c u t = t ^ (u - 1) := if_pos h
theorem low_of_lt {c u t : ℝ} (h : c < t) : low c u t = 0 := if_neg (not_le.2 h)

theorem li_low (hy : Measurable y) (hκ : 0 < κ) (uniform : ∀ t, μ {x | y x ≤ t} = .ofReal (κ * t))
    (pos : ∀ᵐ x ∂μ, 0 < y x) {u : ℝ} (hu : 0 < u) :
    li μ (fun x => low 1 u (y x)) = .ofReal (κ / u) := by
  have e := integral_rpow_of_uniform hy hκ.le uniform hu
  have e : ∫ x, low 1 u (y x) ∂μ = κ / u := e
  rw [← e, ofReal_integral_eq_lintegral_ofReal
    (.of_integral_ne_zero (by rw [e]; positivity)) (pos.mono fun x hx => low_nonneg 1 u hx)]
  rfl

theorem le_of_le_add_mul {I S : ℝ≥0∞} {c : ℝ} (hI : I ≠ ⊤) (hc : 0 ≤ c) (hc1 : c < 1)
    (h : I ≤ S + .ofReal c * I) : I ≤ .ofReal (1 / (1 - c)) * S := by
  have h1 : ENNReal.ofReal (1 - c) * I + .ofReal c * I ≤ S + .ofReal c * I := by
    rwa [← add_mul, ← ENNReal.ofReal_add (by linarith) hc, sub_add_cancel, ENNReal.ofReal_one,
      one_mul]
  have h2 := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI)).1 h1
  have h3 : 0 < 1 - c := sub_pos.2 hc1
  calc I = .ofReal (1 / (1 - c)) * (.ofReal (1 - c) * I) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          one_div_mul_cancel h3.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

theorem half_rpow_le {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) : (2 : ℝ) ^ (-u) ≤ 1 - u / 3 := by
  have hl : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  rw [rpow_def_of_pos two_pos, mul_neg, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have : 1 + u / 2 ≤ exp (log 2 * u) := by nlinarith [add_one_le_exp (log 2 * u)]
  nlinarith

/-- For `t ≥ 1/4` and `0 ≤ u - v + 1`, `t^u ≤ 4 t^v`. -/
theorem rpow_le_four {t u v : ℝ} (ht : 1 / 4 ≤ t) (huv : u ≤ v) (h1 : v - u ≤ 1) :
    t ^ u ≤ 4 * t ^ v := by
  have ht0 : 0 < t := by linarith
  have : 1 / 4 ≤ t ^ (v - u) := by
    rcases le_total 1 t with h | h
    · linarith [one_le_rpow h (sub_nonneg.2 huv)]
    · have := rpow_le_rpow_of_exponent_ge ht0 h h1
      rw [rpow_one] at this; linarith
  have e : t ^ v = t ^ u * t ^ (v - u) := by rw [← rpow_add ht0]; ring_nf
  rw [e]; nlinarith [rpow_pos_of_pos ht0 u]

/-- The Mellin transform `∫ (θ - 1) y^u`. -/
def mel (μ : Measure X) (y θ : X → ℝ) (u : ℝ) : ℝ≥0∞ := li μ fun x => (θ x - 1) * y x ^ u

/-- Hypotheses on a theta series. -/
structure Th (μ : Measure X) (y θ : X → ℝ) (κ : ℝ) (T : X → X) : Prop where
  my : Measurable y
  mθ : Measurable θ
  mT : Measurable T
  hκ : 0 < κ
  uniform : ∀ t, μ {x | y x ≤ t} = .ofReal (κ * t)
  near : ∀ᵐ x ∂μ, 0 < y x ∧ 1 ≤ θ x ∧ 1 ≤ y x * θ x ∧ y (T x) = 2 * y x ∧
      y x * θ x ≤ y (T x) * θ (T x) ∧ 1 ≤ θ (T x)
  dil : ∀ f : X → ℝ, Measurable f → 2 * li μ (fun x => f (T x)) = li μ f

namespace Th
variable (H : Th μ y θ κ T)
include H

theorem mF (w : ℝ) : Measurable fun x => (θ x - 1) * y x ^ w := by
  have := H.my; have := H.mθ; fun_prop

theorem mL (c w : ℝ) : Measurable fun x => low c w (y x) := (measurable_low c w).comp H.my

theorem mI (w : ℝ) : Measurable fun x => (y x * θ x - 1) * low (1 / 2) w (y x) :=
  ((H.my.mul H.mθ).sub measurable_const).mul (H.mL _ _)

theorem L {u : ℝ} (hu : 0 < u) : li μ (fun x => low 1 u (y x)) = .ofReal (κ / u) :=
  li_low H.my H.hκ H.uniform (H.near.mono fun _ h => h.1) hu

theorem dil' {g : X → ℝ} (hg : Measurable g) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a * li μ (fun x => g (T x)) = .ofReal (a / 2) * li μ g := by
  rw [← H.dil g hg, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ two_ne_zero]

theorem dens_le {v : ℝ} (hv0 : 0 < v) (hv : v ≤ 1) :
    ENNReal.ofReal κ ≤ .ofReal 2 * mel μ y θ v := by
  have hκ := H.hκ
  have h1 := li_le (μ := μ) (f := fun x => low 1 v (y x)) zero_le_one zero_le_one (H.mF v)
    (h := fun x => low 1 (v + 1) (y x)) (H.near.mono fun x h => by
      obtain ⟨h0, h1, h2, -⟩ := h
      simp only [one_mul]
      rcases le_or_gt (y x) 1 with ha | ha
      · rw [low_of_le ha, low_of_le ha, add_sub_cancel_right, rpow_sub_one h0.ne',
          div_le_iff₀ h0]
        nlinarith [mul_le_mul_of_nonneg_right h2 (rpow_nonneg h0.le v)]
      · rw [low_of_lt ha, low_of_lt ha, add_zero]
        exact mul_nonneg (sub_nonneg.2 h1) (rpow_nonneg h0.le v))
  simp only [ENNReal.ofReal_one, one_mul, H.L hv0, H.L (show 0 < v + 1 by linarith)] at h1
  have h2 : ENNReal.ofReal (κ / 2) + .ofReal (κ / (v + 1)) ≤
      mel μ y θ v + .ofReal (κ / (v + 1)) := by
    refine le_trans ?_ h1
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_add_div _ _ two_ne_zero (by positivity), div_le_div_iff₀ (by positivity) hv0]
    nlinarith [mul_le_mul_of_nonneg_left hv (mul_pos hκ hv0).le]
  have h3 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2
  calc ENNReal.ofReal κ = .ofReal 2 * .ofReal (κ / 2) := by
        rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
    _ ≤ _ := by gcongr

theorem exc_ne_top {u : ℝ} (hu : 0 < u) (fin : mel μ y θ u ≠ ⊤) :
    li μ (fun x => (y x * θ x - 1) * low (1 / 2) u (y x)) ≠ ⊤ := by
  have := li_le (μ := μ) (f := fun x => (y x * θ x - 1) * low (1 / 2) u (y x)) zero_le_one
    zero_le_one (H.mF u) (h := fun x => low 1 (u + 1) (y x)) (H.near.mono fun x h => by
      obtain ⟨h0, h1, h2, -⟩ := h
      simp only [one_mul]
      have := mul_nonneg (sub_nonneg.2 h1) (rpow_nonneg h0.le u)
      rcases le_or_gt (y x) (1 / 2) with ha | ha
      · rw [low_of_le ha, low_of_le (show y x ≤ 1 by linarith), add_sub_cancel_right,
          rpow_sub_one h0.ne']
        rw [mul_div_assoc', div_le_iff₀ h0]; nlinarith [rpow_nonneg h0.le u]
      · rw [low_of_lt ha, mul_zero]
        exact add_nonneg this (low_nonneg _ _ h0))
  rw [H.L (show 0 < u + 1 by linarith)] at this
  exact ne_top_of_le_ne_top (by unfold mel at fin; finiteness) this

theorem exc_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) (fin : mel μ y θ u ≠ ⊤) :
    li μ (fun x => (y x * θ x - 1) * low (1 / 2) u (y x)) ≤ .ofReal (48 / u) * mel μ y θ v := by
  set f : X → ℝ := fun x => (y x * θ x - 1) * low (1 / 2) u (y x) with hf
  set g : X → ℝ := fun x => (θ x - 1) * y x ^ v with hg
  set c : ℝ := 2 * (2 : ℝ) ^ (-u) with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 := li_le (μ := μ) (f := f) (g := fun x => g (T x)) (h := fun x => f (T x))
    (a := 32) (b := c) (by norm_num) hc0 ((H.mF v).comp H.mT) (H.near.mono fun x h => by
      obtain ⟨h0, h1, h2, h3, h4, h6⟩ := h
      have h5 : 0 < y (T x) := by rw [h3]; positivity
      have hψ : 0 ≤ y x * θ x - 1 := sub_nonneg.2 h2
      have hψ' : y x * θ x - 1 ≤ y (T x) * θ (T x) - 1 := by linarith
      have hg0 : 0 ≤ g (T x) := mul_nonneg (sub_nonneg.2 h6) (rpow_nonneg h5.le v)
      have hf0 : 0 ≤ f (T x) := mul_nonneg (hψ.trans hψ') (low_nonneg _ _ h5)
      simp only [hf] at *
      rcases le_or_gt (y x) (1 / 4) with ha | ha
      · rw [low_of_le (show y x ≤ 1 / 2 by linarith),
          low_of_le (show y (T x) ≤ 1 / 2 by rw [h3]; linarith)]
        have e : c * y (T x) ^ (u - 1) = y x ^ (u - 1) := by
          rw [h3, mul_rpow zero_le_two h0.le, ← mul_assoc, hc, mul_assoc 2, ← rpow_add two_pos,
            show -u + (u - 1) = -1 by ring, rpow_neg_one]
          norm_num
        refine le_add_of_nonneg_of_le (by positivity) ?_
        rw [mul_left_comm, e]
        exact mul_le_mul_of_nonneg_right hψ' (rpow_nonneg h0.le _)
      · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc0 hf0)
        rcases le_or_gt (y x) (1 / 2) with hb | hb
        · rw [low_of_le hb]
          have e1 : y x ^ (u - 1) ≤ 4 := by
            have := rpow_le_four (u := u - 1) (v := 0) ha.le (by linarith) (by linarith)
            simpa using this
          have e2 : 1 ≤ 4 * y (T x) ^ v := by
            have := rpow_le_four (t := y (T x)) (u := 0) (v := v) (by rw [h3]; linarith)
              (by linarith) (by linarith)
            simpa using this
          have e3 : y (T x) * θ (T x) - 1 ≤ θ (T x) - 1 := by
            have : y (T x) ≤ 1 := by rw [h3]; linarith
            nlinarith
          calc _ ≤ (θ (T x) - 1) * 4 := mul_le_mul (hψ'.trans e3) e1 (rpow_nonneg h0.le _)
                (by linarith)
            _ ≤ (θ (T x) - 1) * 4 * (4 * y (T x) ^ v) :=
                le_mul_of_one_le_right (by linarith) e2
            _ ≤ _ := by simp only [hg]; nlinarith
        · rw [low_of_lt hb, mul_zero]; positivity)
  rw [H.dil' (H.mF v) (by norm_num), H.dil' (H.mI u) hc0,
    show c / 2 = (2 : ℝ) ^ (-u) by rw [hc]; ring] at h1
  have hc1 := half_rpow_le hu (huv.trans hv)
  refine (le_of_le_add_mul (H.exc_ne_top hu fin) (by positivity) (by linarith) h1).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg zero_le_one (by linarith))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [show (48 : ℝ) / u = 1 / (u / 3) * (32 / 2) by field_simp; ring]
  gcongr
  linarith

/-- **Comparison of Mellin transforms.** -/
theorem mel_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) (fin : mel μ y θ u ≠ ⊤) :
    mel μ y θ u ≤ .ofReal (54 / u) * mel μ y θ v := by
  have hκ := H.hκ
  have h1 := li_le (μ := μ) (f := fun x => (θ x - 1) * y x ^ u) (a := 4) (b := 1)
    (by norm_num) zero_le_one (H.mF v)
    (h := fun x => (y x * θ x - 1) * low (1 / 2) u (y x) + low 1 u (y x))
    (H.near.mono fun x h => by
      obtain ⟨h0, h1, h2, -⟩ := h
      have := mul_nonneg (sub_nonneg.2 h1) (rpow_nonneg h0.le v)
      have := low_nonneg 1 u h0
      rw [one_mul]
      rcases le_or_gt (y x) (1 / 2) with ha | ha
      · rw [low_of_le ha, low_of_le (show y x ≤ 1 by linarith), rpow_sub_one h0.ne']
        have e : (y x * θ x - 1) * (y x ^ u / y x) + y x ^ u / y x =
            (θ x - 1) * y x ^ u + y x ^ u := by field_simp; ring
        rw [e]; linarith [rpow_nonneg h0.le u]
      · rw [low_of_lt ha, mul_zero, zero_add]
        have := mul_le_mul_of_nonneg_left (rpow_le_four (t := y x) (by linarith) huv
          (by linarith)) (sub_nonneg.2 h1)
        linarith)
  have h2 := li_le (μ := μ) (f := fun x => (y x * θ x - 1) * low (1 / 2) u (y x) + low 1 u (y x))
    zero_le_one zero_le_one (H.mI u) (h := fun x => low 1 u (y x))
    (.of_forall fun x => by simp)
  simp only [ENNReal.ofReal_one, one_mul, H.L hu] at h1 h2
  have h3 : ENNReal.ofReal (κ / u) ≤ .ofReal (2 / u) * mel μ y θ v := by
    rw [show κ / u = 1 / u * κ by ring, show 2 / u = 1 / u * 2 by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    gcongr
    exact H.dens_le (hu.trans_le huv) hv
  have h4 : ENNReal.ofReal 4 ≤ .ofReal (4 / u) :=
    ENNReal.ofReal_le_ofReal (le_div_iff₀ hu |>.2 (by linarith))
  calc mel μ y θ u ≤ _ := h1
    _ ≤ .ofReal (4 / u) * mel μ y θ v + (.ofReal (48 / u) * mel μ y θ v +
        .ofReal (2 / u) * mel μ y θ v) :=
      add_le_add (mul_le_mul_left h4 _) (h2.trans (add_le_add (H.exc_le hu huv hv fin) h3))
    _ = _ := by
      rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2; ring

end Th

end abstract

end Shared.Res
end
