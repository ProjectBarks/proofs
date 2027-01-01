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

/-! Weighted means and second moments of bounded measurable vector-valued functions. -/

@[expose] public section

namespace QuaternionKernel.Criterion

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

variable {X : Type} [MeasurableSpace X]

/-- A weight: a nonnegative integrable function. -/
structure Wt (ν : Measure X) (p : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  int : Integrable p ν

/-- A bounded strongly measurable function. -/
structure Bdd {F : Type} [NormedAddCommGroup F] (f : X → F) : Prop where
  meas : StronglyMeasurable f
  bdd : ∃ C, ∀ x, ‖f x‖ ≤ C

variable {ν : Measure X} {p q f g : X → ℝ}

/-- `∫ p f`. -/
def wm (ν : Measure X) (p f : X → ℝ) : ℝ := ∫ x, p x * f x ∂ν

theorem Bdd.const {F : Type} [NormedAddCommGroup F] (c : F) : Bdd fun _ : X => c :=
  ⟨stronglyMeasurable_const, ‖c‖, fun _ => le_rfl⟩

theorem Bdd.sub {F : Type} [NormedAddCommGroup F] {f g : X → F} (hf : Bdd f) (hg : Bdd g) :
    Bdd fun x => f x - g x :=
  let ⟨_, hC⟩ := hf.bdd; let ⟨_, hD⟩ := hg.bdd
  ⟨hf.meas.sub hg.meas, _, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Bdd.add {F : Type} [NormedAddCommGroup F] {f g : X → F} (hf : Bdd f) (hg : Bdd g) :
    Bdd fun x => f x + g x :=
  let ⟨_, hC⟩ := hf.bdd; let ⟨_, hD⟩ := hg.bdd
  ⟨hf.meas.add hg.meas, _, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Bdd.comp {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : X → F}
    (hf : Bdd f) {φ : F → G} (hφ : Continuous φ) (hb : ∀ C, ∃ D, ∀ y, ‖y‖ ≤ C → ‖φ y‖ ≤ D) :
    Bdd fun x => φ (f x) :=
  let ⟨C, hC⟩ := hf.bdd; let ⟨D, hD⟩ := hb C
  ⟨hφ.comp_stronglyMeasurable hf.meas, D, fun x => hD _ (hC x)⟩

theorem Bdd.nsq {F : Type} [NormedAddCommGroup F] {f : X → F} (hf : Bdd f) :
    Bdd fun x => ‖f x‖ ^ 2 :=
  hf.comp (φ := fun y => ‖y‖ ^ 2) (by fun_prop) fun C => ⟨C ^ 2, fun y hy => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hy 2⟩

theorem Bdd.cmul (hf : Bdd f) (c : ℝ) : Bdd fun x => c * f x :=
  hf.comp (φ := fun y => c * y) (by fun_prop) fun C => ⟨‖c‖ * C, fun y hy => by
    rw [norm_mul]; gcongr⟩

theorem Wt.mul (hp : Wt ν p) (hf : Bdd f) : Integrable (fun x => p x * f x) ν :=
  let ⟨_, hC⟩ := hf.bdd
  hp.int.mul_bdd hf.meas.aestronglyMeasurable (ae_of_all _ hC)

theorem wm_add (hp : Wt ν p) (hf : Bdd f) (hg : Bdd g) :
    wm ν p (fun x => f x + g x) = wm ν p f + wm ν p g := by
  simp only [wm, mul_add]; exact integral_add (hp.mul hf) (hp.mul hg)

theorem wm_sub (hp : Wt ν p) (hf : Bdd f) (hg : Bdd g) :
    wm ν p (fun x => f x - g x) = wm ν p f - wm ν p g := by
  simp only [wm, mul_sub]; exact integral_sub (hp.mul hf) (hp.mul hg)

theorem wm_const (p : X → ℝ) (c : ℝ) : wm ν p (fun _ => c) = (∫ x, p x ∂ν) * c :=
  integral_mul_const _ _

theorem wm_cmul (p f : X → ℝ) (c : ℝ) : wm ν p (fun x => c * f x) = c * wm ν p f := by
  simp only [wm, mul_left_comm (p _) c]; exact integral_const_mul _ _

theorem wm_nonneg (hp : Wt ν p) (hf : ∀ x, 0 ≤ f x) : 0 ≤ wm ν p f :=
  integral_nonneg fun x => mul_nonneg (hp.nonneg x) (hf x)

theorem wm_mono (hp : Wt ν p) (hf : Bdd f) (hg : Bdd g) (h : ∀ x, p x ≠ 0 → f x ≤ g x) :
    wm ν p f ≤ wm ν p g := by
  refine integral_mono (hp.mul hf) (hp.mul hg) fun x => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (h x hx) (hp.nonneg x)

theorem wm_le_wm (hp : Wt ν p) (hq : Wt ν q) (hf : Bdd f) (h0 : ∀ x, 0 ≤ f x)
    (h : ∀ x, p x ≤ q x) : wm ν p f ≤ wm ν q f :=
  integral_mono (hp.mul hf) (hq.mul hf) fun x => mul_le_mul_of_nonneg_right (h x) (h0 x)

theorem wm_scale (p f : X → ℝ) (c : ℝ) : wm ν (fun x => c * p x) f = c * wm ν p f := by
  simp only [wm, mul_assoc]; exact integral_const_mul _ _

theorem Wt.scale (hp : Wt ν p) {c : ℝ} (hc : 0 ≤ c) : Wt ν fun x => c * p x :=
  ⟨fun x => mul_nonneg hc (hp.nonneg x), hp.int.const_mul c⟩

theorem Wt.sum {ι : Type} (s : Finset ι) {p : ι → X → ℝ} (hp : ∀ i ∈ s, Wt ν (p i)) :
    Wt ν fun x => ∑ i ∈ s, p i x :=
  ⟨fun x => Finset.sum_nonneg fun i hi => (hp i hi).nonneg x,
    integrable_finsetSum s fun i hi => (hp i hi).int⟩

theorem wm_sum {ι : Type} (s : Finset ι) {p : ι → X → ℝ} (hp : ∀ i ∈ s, Wt ν (p i))
    (hf : Bdd f) : wm ν (fun x => ∑ i ∈ s, p i x) f = ∑ i ∈ s, wm ν (p i) f := by
  simp only [wm, Finset.sum_mul]
  exact integral_finsetSum s fun i hi => (hp i hi).mul hf

section Vec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Ψ : X → E}

/-- `∫ p Ψ`. -/
def wv (ν : Measure X) (p : X → ℝ) (Ψ : X → E) : E := ∫ x, p x • Ψ x ∂ν

theorem Wt.smul (hp : Wt ν p) (hΨ : Bdd Ψ) : Integrable (fun x => p x • Ψ x) ν :=
  let ⟨_, hC⟩ := hΨ.bdd
  hp.int.smul_bdd _ hΨ.meas.aestronglyMeasurable (ae_of_all _ hC)

theorem Bdd.ip (hΨ : Bdd Ψ) (c : E) : Bdd fun x => (⟪c, Ψ x⟫_ℂ).re :=
  hΨ.comp (φ := fun y => (⟪c, y⟫_ℂ).re) (by fun_prop) fun C => ⟨‖c‖ * C, fun y hy =>
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr))⟩

theorem wm_ip (hp : Wt ν p) (hΨ : Bdd Ψ) (c : E) :
    wm ν p (fun x => (⟪c, Ψ x⟫_ℂ).re) = (⟪c, wv ν p Ψ⟫_ℂ).re := by
  have hi := hp.smul hΨ
  rw [wv, ← integral_inner hi]
  have := integral_re (𝕜 := ℂ) (hi.const_inner (𝕜 := ℂ) c)
  simp only [RCLike.re_to_complex] at this
  rw [← this, wm]
  congr 1; funext x
  rw [inner_smul_right_eq_smul, Complex.smul_re, smul_eq_mul]

theorem nsq_sub (y c : E) : ‖y - c‖ ^ 2 = ‖y‖ ^ 2 - 2 * (⟪c, y⟫_ℂ).re + ‖c‖ ^ 2 := by
  rw [norm_sub_rev, @norm_sub_sq ℂ]; simp only [RCLike.re_to_complex]; ring

/-- Expansion of the second moment about `c`. -/
theorem wm_dev (hp : Wt ν p) (hΨ : Bdd Ψ) (c : E) :
    wm ν p (fun x => ‖Ψ x - c‖ ^ 2) =
      wm ν p (fun x => ‖Ψ x‖ ^ 2) - 2 * (⟪c, wv ν p Ψ⟫_ℂ).re + (∫ x, p x ∂ν) * ‖c‖ ^ 2 := by
  simp only [nsq_sub]
  rw [wm_add hp (hΨ.nsq.sub ((hΨ.ip c).cmul 2)) (Bdd.const _),
    wm_sub hp hΨ.nsq ((hΨ.ip c).cmul 2), wm_cmul, wm_ip hp hΨ, wm_const]

theorem ip_self (c : E) : (⟪c, c⟫_ℂ).re = ‖c‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) c

theorem wm_dev_nonneg (hp : Wt ν p) (Ψ : X → E) (c : E) : 0 ≤ wm ν p fun x => ‖Ψ x - c‖ ^ 2 :=
  wm_nonneg hp fun _ => sq_nonneg _

/-- For a probability weight, the second moment about `c`. -/
theorem wm_dev_one (hp : Wt ν p) (h1 : ∫ x, p x ∂ν = 1) (hΨ : Bdd Ψ) (c : E) :
    wm ν p (fun x => ‖Ψ x - c‖ ^ 2) =
      wm ν p (fun x => ‖Ψ x‖ ^ 2) - ‖wv ν p Ψ‖ ^ 2 + ‖wv ν p Ψ - c‖ ^ 2 := by
  rw [wm_dev hp hΨ, h1, nsq_sub]; ring

/-- Jensen's inequality for a weight of mass at most `1`. -/
theorem nsq_wv_le (hp : Wt ν p) (h1 : ∫ x, p x ∂ν ≤ 1) (hΨ : Bdd Ψ) :
    ‖wv ν p Ψ‖ ^ 2 ≤ wm ν p fun x => ‖Ψ x‖ ^ 2 := by
  have := wm_dev_nonneg hp Ψ (wv ν p Ψ)
  rw [wm_dev hp hΨ, ip_self] at this
  nlinarith [sq_nonneg ‖wv ν p Ψ‖]

/-- Jensen's inequality with an arbitrary mass bound. -/
theorem nsq_wv_le' (hp : Wt ν p) {C : ℝ} (hC : 0 < C) (h1 : ∫ x, p x ∂ν ≤ C) (hΨ : Bdd Ψ) :
    ‖wv ν p Ψ‖ ^ 2 ≤ C * wm ν p fun x => ‖Ψ x‖ ^ 2 := by
  have hq := hp.scale (inv_nonneg.2 hC.le)
  have := nsq_wv_le hq (by rw [integral_const_mul, inv_mul_le_iff₀ hC, mul_one]; exact h1) hΨ
  have e : wv ν (fun x => C⁻¹ * p x) Ψ = C⁻¹ • wv ν p Ψ := by
    simp only [wv, mul_smul]; exact integral_smul _ _
  rw [e, wm_scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hC.le)] at this
  have h2 := mul_le_mul_of_nonneg_left this (sq_nonneg C)
  have e1 : C ^ 2 * (C⁻¹ * ‖wv ν p Ψ‖) ^ 2 = ‖wv ν p Ψ‖ ^ 2 := by field_simp
  have e2 : C ^ 2 * (C⁻¹ * wm ν p fun x => ‖Ψ x‖ ^ 2) = C * wm ν p fun x => ‖Ψ x‖ ^ 2 := by
    field_simp
  linarith

end Vec

end

end QuaternionKernel.Criterion
