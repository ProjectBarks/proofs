/-
Original code: https://github.com/anthropics/crypto-notes (commit a9d52cd52f439085d5bcb306a8c318cd258878e9),
notes/000182-polynomial-factoring-under-grh/lean/PolynomialFactoring/Zeta/Continuation.lean,
dual-licensed under the MIT License or CC0 1.0. The MIT notice of the original follows.

MIT License

Copyright (c) 2026 Anthropic PBC

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated
documentation files (the "Software"), to deal in the Software without restriction, including without limitation the
rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit
persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the
Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE
WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

Copyright 2026 Brandon Barker (modifications).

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

-- Copied from github.com/anthropics/crypto-notes (commit a9d52cd5), notes/000182-polynomial-factoring-under-grh/
-- lean/PolynomialFactoring/Zeta/Continuation.lean, MIT/CC0. Changes: module and namespace names, notation expanded.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.Shared.Zf.Mellin
public import ThinPart.Shared.Zf.Unfolding

@[expose] public section

set_option linter.all false

/-!
# The analytic continuation of the zeta function

Each of Hecke's integrals continues to the right half-plane, because its theta series stays close to the density of the
lattice. The functional equation is not needed. Nor are bounds on the class number and the regulator, since everything
is compared with the value at `4`.
-/

set_option linter.all false
set_option maxHeartbeats 2000000

namespace Shared.Zf

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Real

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem exists_continues_heckeIntegral (C : ClassGroup (𝓞 K)) :
    ∃ Z, Continues Z (heckeIntegral C) (72 * exp (fieldSize K ^ 4) + 27) := by
  -- The lattice at `x` has covolume `a` times the norm of `x`.
  let a := integerCovolume K * (idealOfClass C).absNorm
  have pos : 0 < a := mul_pos (integerCovolume_pos K) (absNorm_idealOfClass_pos C)
  have scale (σ : ℝ) (x : mixedSpace K) : (theta (idealOfClass C) x - 1) * (a * mixedEmbedding.norm x) ^ (σ - 1) =
      a ^ (σ - 1) * ((theta (idealOfClass C) x - 1) * mixedEmbedding.norm x ^ (σ - 1)) := by
    rw [mul_rpow pos.le (mixedEmbedding.norm_nonneg x), mul_left_comm]
  obtain ⟨κ, hκ, uniform⟩ := exists_volume_cone_le K
  have hJ := idealOfClass_ne_bot C
  obtain ⟨Z, hZ⟩ := exists_continues_mellin (μ := volume.restrict (fundamentalCone K))
    (y := fun x => a * mixedEmbedding.norm x) (by fun_prop) (measurable_theta (idealOfClass C)) (div_pos hκ pos)
    (exp_nonneg (fieldSize K ^ 4)) (fun t => by simp only [← le_div_iff₀' pos, uniform, mul_comm_div])
    (ae_restrict_of_forall_mem (measurableSet_fundamentalCone K) fun x hx =>
      ⟨mul_pos pos (fundamentalCone.norm_pos_of_mem hx), one_le_theta hJ hx.2, by
        rw [mul_assoc, mul_inv, integerCovolume, inv_div]
        exact theta_sub_density hJ hx.2⟩)
    fun σ hσ => by simpa only [scale] using (integrableOn_theta C hσ).const_mul _
  refine ⟨_, hZ.const_mul pos.le fun σ => ?_⟩
  simp only [scale, integral_const_mul]
  rw [← mul_assoc, rpow_sub_one pos.ne', mul_div_cancel₀ _ pos.ne', heckeIntegral]

variable (K) in
/-- The completed zeta function continues to the right half-plane. -/
theorem exists_continues_completed : ∃ Λ F, Continues Λ F (72 * exp (fieldSize K ^ 4) + 27) ∧
    ∀ σ : ℝ, 1 < σ → F σ = gammaFactor K σ * dedekindZeta K σ := by
  choose Z hZ using exists_continues_heckeIntegral (K := K)
  have := Units.torsionOrder_pos K
  have pos : 0 < Units.torsionOrder K * (π / 2) ^ nrComplexPlaces K := by positivity
  refine ⟨_, _, (Continues.sum hZ).const_mul (inv_pos.2 pos).le fun _ => rfl, fun σ hσ => ?_⟩
  rw [Complex.ofReal_mul, sum_heckeIntegral K hσ, Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 pos.ne')]

/-- An analytic function on a half-plane is determined by its values on the real axis. -/
theorem eq_of_eq_on_reals {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 1 < s.re})
    (hg : DifferentiableOn ℂ g {s | 1 < s.re}) (eq : ∀ σ : ℝ, 1 < σ → f σ = g σ) (s : ℂ) (hs : 1 < s.re) :
    f s = g s := by
  have isOpen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (hf.analyticOnNhd isOpen).eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd isOpen)
    (convex_halfSpace_re_gt 1).isPreconnected (z₀ := Complex.ofReal 2) (by simp) ?_ hs
  exact map_mem_closure (s := Set.Ioi 2) Complex.continuous_ofReal (by simp) fun σ hσ =>
    ⟨eq σ (one_lt_two.trans hσ), Complex.ofReal_injective.ne (ne_of_gt hσ)⟩

/-- **Hecke's theorem,** with a crude bound. The function `(s - 1) ζ(s)` continues to the right half-plane, and on a
fixed disc its logarithm is at most polynomial in the size of the field. -/
theorem exists_continuation : ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ,
    DifferentiableOn ℂ Z {s | 0 < s.re} ∧ (∀ s, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
      ∀ s ∈ Metric.ball (2 : ℂ) (3 / 2), ‖Z s‖ ≤ Real.exp (fieldSize K ^ c) * ‖Z 2‖ := by
  obtain ⟨c, gamma⟩ := exists_gammaFactor_div_le
  refine ⟨c + 10 + 4, fun K _ _ => ?_⟩
  obtain ⟨Λ, F, hΛ, completed⟩ := exists_continues_completed K
  let Z (s : ℂ) : ℂ := Λ s / gammaFactor K s
  have analytic : DifferentiableOn ℂ Z {s | 0 < s.re} :=
    hΛ.analytic.mul (differentiable_gammaFactor_inv K).differentiableOn
  have eq : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s := by
    refine eq_of_eq_on_reals (analytic.mono fun s (hs : 1 < s.re) => one_pos.trans hs)
      ((differentiableOn_id.sub_const 1).mul (differentiableOn_dedekindZeta K)) fun σ hσ => ?_
    rw [div_eq_iff (gammaFactor_ne_zero K (s := σ) (one_pos.trans hσ)), hΛ.eq σ hσ, completed σ hσ]
    ring
  refine ⟨Z, analytic, eq, fun s hs => ?_⟩
  have four : F 4 ≤ ‖gammaFactor K 4‖ * ‖Z 2‖ := by
    have := Complex.re_le_norm (F 4)
    grw [Complex.ofReal_re, completed 4 (by norm_num), norm_mul,
      norm_dedekindZeta_anti K (τ := 4) one_lt_two (by norm_num)] at this
    rw [eq 2 (by simp)]
    norm_num at this ⊢
    exact this
  have two := two_le_fieldSize K
  have large : fieldSize K ≤ fieldSize K ^ 4 := le_self_pow₀ (by linarith) four_ne_zero
  let E := exp (fieldSize K ^ 4)
  have hE : 2 ≤ E := by linarith [add_one_le_exp (fieldSize K ^ 4)]
  calc ‖Z s‖ ≤ (72 * E + 27) * (‖gammaFactor K 4‖ * ‖Z 2‖) / ‖gammaFactor K s‖ := by
        grw [← four, ← hΛ.le s hs, ← norm_div]
    _ = (72 * E + 27) * ‖gammaFactor K 4 / gammaFactor K s‖ * ‖Z 2‖ := by rw [norm_div (gammaFactor K 4)]; ring
    _ ≤ E ^ 9 * E * E ^ c * ‖Z 2‖ := by
      gcongr ?_ * ?_ * _
      · nlinarith [pow_le_pow_left₀ two_pos.le hE 9]
      · grw [gamma K s (Metric.ball_subset_closedBall hs) (by linarith [re_mem_of_mem_disc hs]), exp_le_exp.2 large]
    _ = exp ((c + 10 : ℕ) * fieldSize K ^ 4) * ‖Z 2‖ := by rw [exp_nat_mul]; ring
    _ ≤ _ := by
      rw [pow_add _ (c + 10) 4]
      gcongr exp (?_ * _) * _
      grw [← two]
      exact_mod_cast Nat.lt_two_pow_self.le

end Shared.Zf
