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

public import HyperbolicWaveMap.Matching
public import HyperbolicWaveMap.Forward
public import HyperbolicWaveMap.Backward
public import HyperbolicWaveMap.Regularity
public import HyperbolicWaveMap.Solver
public import HyperbolicWaveMap.Assembly
public import HyperbolicWaveMap.Exterior

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

namespace HyperbolicWaveMap

open Set Complex
open scoped ContDiff

noncomputable section

/-- There are smooth radial Cauchy data `(Z₀, Z₁)` at `t = -1`, with `Z₀` constant and `Z₁ = 0`
outside a ball, and a constant `g₀ > 0`, such that the corresponding wave map `Z` exists and is
smooth on `[-1, 0) × R^3` and satisfies `|∂_t Z(t, 0)|_h = g₀ / (-t)`. This wave map is unique:
every smooth wave map on `[-1, T) × R^3` with the same data agrees with `Z` for `t < min T 0`.
No smooth wave map on `[-1, T) × R^3` with `T > 0` has these data or extends `Z`, so the
maximal forward smooth lifespan ends at `t = 0`.
Inside the backward light cone `|x| ≤ -t` the solution has the form
`Z(t, x) = (-t)^w f(|x| / (-t))` with `w > 0`, which is self-similar up to the isometry
`Z ↦ ℓ^w Z` of `H^2`. This proves the conjecture of Krieger (arXiv:math/0503048). -/
theorem exists_finite_time_blowup :
    ∃ (Z₀ Z₁ : E3 → ℂ) (g₀ : ℝ) (Z : Field) (w : ℝ) (f : ℝ → ℂ),
      ContDiff ℝ ∞ Z₀ ∧ ContDiff ℝ ∞ Z₁ ∧ (∀ x, Z₀ x ∈ H2) ∧ IsRadial Z₀ ∧ IsRadial Z₁ ∧
      (∃ (R : ℝ) (c : ℂ), ∀ x : E3, R < ‖x‖ → Z₀ x = c ∧ Z₁ x = 0) ∧
      0 < g₀ ∧ IsWaveMap 0 Z ∧ (∀ x, Z (-1, x) = Z₀ x ∧ dt Z (-1, x) = Z₁ x) ∧
      (∀ t ∈ Ico (-1 : ℝ) 0, hNorm (Z (t, 0)) (dt Z (t, 0)) = g₀ / (-t)) ∧
      (∀ (T : ℝ) (W : Field), IsWaveMap T W → (∀ x, W (-1, x) = Z₀ x ∧ dt W (-1, x) = Z₁ x) →
        ∀ p : ℝ × E3, -1 ≤ p.1 → p.1 < T → p.1 < 0 → W p = Z p) ∧
      (∀ T : ℝ, 0 < T → ¬ ∃ W : Field, IsWaveMap T W ∧
        ∀ x, W (-1, x) = Z₀ x ∧ dt W (-1, x) = Z₁ x) ∧
      (∀ T : ℝ, 0 < T → ¬ ∃ W : Field, IsWaveMap T W ∧
        ∀ p : ℝ × E3, -1 ≤ p.1 → p.1 < 0 → W p = Z p) ∧
      0 < w ∧ (∀ z ∈ Icc (0 : ℝ) 1, f z ∈ H2) ∧
      ∀ t ∈ Ico (-1 : ℝ) 0, ∀ x : E3, ‖x‖ ≤ -t →
        Z (t, x) = (((-t) ^ w : ℝ) : ℂ) * f (‖x‖ / (-t)) := by
  obtain ⟨w, η, g, g1, g2, h⟩ :=
    WaveMapProof.Frame.regularity (WaveMapProof.Fwd.matching WaveMapProof.Fwd.forward
      WaveMapProof.Bwd.backward)
  exact WaveMapProof.Frame.assembly
    (WaveMapProof.Frame.reduction WaveMapProof.Fwd.covSolver) w η g g1 g2 h

end

end HyperbolicWaveMap

end
