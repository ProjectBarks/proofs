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

/-!
# Finite-time blowup for wave maps from `R^{1+3}` into the hyperbolic plane

J. Krieger, *Stability of spherically symmetric wave maps*, arXiv:math/0503048v1 (2005),
Introduction, published in Mem. Amer. Math. Soc. 181 (2006), no. 853, conjectured:
"Let n=3. There exist (large) smooth initial data (x,y),(∂_t x,∂_t y):
R^3 × {0} → H^2 × T H^2, which lead to breakdown in finite time."
I. Glogić, M. Hofmanová and E. Luongo, *Self-similar blowup from arbitrary data for
supercritical wave maps with additive noise*, arXiv:2510.25326, Section 1.4, restate the
existence of blowup for targets of constant negative curvature as open.

The hyperbolic plane is `H^2 = {Z = X + iY : Y > 0}` with the metric `h = (dX^2 + dY^2)/Y^2`
of curvature `-1`. A wave map satisfies `□Z = -i (∂Z·∂Z)/Y`, where `□ = -∂_t^2 + Δ` and
`∂Z·∂Z = -(∂_t Z)^2 + ∇Z·∇Z`. In components this is `□X = 2 ∂X·∂Y / Y` and
`□Y = (∂Y·∂Y - ∂X·∂X)/Y`, the Euler–Lagrange equations of `∫ |∂Z|_h^2`.

The form `(-t)^w f(r/(-t))` is the hyperbolic-class ansatz of L. Álvarez-Gaumé and E. Hatefi,
arXiv:1108.0078.
-/

@[expose] public section

namespace HyperbolicWaveMap

open Set Complex
open scoped ContDiff

noncomputable section

/-- Euclidean space `R^3`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map from Minkowski space `R^{1+3}` to the plane, as a function of `(t, x)`. -/
abbrev Field := ℝ × E3 → ℂ

/-- The hyperbolic plane `H^2 = {Z : Im Z > 0}`. -/
def H2 : Set ℂ := {Z | 0 < Z.im}

/-- The length `|V|_h = |V| / Im Z` of a tangent vector `V` at `Z ∈ H^2`. -/
def hNorm (Z V : ℂ) : ℝ := ‖V‖ / Z.im

/-- Time derivative `∂_t Z (t, x)`, taken within the half line `t ≥ -1` that starts at the
initial time. For `t > -1` it is the ordinary derivative. -/
def dt (Z : Field) (p : ℝ × E3) : ℂ :=
  derivWithin (fun s => Z (s, p.2)) (Ici (-1)) p.1

/-- Spatial derivative `∂_i Z (t, x)` along the `i`-th coordinate axis. -/
def dx (i : Fin 3) (Z : Field) (p : ℝ × E3) : ℂ :=
  deriv (fun r : ℝ => Z (p.1, p.2 + r • EuclideanSpace.single i (1 : ℝ))) 0

/-- The d'Alembertian `□Z = -∂_t^2 Z + ΔZ`. -/
def box (Z : Field) (p : ℝ × E3) : ℂ :=
  -dt (dt Z) p + ∑ i, dx i (dx i Z) p

/-- The complex bilinear contraction `∂Z·∂Z = -(∂_t Z)^2 + ∇Z·∇Z`. -/
def dot (Z : Field) (p : ℝ × E3) : ℂ :=
  -dt Z p ^ 2 + ∑ i, dx i Z p ^ 2

/-- `Z` is a smooth wave map from `[-1, T) × R^3` into `H^2`. -/
def IsWaveMap (T : ℝ) (Z : Field) : Prop :=
  ContDiffOn ℝ ∞ Z (Ico (-1) T ×ˢ univ) ∧
    ∀ p : ℝ × E3, -1 ≤ p.1 → p.1 < T →
      Z p ∈ H2 ∧ box Z p = -I * dot Z p / ((Z p).im : ℂ)

/-- `u` is radial: it depends on `x` only through `|x|`. -/
def IsRadial (u : E3 → ℂ) : Prop := ∀ x y : E3, ‖x‖ = ‖y‖ → u x = u y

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
        Z (t, x) = (((-t) ^ w : ℝ) : ℂ) * f (‖x‖ / (-t)) := sorry

end

end HyperbolicWaveMap

end
