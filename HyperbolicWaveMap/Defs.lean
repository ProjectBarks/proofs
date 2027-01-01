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
# Definitions

The definitions of `Challenge.lean`, repeated for the proof.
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

end

end HyperbolicWaveMap

end
