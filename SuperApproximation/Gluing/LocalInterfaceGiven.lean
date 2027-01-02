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

public import SuperApproximation.Gluing.LocalInterface

/-!
# The local construction for a ratio given in advance

The ratio `θ` is given first, so that all constants,
including the depths `na` and `nz`, may depend on it. This is needed because the
depth of the carrier grows like `1/θ`.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Shared (Model)

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

/-- The local construction for a ratio `θ` given in advance. The user then chooses `T ≥ T₀`.
On a thin set of components of one factor, words in `A` fill the window from depth `nz`
units on a fraction `ρ` of the weight. -/
structure LocGen' (M : Model q₀ d Ω) (θ : ℝ) where
  /-- The base depth in units. -/
  na : ℕ
  /-- The depth in units from which the window is filled. -/
  nz : ℕ
  /-- The fraction of the weight kept. -/
  ρ : ℝ
  /-- The least uniform loss. -/
  c₀ : ℕ
  /-- The least number of units. -/
  T₀ : ℕ
  na_pos : 0 < na
  ρ_pos : 0 < ρ
  run : ∀ T : ℕ, T₀ ≤ T → 0 < T → Nonempty (LocAt M na nz c₀ ρ T θ)

/-- The local construction exists in every model, for every ratio `θ > 0`. -/
def LocalC' : Prop := Shared.ForModels fun M => ∀ θ : ℝ, 0 < θ → Nonempty (LocGen' M θ)

end

end StrongApprox.Gl
