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

public import CubicKernel.Base
public import CubicKernel.Quotients.Gen

@[expose] public section

/-! # The reference diagonal and the orbital statement -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open NumberField Filter CubicKernel.Core.MPf

/-- The entries `(-X, -3X, 1/(3X²))` of the reference diagonal. -/
def dv (X : ℝ) : Fin 3 → ℝ := ![-X, -3 * X, (3 * X ^ 2)⁻¹]

theorem dv_prod {X : ℝ} (hX : 0 < X) : dv X 0 * dv X 1 * dv X 2 = 1 := by
  simp only [dv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp

/-- The reference diagonal `diag(-X, -3X, 1/(3X²))`. -/
def dX (X : ℝ) : SL3 ℝ := if h : 0 < X then CubicKernel.Layers.dg (dv X) (dv_prod h) else 1

theorem mat_dX {X : ℝ} (hX : 0 < X) : (dX X : M3 ℝ) = Matrix.diagonal (dv X) := by
  rw [dX, dif_pos hX]; rfl

/-- Orbital lower bound: each conjugacy class in the region has at least `c Reg(L)` elements
in `C dX C` for one bounded set `C`. -/
def OrbCount (Z : Setup) : Prop :=
  ∃ (C c : ℝ), 0 < c ∧ ∀ᶠ X in atTop, ∀ (g : Z.Gamma) (b c' : ℤ), InRegion X b c' →
    Z.HasChar (Z.elt g) b c' (-1) →
    ∀ (L : Type) [Field L] [NumberField L] (t : L), Module.finrank ℚ L = 3 →
      cub (b : L) c' (-1) t = 0 →
      ∃ T : Finset Z.Gamma, c * Units.regulator L ≤ T.card ∧ ∀ h ∈ T,
        (∃ k : Z.Gamma, k * g * k⁻¹ = h) ∧
        ∃ c₁ c₂ : SL3 ℝ, sz Z c₁ ≤ C ∧ sz Z c₂ ≤ C ∧ toSL Z h = c₁ * dX X * c₂

end

end CubicKernel.Core.Sh
