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

public import Fried.HalfModel

/-! The two inequalities that make up `ModelInvariance`. -/

@[expose] public section

namespace Fried.Contract

/-- The stretch factor is at most the growth rate. -/
def StretchLeGrowth : Prop :=
  ∀ (a b : ℕ) (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (S : Surface)
    (R : HalfRealization G S) (t : Fin a ⊕ Fin b → S ≃ₜ S) (core : Fin a ⊕ Fin b → Loop S)
    (w : List (Fin a ⊕ Fin b)) (f : S ≃ₜ S) (lam ρ : ℝ),
    (∀ v, R.IsShear v (t v)) → R.Carries core → (∀ v, v ∈ w) → IsPseudoAnosov f lam →
    Homotopic f (hcomp (w.map t)) → 1 < ρ → PennerRadius G.inter w ρ →
    HasGrowthRate (hcomp (w.map t)) core ρ →
    (∃ v, InterGrowsGe (hcomp (w.map t)) (core v) core ρ) → lam ≤ ρ

/-- The growth rate is at most the stretch factor. -/
def GrowthLeStretch : Prop :=
  ∀ (a b : ℕ) (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (S : Surface)
    (R : HalfRealization G S) (t : Fin a ⊕ Fin b → S ≃ₜ S) (core : Fin a ⊕ Fin b → Loop S)
    (w : List (Fin a ⊕ Fin b)) (f : S ≃ₜ S) (lam ρ : ℝ),
    (∀ v, R.IsShear v (t v)) → R.Carries core → (∀ v, v ∈ w) → IsPseudoAnosov f lam →
    Homotopic f (hcomp (w.map t)) → 1 < ρ → PennerRadius G.inter w ρ →
    HasGrowthRate (hcomp (w.map t)) core ρ →
    (∃ v, InterGrowsGe (hcomp (w.map t)) (core v) core ρ) → ρ ≤ lam

end Fried.Contract

theorem Fried.modelInvariance_of_le (h₁ : Fried.Contract.GrowthLeStretch)
    (h₂ : Fried.Contract.StretchLeGrowth) : Fried.Contract.ModelInvariance :=
  fun a b Q G S R t core w f lam ρ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    le_antisymm (h₁ a b Q G S R t core w f lam ρ h1 h2 h3 h4 h5 h6 h7 h8 h9)
      (h₂ a b Q G S R t core w f lam ρ h1 h2 h3 h4 h5 h6 h7 h8 h9)
