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

public import QuaternionKernel.Crit.Defs

/-!
# The criterion over an arbitrary family of measures

`μ T g` is the weight of `g` at time `T`. Nothing here refers to a walk. For a discrete model
`M : Crit.Model Γ V`, `mass M.mu` is `M.mass` by definition.
-/

@[expose] public section

namespace QuaternionKernel.Criterion

open Crit

noncomputable section

/-- The mass `μ_T(A)`. -/
def mass {Γ : Type} (μ : ℕ → Γ → ℝ) (T : ℕ) (A : Set Γ) : ℝ := ∑ᶠ g ∈ A, μ T g

/-- Every `μ_T` is nonnegative and finitely supported. -/
def IsWeights {Γ : Type} (μ : ℕ → Γ → ℝ) : Prop :=
  ∀ T, (Function.support (μ T)).Finite ∧ ∀ g, 0 ≤ μ T g

variable {Γ : Type} [Group Γ]

/-- The average `∑_{h ∈ H} μ_T(h) σ(h) v`. -/
def avg {H : Subgroup Γ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : ℕ → Γ → ℝ) (T : ℕ) (σ : URep H E) (v : E) : E :=
  ∑ᶠ h : H, (μ T h : ℂ) • σ h v

/-- The rate `exp (-c η² T / n³)`. -/
def rate (c η : ℝ) (n T : ℕ) : ℝ := Real.exp (-c * η ^ 2 / (n : ℝ) ^ 3 * T)

/-- What Lemmas 13 and 14 need from a walk: bounded total mass and exponential decay of
averages over every displacing representation of every finite-index subgroup. -/
def Decay (μ : ℕ → Γ → ℝ) : Prop :=
  IsWeights μ ∧ ∃ C₀ C₂ c : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ 0 < c ∧
    (∀ T : ℕ, 1 ≤ T → mass μ T Set.univ ≤ C₀) ∧
    ∀ (H : Subgroup Γ) [H.FiniteIndex]
      (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (σ : URep H E) (η : ℝ), 0 < η → η ≤ 1 → Displacing σ η →
      ∀ T : ℕ, 1 ≤ T → ∀ v : E,
        ‖avg μ T σ v‖ ≤ C₂ * Real.sqrt H.index * rate c η H.index T * ‖v‖

/-- **Lemma 14** for `μ`. -/
def TestBound (μ : ℕ → Γ → ℝ) : Prop :=
  ∃ C₀ C₂ c : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ 0 < c ∧
    (∀ T : ℕ, 1 ≤ T → mass μ T Set.univ ≤ C₀) ∧
    ∀ (H : Subgroup Γ) [H.Normal] [H.FiniteIndex] (t : Test H) (T : ℕ), 1 ≤ T →
      mass μ T t.lift ≤ C₀ * t.θ +
        C₂ * Real.sqrt ((H.index : ℝ) * Fintype.card t.Q) *
          Real.exp (-c * t.η ^ 2 / (H.index : ℝ) ^ 3 * T)

/-- **Proposition 19** for `μ`. -/
def Supply {L : Type} (μ : ℕ → Γ → ℝ) (size : L → ℝ) (good : L → Set Γ) : Prop :=
  ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ (C₃ : ℝ) (T₁ : ℕ), ∀ T : ℕ, T₁ ≤ T → ∀ l : L, size l ≤ (T : ℝ) ^ C₁ →
    (T : ℝ) ^ (-C₃) ≤ mass μ T (good l)

/-- **Proposition 20** for fixed levels and good sets. -/
def NoCover {L : Type} (size : L → ℝ) (good : L → Set Γ) : Prop :=
  ∀ C₁ C₈ C₉ c₁₀ : ℝ, 1 ≤ C₁ → 1 ≤ C₈ → 1 ≤ C₉ → 0 < c₁₀ →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (l : L) (H : Subgroup Γ) (m : ℕ) (t : Fin m → Test H),
        Admissible size C₁ C₈ C₉ c₁₀ X l H m t → ¬ Covers (good l) t

end

end QuaternionKernel.Criterion
