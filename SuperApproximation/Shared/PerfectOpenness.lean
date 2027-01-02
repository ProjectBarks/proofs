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

public import SuperApproximation.Algebraic.LieQ

/-!
# Openness of the closure of a perfect group: the statement
-/

@[expose] public section

set_option linter.all false

namespace Shared

open SuperApproximation
open scoped commutatorElement

/-- The extension of a linear map on matrices to `ℚ_p`. -/
noncomputable def extMat (p : ℕ) [Fact p.Prime] {d D : ℕ} (π : QMat d →ₗ[ℚ] QVec D) (x : PMat p d) :
    Fin D → ℚ_[p] :=
  ∑ i, ∑ j, x i j • fun k => ((π (Matrix.single i j 1) k : ℚ) : ℚ_[p])

/-- `x` is in the `ℚ_p`-span of `W`
and has depth `a`. -/
def InLat (p : ℕ) [Fact p.Prime] {d : ℕ} (W : Submodule ℚ (QMat d)) (a : ℕ) (x : PMat p d) :
    Prop :=
  x ∈ Submodule.span ℚ_[p] (toP p '' (W : Set (QMat d))) ∧ Deep a x

/-- `M` is the adjoint quotient of `⟨Ω⟩` by its unipotent radical. -/
structure QuotLink {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)
    (π : QMat d →ₗ[ℚ] QVec M.𝔤.D) : Prop where
  conn : ConnPerfect (gen Ω)
  surj : ∀ y, ∃ x ∈ ModelSetup.lieQ (gen Ω), π x = y
  lie : ∀ x ∈ ModelSetup.lieQ (gen Ω), ∀ y ∈ ModelSetup.lieQ (gen Ω),
    π (x * y - y * x) = (M.𝔤.ad (π x)).mulVec (π y)
  ad : ∀ (g : gen Ω), ∀ x ∈ ModelSetup.lieQ (gen Ω),
    π (ModelSetup.AdQ g x) = (glMat (M.ρ g)).mulVec (π x)
  /-- The kernel is a nilpotent associative family. -/
  nil : ∃ r : ℕ, ∀ l : List (QMat d), r ≤ l.length →
    (∀ x ∈ l, x ∈ ModelSetup.lieQ (gen Ω) ∧ π x = 0) → l.prod = 0
  log : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ g : gen Ω,
    Deep 16 (toP p (glMat (g : GL (Fin d) ℚ)) - 1) → Deep 16 (toP p (glMat (M.ρ g)) - 1) →
    plog (toP p (glMat (M.ρ g))) =
      extP p M.𝔤.ad (extMat p π (plog (toP p (glMat (g : GL (Fin d) ℚ)))))

/-- The deep part of `PerfTower`: below depth `a` the filtration `K` behaves like that of an
open subgroup of a perfect `p`-adic group. -/
structure DeepTower {Γ : Type} [Group Γ] (q₀ : ℕ) (K : ℕ → Subgroup Γ) (a s : ℕ) : Prop where
  comm : ∀ p i j : ℕ, p.Prime → ¬ p ∣ q₀ → 1 ≤ i → 1 ≤ j →
    ⁅K (p ^ i), K (p ^ j)⁆ ≤ K (p ^ (i + j))
  pow : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → 1 ≤ j → ∀ g ∈ K (p ^ j), g ^ p ∈ K (p ^ (j + 1))
  root : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → a ≤ j →
    ∀ h ∈ K (p ^ (j + 1)), ∃ g ∈ K (p ^ j), (g ^ p)⁻¹ * h ∈ K (p ^ (j + 2))
  gen : ∀ p i j n : ℕ, p.Prime → ¬ p ∣ q₀ → a ≤ i → a ≤ j →
    K (p ^ (i + j + s)) ≤ ⁅K (p ^ i), K (p ^ j)⁆ ⊔ K (p ^ n)

/-- The closure of a perfect group is open in its given embedding, uniformly in `p`. -/
def PerfOpenC : Prop := ForModels fun {q₀ d Ω} M => ∀ π, QuotLink M π →
  ∃ κ s : ℕ, 16 ≤ κ ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ g : gen Ω,
      Deep κ (toP p (glMat (g : GL (Fin d) ℚ)) - 1) →
      InLat p (ModelSetup.lieQ (gen Ω)) κ (plog (toP p (glMat (g : GL (Fin d) ℚ))))) ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ (T : ℕ) (x : PMat p d),
      InLat p (ModelSetup.lieQ (gen Ω)) κ x →
      ∃ g : gen Ω, Deep κ (toP p (glMat (g : GL (Fin d) ℚ)) - 1) ∧
        Deep T (toP p (glMat (g : GL (Fin d) ℚ)) - pexp x)) ∧
    ∀ K : ℕ → Subgroup (gen Ω), (∀ q ∈ moduli q₀, ∀ g, g ∈ K q ↔ Orig q g) →
      DeepTower q₀ K κ s

end Shared
