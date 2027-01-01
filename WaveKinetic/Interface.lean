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

public import WaveKinetic.Defs

/-!
# Ramp form and intermediate statements

The ramp kernel `k_r`, the drift `D`, solutions in ramp form, and the intermediate statements
that the other modules prove. Numbers of lemmas and formulas refer to `PROOF.md`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false

@[expose] public section

section
/-! ## Shared objects and intermediate statements -/

open MeasureTheory Set Filter Topology

namespace WaveKinetic.Frame

noncomputable section

/-- The admissible range of exponents. -/
def Adm (ρ : ℝ) : Prop := 1 / 2 < ρ ∧ ρ < 1

/-- The ramp kernel `k_r`. -/
def kr (r x y z : ℝ) : ℝ := kernel (fun u => max (r - u) 0) x y z

/-- `k_r` on triples. -/
def kr3 (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := kr r p.1 p.2.1 p.2.2

/-- `D_g(r) = ⟨g^⊗3, k_r⟩`. -/
def D (g : Measure ℝ) (r : ℝ) : ℝ := ∫ p, kr3 r p ∂(cube g)

/-- The shell mass `g([r, 5r/4))`. -/
def shell (g : Measure ℝ) (r : ℝ) : ℝ := (g (Ico r (5 * r / 4))).toReal

/-- Pointwise convergence of ramp transforms. -/
def WTendsto {ι : Type} (gs : ι → Measure ℝ) (l : Filter ι) (g : Measure ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (fun i => W (gs i) r) l (𝓝 (W g r))

/-- A solution in ramp form. -/
structure RampSol (ρ : ℝ) (I : Set ℝ) (g : ℝ → Measure ℝ) : Prop where
  mem : ∀ t ∈ I, InX ρ (g t)
  bdd : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∃ A : ℝ, ∀ τ ∈ Icc s t, NormLE ρ (g τ) A
  dcont : ∀ r : ℝ, 0 < r → ContinuousOn (fun τ => D (g τ) r) I
  ramp : ∀ s ∈ I, ∀ t ∈ I, s < t → ∀ r : ℝ, 0 < r →
    W (g t) r - W (g s) r = ∫ τ in s..t, D (g τ) r

/-- The two time intervals in use. -/
def TimeDom (I : Set ℝ) : Prop := I = Ici 0 ∨ I = Ioi 0

/-! ### Kernel and analysis -/

def KernelC : Prop := KernelSpec

/-- `D` is finite, nonnegative and continuous in `r`. -/
def FinC : Prop := ∀ ρ, Adm ρ → ∀ g, InX ρ g →
  (∀ r : ℝ, 0 < r → Integrable (kr3 r) (cube g) ∧ 0 ≤ D g r) ∧ ContinuousOn (D g) (Ioi 0)

/-- Lemma 2.3(ii), in terms of `W`. -/
def UpperC : Prop := ∀ ρ, Adm ρ → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (g : Measure ℝ) (A Q : ℝ),
  IsRadon g → 0 ≤ A → 0 < Q → (∀ q, Q ≤ q → W g q ≤ A * q ^ (2 - ρ)) →
  ∀ r, Q ≤ r → Integrable (kr3 r) (cube g) ∧ D g r ≤ C₀ * A ^ 3 * r ^ (3 - 3 * ρ)

/-- Lemma 2.1(iii), integrated. -/
def LowerC : Prop := ∀ ρ, Adm ρ → ∀ g, InX ρ g → ∀ r : ℝ, 0 < r →
  2 / 5 * N g (r / 4) * shell g r ^ 2 ≤ D g r

/-- Uniform smallness of the contribution of large triples (Lemma 2.3(i)). -/
def TailC : Prop := ∀ ρ, Adm ρ → ∀ A r ε : ℝ, 0 < r → 0 < ε → ∃ S : ℝ, ∀ g,
  IsRadon g → NormLE ρ g A →
  ∫ p in {p : ℝ × ℝ × ℝ | S ≤ max (max p.1 p.2.1) p.2.2}, kr3 r p ∂(cube g) ≤ ε

/-- Local absolute continuity of `D`, in dominated form (Lemma 2.4(i)). -/
def DomC : Prop := ∀ ρ, Adm ρ → ∀ g, InX ρ g → ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
  ∃ h : ℝ → ℝ, (∀ u, 0 ≤ h u) ∧ IntervalIntegrable h volume r₁ r₂ ∧
    ∀ u v, r₁ ≤ u → u ≤ v → v ≤ r₂ → |D g v - D g u| ≤ ∫ s in u..v, h s

/-- Continuity of `D` under convergence of ramp transforms (Lemma 2.4(ii),(iii)). -/
def DContC : Prop := ∀ ρ, Adm ρ → ∀ (ι : Type) (l : Filter ι) (gs : ι → Measure ℝ)
  (g : Measure ℝ) (A : ℝ), l.IsCountablyGenerated → InX ρ g →
  (∀ᶠ i in l, IsRadon (gs i) ∧ NormLE ρ (gs i) A) → WTendsto gs l g →
  ∀ r : ℝ, 0 < r → Tendsto (fun i => D (gs i) r) l (𝓝 (D g r))

/-- Weak solutions and ramp solutions coincide (Lemma 2.4). -/
def RampC : Prop := ∀ ρ, Adm ρ → ∀ I, TimeDom I → ∀ g,
  IsWeakSolution ρ I g ↔ RampSol ρ I g

/-- Vague sequential compactness in ramp form. -/
def CompactC : Prop := ∀ ρ, Adm ρ → ∀ (gs : ℕ → Measure ℝ) (A : ℝ),
  (∀ j, IsRadon (gs j) ∧ NormLE ρ (gs j) A) →
  ∃ (g : Measure ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ IsRadon g ∧ NormLE ρ g A ∧
    WTendsto (fun j => gs (σ j)) atTop g

/-! ### A priori estimates -/

/-- The bounds (1.5), (1.6) at time `t`. -/
def TailBounds (ρ C : ℝ) (g : ℝ → Measure ℝ) (A t : ℝ) : Prop :=
  (∀ r : ℝ, max 1 ((C * A ^ 2 * t) ^ beta ρ) ≤ r →
    0 ≤ W (g t) r - W (g 0) r ∧ W (g t) r - W (g 0) r ≤ C * A ^ 3 * t * r ^ (3 - 3 * ρ)) ∧
  (∀ r : ℝ, 0 < r → N (g t) r ≤ C * A * (max (max r 1) (Lam ρ A t)) ^ (1 - ρ))

/-- Lemma 3.1. The growth of `W (g ·)` is driven by `D (gd ·)`, where `gd` lies below `g`
(for an Euler scheme, `g` is the linear interpolation and `gd` the left node). -/
def BootC : Prop := ∀ ρ, Adm ρ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (g gd : ℝ → Measure ℝ) (A T M : ℝ), 0 < A → 0 < T → NormLE ρ (g 0) A →
  (∀ t ∈ Icc 0 T, IsRadon (g t) ∧ IsRadon (gd t) ∧ NormLE ρ (g t) M ∧
    ∀ r, 1 ≤ r → W (gd t) r ≤ W (g t) r) →
  (∀ r, 1 ≤ r → IntervalIntegrable (fun τ => D (gd τ) r) volume 0 T) →
  (∀ s t r, 0 ≤ s → s ≤ t → t ≤ T → 1 ≤ r →
    0 ≤ W (g t) r - W (g s) r ∧ W (g t) r - W (g s) r ≤ ∫ τ in s..t, D (gd τ) r) →
  ∀ t ∈ Icc 0 T, TailBounds ρ C g A t

/-- Second half of `Existence`. -/
def AprioriC : Prop := ∀ ρ, Adm ρ → ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → Measure ℝ) (A : ℝ),
  RampSol ρ (Ici 0) g → NormLE ρ (g 0) A → ∀ t : ℝ, 0 ≤ t → TailBounds ρ C g A t

/-- `Scaling` for ramp solutions. -/
def ScalingC : Prop := ∀ ρ, Adm ρ →
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∃ c C L₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < L₀ ∧
    ∀ (g : ℝ → Measure ℝ) (A : ℝ), RampSol ρ (Ici 0) g →
      (∀ r : ℝ, 1 ≤ r → κ * A * r ^ (2 - ρ) ≤ W (g 0) r ∧ W (g 0) r ≤ A * r ^ (2 - ρ)) →
      ∀ t : ℝ, 0 < t → L₀ ≤ Lam ρ A t →
        c * A * Lam ρ A t ^ (1 - ρ) ≤ P (g t) 8 ∧ P (g t) 8 ≤ N (g t) 8 ∧
        N (g t) 8 ≤ C * A * Lam ρ A t ^ (1 - ρ) ∧
        BddAbove (frontSet g t) ∧ c * Lam ρ A t ≤ front g t ∧ front g t ≤ C * Lam ρ A t

/-- Scaling of `W` and `D` along a self-similar evolution. -/
def SSC : Prop := ∀ ρ, Adm ρ → ∀ Φ, InX ρ Φ → ∀ t : ℝ, 0 < t →
  InX ρ (selfSimilar ρ Φ t) ∧ ∀ r : ℝ, 0 < r →
    W (selfSimilar ρ Φ t) r = t ^ (gamma ρ + beta ρ) * W Φ (t ^ (-beta ρ) * r) ∧
    D (selfSimilar ρ Φ t) r = t ^ (3 * gamma ρ) * D Φ (t ^ (-beta ρ) * r)

/-- Second half of `Profiles`. -/
def StructC : Prop := ∀ ρ, Adm ρ → ∀ Φ : Measure ℝ, InX ρ Φ →
  RampSol ρ (Ioi 0) (selfSimilar ρ Φ) → Φ ≠ 0 → Φ.restrict (Ioi 0) ≪ volume ∧ 0 < Φ {0}

/-! ### Constructions -/

/-- First half of `Existence`. -/
def ExistC : Prop := ∀ ρ, Adm ρ → ∀ g₀ : Measure ℝ, InX ρ g₀ →
  ∃ g : ℝ → Measure ℝ, g 0 = g₀ ∧ RampSol ρ (Ici 0) g

/-- First half of `Profiles`. -/
def ProfExistC : Prop := ∀ ρ, Adm ρ →
  ∃ (Φ : Measure ℝ) (B r₀ : ℝ), (InX ρ Φ ∧ RampSol ρ (Ioi 0) (selfSimilar ρ Φ)) ∧
    0 < B ∧ 0 < r₀ ∧
    (∀ r : ℝ, 0 < r → r ^ (2 - ρ) ≤ W Φ r) ∧
    (∀ r : ℝ, r₀ ≤ r → W Φ r ≤ r ^ (2 - ρ) + B * r ^ (3 - 3 * ρ))

end

end WaveKinetic.Frame
end

end
