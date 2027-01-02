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

public import SuperApproximation.Shared.PerfectOpenness

/-!
# Splitting `AffSetupC`

`AffBuildC` produces an affine model linked to the given embedding by `AffLink`.
`AffMultC` gives the multiplicity bound for the congruence kernels of the given embedding,
and `AffRetC` turns exact covers in the affine model into super-approximation.
-/

@[expose] public section

set_option linter.all false

namespace Shared

open SuperApproximation
open scoped commutatorElement

/-- The kernel of `π` on the Lie algebra of `⟨Ω⟩`. -/
def radOf {d D : ℕ} (Ω : Finset (GL (Fin d) ℚ)) (π : QMat d →ₗ[ℚ] QVec D) :
    Submodule ℚ (QMat d) :=
  ModelSetup.lieQ (gen Ω) ⊓ LinearMap.ker π

/-- The span of the brackets of elements of `W`. -/
def brkOf {d : ℕ} (W : Submodule ℚ (QMat d)) : Submodule ℚ (QMat d) :=
  Submodule.span ℚ {z | ∃ x ∈ W, ∃ y ∈ W, z = x * y - y * x}

/-- `K` is the family of congruence kernels in the given embedding. -/
def OrigFam (q₀ : ℕ) {d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (K : ℕ → Subgroup (gen Ω)) : Prop :=
  ∀ q ∈ moduli q₀, ∀ g, g ∈ K q ↔ Orig q g

/-- Modulo `p`, the subgroup `P` plays the role of the unipotent radical: it is a `p`-group
modulo `p`, and `⟨Ω⟩ ⧸ P` is a perfect central extension of bounded kernel size of the
adjoint reduction. -/
def LeviAt {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω) (B p : ℕ)
    (P : Subgroup (gen Ω)) : Prop :=
  P.Normal ∧ P.FiniteIndex ∧ P ≤ M.ker p ∧ P.relIndex (M.ker p) ≤ B ∧
    (∀ g ∈ M.ker p, ∀ h, ⁅g, h⁆ ∈ P) ∧
    (commutator (gen Ω) ⊔ M.ker p = ⊤ → commutator (gen Ω) ⊔ P = ⊤) ∧
    ∀ g ∈ P, ∃ k : ℕ, Orig p (g ^ p ^ k)

/-- `M` is the quotient of `⟨Ω⟩` by the derived group of its unipotent radical, and `φ`
is the vector part of the differential of `M.τ`. -/
structure AffLink {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω) where
  π : QMat d →ₗ[ℚ] QVec M.𝔤.D
  quot : QuotLink M.toModel π
  φ : QMat d →ₗ[ℚ] QVec M.n
  surj : ∀ w, ∃ x ∈ radOf Ω π, φ x = w
  ker : ∀ x ∈ radOf Ω π, φ x = 0 ↔ x ∈ brkOf (radOf Ω π)
  lie : ∀ x ∈ ModelSetup.lieQ (gen Ω), ∀ y ∈ radOf Ω π,
    φ (x * y - y * x) = (M.f (π x)).mulVec (φ y)
  ad : ∀ (g : gen Ω), ∀ y ∈ radOf Ω π, φ (ModelSetup.AdQ g y) = (M.S g).mulVec (φ y)
  log : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ g : gen Ω,
    Deep 16 (toP p (glMat (g : GL (Fin d) ℚ)) - 1) → Deep 16 (toP p (glMat (M.τ g)) - 1) →
    ∀ i : Fin M.n, plog (toP p (glMat (M.τ g))) i.succ 0 =
      extMat p φ (plog (toP p (glMat (g : GL (Fin d) ℚ)))) i
  /-- At the primes dividing `M.c` the group is deep in the given embedding. -/
  deep : ∀ p : ℕ, p.Prime → p ∣ M.c → ∀ g : gen Ω, Orig (p ^ 16) g
  /-- A bounded power of an element of `M.kH p`, followed by a bounded `p`-power, is deep. -/
  pow : ∃ B₀ e : ℕ, 0 < B₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → ∀ g ∈ M.kH p,
    Orig (p ^ 16) (g ^ (B₀ * p ^ e))
  /-- At the other primes there is a subgroup playing the role of the unipotent radical. -/
  levi : ∃ B : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ M.c → ∃ P, LeviAt M.toModel B p P

/-- The constructive part of `AffSetupC`. -/
def AffBuildC : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), Valid q₀ Ω → Infinite (gen Ω) →
    IsPerfect (G0 Ω) →
    ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ FinIdx Ω' Ω ∧
      ((∃ (M : Model q₀ d Ω') (c B : ℕ) (J : ℕ → Subgroup (gen Ω')), Linked M c B J) ∨
        ∃ M : AffModel q₀ d Ω', Nonempty (AffLink M))

/-- The multiplicity bound in the given embedding. -/
def AffMultAt (q₀ : ℕ) {d : ℕ} (Ω : Finset (GL (Fin d) ℚ)) : Prop :=
  ∃ (K : ℕ → Subgroup (gen Ω)) (N : ℕ) (δ : ℝ), OrigFam q₀ K ∧ KFam (moduli q₀) K N ∧
    0 < δ ∧ KMult (moduli q₀) K δ

/-- The multiplicity bound for perfect groups. -/
def AffMultC : Prop := ForAff fun {q₀ _ Ω} M => AffLink M → AffMultAt q₀ Ω

/-- The return trip: from exact covers in the affine model to super-approximation. -/
def AffRetC : Prop := ForAff fun {q₀ _ Ω} M => AffLink M → AffMultAt q₀ Ω →
  CoverGrowth (gens Ω) (moduli q₀) M.kA → SuperApprox q₀ Ω

theorem affSetup_of (hB : AffBuildC) (hM : AffMultC) (hR : AffRetC) : AffSetupC := by
  intro q₀ d Ω hv hi hp
  obtain ⟨Ω', hv', hf, h | ⟨M, ⟨L⟩⟩⟩ := hB q₀ d Ω hv hi hp
  · exact ⟨Ω', hv', hf, .inl h⟩
  · exact ⟨Ω', hv', hf, .inr ⟨M, hR q₀ d Ω' M L (hM q₀ d Ω' M L)⟩⟩

end Shared
