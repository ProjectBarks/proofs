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
# Global weak solutions and scaling laws with infinite mass for the wave kinetic equation

We consider the isotropic four-wave kinetic equation of the three-dimensional cubic nonlinear
Schrödinger equation, in the weak formulation with interacting condensate of M. Escobedo and
J. J. L. Velázquez, *On the theory of weak turbulence for the nonlinear Schrödinger equation*,
Mem. Amer. Math. Soc. 238 (2015), no. 1124, arXiv:1305.5746 (Definition 2.2 of v1). The variable
`x` is the frequency `|k|²` and `g` is the mass measure.

Escobedo and Velázquez proved global existence of weak solutions for finite mass. For data
decaying like `x^(-ρ)` with `1/2 < ρ < 1` they left global existence open (Section 2.5) and
conjectured that the characteristic scale of the transfer grows like `t^(1/(2ρ-1))` and the mass
at low frequencies like `t^((1-ρ)/(2ρ-1))`, with self-similar solutions describing the transfer
(Section 5.1.2). Both questions are listed as open problems in Section 5.2.

The class `X_ρ` imposes the decay condition only for `r ≥ 1`. The laws are stated up to
multiplicative constants, with the accumulated mass measured on `[0, 8]` and the front defined
as the largest radius at which `W` has doubled. Section numbers refer to arXiv:1305.5746v1.
-/

@[expose] public section

open MeasureTheory Set

namespace WaveKinetic

noncomputable section

/-- A nonnegative Radon measure on `[0, ∞)`, seen as a Borel measure on `ℝ`. -/
def IsRadon (g : Measure ℝ) : Prop :=
  g (Iio 0) = 0 ∧ ∀ R : ℝ, g (Iic R) ≠ ⊤

/-- `W_g(r) = ∫ (r - x)₊ dg(x)`. -/
def W (g : Measure ℝ) (r : ℝ) : ℝ := ∫ x, max (r - x) 0 ∂g

/-- `P_g(r) = W_g(r) / r`. -/
def P (g : Measure ℝ) (r : ℝ) : ℝ := W g r / r

/-- `N_g(r) = g([0, r])`. -/
def N (g : Measure ℝ) (r : ℝ) : ℝ := (g (Icc 0 r)).toReal

/-- `β = 1 / (2ρ - 1)`. -/
def beta (ρ : ℝ) : ℝ := 1 / (2 * ρ - 1)

/-- `γ = (1 - ρ) β`. -/
def gamma (ρ : ℝ) : ℝ := (1 - ρ) * beta ρ

/-- `‖g‖_ρ = sup_{r ≥ 1} r^(ρ-2) W_g(r) ≤ A`. The bound is imposed only for `r ≥ 1`. -/
def NormLE (ρ : ℝ) (g : Measure ℝ) (A : ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → W g r ≤ A * r ^ (2 - ρ)

/-- Membership in `X_ρ = {g : ‖g‖_ρ < ∞}`, a class that contains measures of infinite mass. -/
def InX (ρ : ℝ) (g : Measure ℝ) : Prop := IsRadon g ∧ ∃ A : ℝ, NormLE ρ g A

/-- `Λ(t) = (A² t)^β`. -/
def Lam (ρ A t : ℝ) : ℝ := (A ^ 2 * t) ^ beta ρ

/-- Continuous compactly supported functions on `[0, ∞)` (values on `(-∞, 0)` are irrelevant). -/
def IsCc (φ : ℝ → ℝ) : Prop := Continuous φ ∧ ∃ R : ℝ, ∀ x, R ≤ x → φ x = 0

/-- `C²` compactly supported functions on `[0, ∞)`, given by `C²` extensions to `ℝ`. -/
def IsTest (φ : ℝ → ℝ) : Prop := ContDiff ℝ 2 φ ∧ ∃ R : ℝ, ∀ x, R ≤ x → φ x = 0

/-- One term of the collision kernel:
`min(√p, √q, √s, √(p+q-s)₊) / √(pqs) * (φ(p+q-s) + φ(s) - φ(p) - φ(q))`. -/
def term (φ : ℝ → ℝ) (p q s : ℝ) : ℝ :=
  min (min √p √q) (min √s √(max (p + q - s) 0)) / √(p * q * s) *
    (φ (p + q - s) + φ s - φ p - φ q)

/-- The average of `term` over the six permutations of `(x, y, z)`, for `x, y, z > 0`
(arXiv:1305.5746v1, Proposition 2.21). -/
def permKernel (φ : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (term φ x y z + term φ y x z + term φ x z y + term φ z x y + term φ y z x + term φ z y x) / 6

/-- The kernel at an ordered triple `a ≤ b ≤ c`, in the ordered form of Escobedo and Velázquez
(arXiv:1305.5746v1, Lemma 2.23), divided by `√(abc)`. -/
def sortedKernel (φ : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  if b ≤ 0 then 0 else
    (1 / 3) * ((φ (c + (b - a)) + φ (c - (b - a)) - 2 * φ c) / √(b * c) +
      (if a + b - c ≤ 0 then 0 else
        √((a + b - c) / (a * b * c)) * (φ c + φ (a + b - c) - φ a - φ b)))

/-- The kernel `K[φ](x, y, z)` on `[0, ∞)³`: the average `permKernel`, extended by continuity
to the boundary. -/
def kernel (φ : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  sortedKernel φ (min (min x y) z) (max (min x y) (min (max x y) z)) (max (max x y) z)

/-- The product measure `g ⊗ g ⊗ g`. -/
def cube (g : Measure ℝ) : Measure (ℝ × ℝ × ℝ) := g.prod (g.prod g)

/-- `∫∫∫ K[φ] dg dg dg`. -/
def collision (g : Measure ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ p, kernel φ p.1 p.2.1 p.2.2 ∂(cube g)

/-- A weak solution in `X_ρ` on the time interval `I`: a vaguely continuous curve in `X_ρ`,
bounded in norm on compact subintervals, that satisfies the integral identity of the weak
formulation with interacting condensate (arXiv:1305.5746v1, Definition 2.2) for time-independent
test functions. -/
structure IsWeakSolution (ρ : ℝ) (I : Set ℝ) (g : ℝ → Measure ℝ) : Prop where
  mem : ∀ t ∈ I, InX ρ (g t)
  cont : ∀ φ, IsCc φ → ContinuousOn (fun t => ∫ x, φ x ∂(g t)) I
  bdd : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∃ A : ℝ, ∀ τ ∈ Icc s t, NormLE ρ (g τ) A
  weak : ∀ s ∈ I, ∀ t ∈ I, s < t → ∀ φ, IsTest φ →
    (∫ x, φ x ∂(g t)) - (∫ x, φ x ∂(g s)) = ∫ τ in s..t, collision (g τ) φ

/-- The radii at which `W` has at least doubled, together with `1`. -/
def frontSet (g : ℝ → Measure ℝ) (t : ℝ) : Set ℝ :=
  {r | 1 ≤ r ∧ 2 * W (g 0) r ≤ W (g t) r} ∪ {1}

/-- The front `sup ({r ≥ 1 : W(t, r) ≥ 2 W(0, r)} ∪ {1})`. -/
def front (g : ℝ → Measure ℝ) (t : ℝ) : ℝ := sSup (frontSet g t)

/-- The self-similar evolution `∫ ψ dg_t = t^γ ∫ ψ(t^β x) dΦ(x)`. -/
def selfSimilar (ρ : ℝ) (Φ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (t ^ gamma ρ) • Φ.map (fun x => t ^ beta ρ * x)

/-- A self-similar profile: a measure in `X_ρ` whose self-similar evolution is a weak solution
on `(0, ∞)`. -/
def IsProfile (ρ : ℝ) (Φ : Measure ℝ) : Prop :=
  InX ρ Φ ∧ IsWeakSolution ρ (Ioi 0) (selfSimilar ρ Φ)

/-- `kernel` is the continuous extension of the permutation average to `[0, ∞)³`. -/
def KernelSpec : Prop :=
  ∀ φ, IsTest φ →
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → kernel φ x y z = permKernel φ x y z) ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ => kernel φ p.1 p.2.1 p.2.2)
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}

/-- Global existence and control of the tail. Every measure in `X_ρ` starts a weak solution on
`[0, ∞)`. With a constant `C` depending only on `ρ`, every such solution whose initial datum has
norm at most `A` drifts at most `C A³ t r^(3-3ρ)` beyond the scale `(C A² t)^β`, and its mass
below `r` is at most `C A max(r, 1, Λ(t))^(1-ρ)`. -/
def Existence (ρ : ℝ) : Prop :=
  (∀ g₀ : Measure ℝ, InX ρ g₀ → ∃ g : ℝ → Measure ℝ, g 0 = g₀ ∧ IsWeakSolution ρ (Ici 0) g) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → Measure ℝ) (A : ℝ), IsWeakSolution ρ (Ici 0) g →
    NormLE ρ (g 0) A → ∀ t : ℝ, 0 ≤ t →
      (∀ r : ℝ, max 1 ((C * A ^ 2 * t) ^ beta ρ) ≤ r →
        0 ≤ W (g t) r - W (g 0) r ∧ W (g t) r - W (g 0) r ≤ C * A ^ 3 * t * r ^ (3 - 3 * ρ)) ∧
      (∀ r : ℝ, 0 < r → N (g t) r ≤ C * A * (max (max r 1) (Lam ρ A t)) ^ (1 - ρ))

/-- Accumulation of mass near the origin and position of the front. For data with `W(0, r)`
between `κ A r^(2-ρ)` and `A r^(2-ρ)` for `r ≥ 1`, every weak solution has `P(t, 8)` and
`N(t, 8)` comparable to `A Λ^(1-ρ)` and its front comparable to `Λ = (A² t)^β`, once `Λ` is
large. The constants depend only on `ρ` and `κ`. -/
def Scaling (ρ : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∃ c C L₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < L₀ ∧
    ∀ (g : ℝ → Measure ℝ) (A : ℝ), IsWeakSolution ρ (Ici 0) g →
      (∀ r : ℝ, 1 ≤ r → κ * A * r ^ (2 - ρ) ≤ W (g 0) r ∧ W (g 0) r ≤ A * r ^ (2 - ρ)) →
      ∀ t : ℝ, 0 < t → L₀ ≤ Lam ρ A t →
        c * A * Lam ρ A t ^ (1 - ρ) ≤ P (g t) 8 ∧ P (g t) 8 ≤ N (g t) 8 ∧
        N (g t) 8 ≤ C * A * Lam ρ A t ^ (1 - ρ) ∧
        BddAbove (frontSet g t) ∧ c * Lam ρ A t ≤ front g t ∧ front g t ≤ C * Lam ρ A t

/-- Self-similar profiles. There is a profile with `W(r) ≥ r^(2-ρ)` for all `r > 0` and
`W(r) ≤ r^(2-ρ) + B r^(3-3ρ)` for large `r`. Every nonzero profile is absolutely continuous on
`(0, ∞)` and has an atom at `0`. -/
def Profiles (ρ : ℝ) : Prop :=
  (∃ (Φ : Measure ℝ) (B r₀ : ℝ), IsProfile ρ Φ ∧ 0 < B ∧ 0 < r₀ ∧
    (∀ r : ℝ, 0 < r → r ^ (2 - ρ) ≤ W Φ r) ∧
    (∀ r : ℝ, r₀ ≤ r → W Φ r ≤ r ^ (2 - ρ) + B * r ^ (3 - 3 * ρ))) ∧
  ∀ Φ : Measure ℝ, IsProfile ρ Φ → Φ ≠ 0 → Φ.restrict (Ioi 0) ≪ volume ∧ 0 < Φ {0}

/-- **Global weak solutions, scaling laws and self-similar profiles with infinite mass.**
The kernel is the continuous extension of the symmetrized collision kernel and, for every
`1/2 < ρ < 1`, each measure in `X_ρ` starts a global weak solution in `X_ρ`; for data with
`W(0, r)` comparable to `A r^(2-ρ)`, every such solution accumulates mass near the origin at rate
`A Λ^(1-ρ)` behind a front at scale `Λ = (A² t)^(1/(2ρ-1))`; a self-similar profile with that
tail exists; and every nonzero profile is absolutely continuous on `(0, ∞)` and carries a
condensate. This answers, in this range and class, the questions on global existence without
finite mass and on the conjectured transfer laws in Section 5.2 of arXiv:1305.5746v1. -/
theorem global_existence_scaling_profiles :
    KernelSpec ∧ ∀ ρ : ℝ, 1 / 2 < ρ → ρ < 1 → Existence ρ ∧ Scaling ρ ∧ Profiles ρ := sorry

end

end WaveKinetic
