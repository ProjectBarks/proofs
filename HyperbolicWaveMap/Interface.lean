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

public import HyperbolicWaveMap.Basic

/-!
# The reduced system and intermediate statements

The reduced profile system, amplitude coordinates, the notion of a smooth profile, and the
intermediate statements for the profile, the radial exterior and the covariant solver.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-!
## The reduced system and the intermediate statements

Numbers of sections, lemmas and formulas in the comments of this development refer to
`PROOF.md`. The reduced profile system (2.2) is used in the variable `t = log z`,
`z = r / (-t_phys)`. The shooting families are compared at `t = -τ0 / 2` through fixed
coordinates: the amplitude `amp` of `(ξ, h) = (G - z p - 1, q - 1)` in the eigenbasis of the
inner linearization, and the value of `p` itself. No Frobenius basis is needed.
-/

open Set Filter Topology Real
open scoped ContDiff

namespace WaveMapProof.Frame

noncomputable section

/-! ### The reduced system -/

/-- Right side for `G` in (2.2), `z = exp t`. -/
def rhsG (w t G q p : ℝ) : ℝ := G * (1 - q) + w * exp t * p

/-- Right side for `q` in (2.2). -/
def rhsQ (w t G q p : ℝ) : ℝ :=
  (G ^ 2 - w * exp t ^ 2 - 2 * exp t * G * p) / (1 - exp t ^ 2) - (p ^ 2 + q)

/-- Right side for `p` in (2.2). -/
def rhsP (w t G q p : ℝ) : ℝ :=
  -(1 - q) * p + exp t * G * (2 * q - w - 1) / (1 - exp t ^ 2)

/-- `(G, q, p)` solves (2.2) at every `t ∈ I`. -/
def IsSol (w : ℝ) (G q p : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt G (rhsG w t (G t) (q t) (p t)) t ∧
    HasDerivAt q (rhsQ w t (G t) (q t) (p t)) t ∧
    HasDerivAt p (rhsP w t (G t) (q t) (p t)) t

/-- Regular behavior at the center: `G / z`, `q / z²` and `p / z²` converge as `z → 0`. -/
def RegCenter (G q p : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, Tendsto (fun t => G t / exp t) atBot (𝓝 a) ∧
    Tendsto (fun t => q t / exp t ^ 2) atBot (𝓝 b) ∧
    Tendsto (fun t => p t / exp t ^ 2) atBot (𝓝 c)

/-- Regular behavior at the light cone: `(G, q, p)` approaches `(G1, (1+w)/2, c1)` at rate
`O(1 - z)`, with `G1 > 0`. -/
def RegCone (w : ℝ) (G q p : ℝ → ℝ) : Prop :=
  ∃ G1 c1 M : ℝ, 0 < G1 ∧ ∀ t ∈ Ico (-1 : ℝ) 0,
    |G t - G1| + |q t - (1 + w) / 2| + |p t - c1| ≤ M * (1 - exp t)

/-! ### Fixed amplitude coordinates -/

/-- `ω = √7 / 2`. -/
def om : ℝ := Real.sqrt 7 / 2

/-- `λ = -1/2 + iω`. -/
def lam : ℂ := ⟨-1 / 2, om⟩

/-- The complex number `β` with `(ξ, h) = 2 Re (β e)`, `e = ((1+λ)/2, 1)`. -/
def beta (ξ h : ℝ) : ℂ := ((h / 2 : ℝ) : ℂ) + (((h / 4 - ξ) / om : ℝ) : ℂ) * Complex.I

/-- The amplitude of `(ξ, h) = (G - z p - 1, q - 1)` at `t = log z`. -/
def amp (G q p : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-lam * t) * beta (G t - exp t * p t - 1) (q t - 1)

/-- The scale `e^{-τ0/2}`. -/
def sc (τ0 : ℝ) : ℝ := exp (-τ0 / 2)

/-- Parameters `(τ, δ)` of the forward family. -/
def fwdBox (C0 τ0 : ℝ) : Set (ℝ × ℝ) :=
  Icc (τ0 - 1) (τ0 + 1) ×ˢ Icc (-(C0 * sc τ0)) (C0 * sc τ0)

/-- Parameters `(δ, c1)` of the backward family. -/
def bwdBox (C0 τ0 : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(C0 * sc τ0)) (C0 * sc τ0) ×ˢ Icc (-(C0 * sc τ0)) (C0 * sc τ0)

/-- The values of a family at the matching point `t = -τ0/2` depend continuously on the
parameter. -/
def ContAt (D : Set (ℝ × ℝ)) (τ0 : ℝ) (G q p : ℝ × ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun d => (G d (-τ0 / 2), q d (-τ0 / 2), p d (-τ0 / 2))) D

/-! ### Intermediate statements -/

/-- **Forward shooting** (Sections 3 and 7). Solutions regular at the center, with core size
about `e^{-τ}` and `w = 1 + δ`, reach `t = -τ0/2` with amplitude close to `Cin e^{λτ}`. -/
def Forward : Prop :=
  ∃ Cin : ℂ, Cin ≠ 0 ∧ ∀ C0 η : ℝ, 0 < C0 → 0 < η → ∃ T : ℝ, ∀ τ0 : ℝ, T ≤ τ0 →
    ∃ G q p : ℝ × ℝ → ℝ → ℝ, ContAt (fwdBox C0 τ0) τ0 G q p ∧
      ∀ d ∈ fwdBox C0 τ0,
        IsSol (1 + d.2) (G d) (q d) (p d) (Iic (-τ0 / 2)) ∧ RegCenter (G d) (q d) (p d) ∧
        ‖amp (G d) (q d) (p d) (-τ0 / 2) - Cin * Complex.exp (lam * d.1)‖ ≤ η * sc τ0 ∧
        |p d (-τ0 / 2)| ≤ η * sc τ0

/-- **Backward shooting** (Sections 4 to 7). Solutions regular at the light cone, with
`w = 1 + δ` and `p ≈ c1` at the cone, reach `t = -τ0/2` with amplitude close to `K δ`. -/
def Backward : Prop :=
  ∃ (K : ℂ) (κ : ℝ), K ≠ 0 ∧ ∀ C0 η : ℝ, 0 < C0 → 0 < η → ∃ T : ℝ, ∀ τ0 : ℝ, T ≤ τ0 →
    ∃ G q p : ℝ × ℝ → ℝ → ℝ, ContAt (bwdBox C0 τ0) τ0 G q p ∧
      ∀ d ∈ bwdBox C0 τ0,
        IsSol (1 + d.1) (G d) (q d) (p d) (Ico (-τ0 / 2) 0) ∧ RegCone (1 + d.1) (G d) (q d) (p d) ∧
        ‖amp (G d) (q d) (p d) (-τ0 / 2) - K * d.1‖ ≤ η * sc τ0 ∧
        |p d (-τ0 / 2) - (d.2 + κ * d.1)| ≤ η * sc τ0

/-- One solution of (2.2) on `(0, 1)`, regular at both ends. -/
def Matched : Prop :=
  ∃ (w : ℝ) (G q p : ℝ → ℝ), 0 < w ∧ IsSol w G q p (Iio 0) ∧ RegCenter G q p ∧ RegCone w G q p

/-- **Matching** (Section 7). -/
def Match : Prop := Forward → Backward → Matched

/-- The profile equation for `g(s) = f(√s)`, `s = z²`, with `g1 = g'`, `g2 = g''`. -/
def profileODE (w s : ℝ) (g g1 g2 : ℂ) : ℂ :=
  ((4 * s * (1 - s) : ℝ) : ℂ) * g2 + ((6 - 6 * s + 4 * w * s : ℝ) : ℂ) * g1 -
    ((w * (w - 1) : ℝ) : ℂ) * g +
    Complex.I / (g.im : ℂ) * (((4 * s : ℝ) : ℂ) * g1 ^ 2 - ((w : ℂ) * g - ((2 * s : ℝ) : ℂ) * g1) ^ 2)

/-- A profile `f(z) = g(z²)` that is smooth on `s = z² ∈ [0, 1 + η]`, through the center and
across the light cone. `g1` and `g2` are its first two derivatives. -/
structure IsProfile (w η : ℝ) (g g1 g2 : ℝ → ℂ) : Prop where
  pos_w : 0 < w
  pos_η : 0 < η
  smooth : ContDiffOn ℝ ∞ g (Icc 0 (1 + η))
  d1 : ∀ s ∈ Icc 0 (1 + η), HasDerivWithinAt g (g1 s) (Icc 0 (1 + η)) s
  d2 : ∀ s ∈ Icc 0 (1 + η), HasDerivWithinAt g1 (g2 s) (Icc 0 (1 + η)) s
  upper : ∀ s ∈ Icc 0 (1 + η), 0 < (g s).im
  ode : ∀ s ∈ Icc 0 (1 + η), profileODE w s (g s) (g1 s) (g2 s) = 0

/-- **Regularity.** The matched solution gives a smooth profile. -/
def Regularity : Prop := Matched → ∃ (w η : ℝ) (g g1 g2 : ℝ → ℂ), IsProfile w η g g1 g2

/-- **Exterior and assembly** (Section 8). A smooth profile gives the blowup solution. -/
def Exterior : Prop :=
  ∀ (w η : ℝ) (g g1 g2 : ℝ → ℂ), IsProfile w η g g1 g2 → 
    ∃ (Z₀ Z₁ : HyperbolicWaveMap.E3 → ℂ) (g₀ : ℝ) (Z : HyperbolicWaveMap.Field) (w : ℝ) (f : ℝ → ℂ),
      ContDiff ℝ ∞ Z₀ ∧ ContDiff ℝ ∞ Z₁ ∧ (∀ x, Z₀ x ∈ HyperbolicWaveMap.H2) ∧ HyperbolicWaveMap.IsRadial Z₀ ∧ HyperbolicWaveMap.IsRadial Z₁ ∧
      (∃ (R : ℝ) (c : ℂ), ∀ x : HyperbolicWaveMap.E3, R < ‖x‖ → Z₀ x = c ∧ Z₁ x = 0) ∧
      0 < g₀ ∧ HyperbolicWaveMap.IsWaveMap 0 Z ∧ (∀ x, Z (-1, x) = Z₀ x ∧ HyperbolicWaveMap.dt Z (-1, x) = Z₁ x) ∧
      (∀ t ∈ Ico (-1 : ℝ) 0, HyperbolicWaveMap.hNorm (Z (t, 0)) (HyperbolicWaveMap.dt Z (t, 0)) = g₀ / (-t)) ∧
      (∀ (T : ℝ) (W : HyperbolicWaveMap.Field), HyperbolicWaveMap.IsWaveMap T W → (∀ x, W (-1, x) = Z₀ x ∧ HyperbolicWaveMap.dt W (-1, x) = Z₁ x) →
        ∀ p : ℝ × HyperbolicWaveMap.E3, -1 ≤ p.1 → p.1 < T → p.1 < 0 → W p = Z p) ∧
      (∀ T : ℝ, 0 < T → ¬ ∃ W : HyperbolicWaveMap.Field, HyperbolicWaveMap.IsWaveMap T W ∧
        ∀ x, W (-1, x) = Z₀ x ∧ HyperbolicWaveMap.dt W (-1, x) = Z₁ x) ∧
      (∀ T : ℝ, 0 < T → ¬ ∃ W : HyperbolicWaveMap.Field, HyperbolicWaveMap.IsWaveMap T W ∧
        ∀ p : ℝ × HyperbolicWaveMap.E3, -1 ≤ p.1 → p.1 < 0 → W p = Z p) ∧
      0 < w ∧ (∀ z ∈ Icc (0 : ℝ) 1, f z ∈ HyperbolicWaveMap.H2) ∧
      ∀ t ∈ Ico (-1 : ℝ) 0, ∀ x : HyperbolicWaveMap.E3, ‖x‖ ≤ -t →
        Z (t, x) = (((-t) ^ w : ℝ) : ℂ) * f (‖x‖ / (-t))

end

end WaveMapProof.Frame
end

section
/-!
## The radial exterior problem

The analytic core of `Exterior`, stated separately. Functions of `(t, r)`.
-/

open Set
open scoped ContDiff

namespace WaveMapProof.Frame

noncomputable section

/-- The self-similar field `(-t)^w g(r²/t²)` at `p = (t, r)`. -/
def selfSim (w : ℝ) (g : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (((-p.1) ^ w : ℝ) : ℂ) * g (p.2 ^ 2 / p.1 ^ 2)

/-- Partial derivative in `t`. -/
def dT (W : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun t => W (t, p.2)) p.1

/-- Partial derivative in `r`. -/
def dR (W : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun r => W (p.1, r)) p.2

/-- The radial wave map equation at `p = (t, r)`. -/
def RadialEq (W : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  -dT (dT W) p + dR (dR W) p + ((2 / p.2 : ℝ) : ℂ) * dR W p =
    -Complex.I * (-dT W p ^ 2 + dR W p ^ 2) / ((W p).im : ℂ)

/-- The open set `{(t, r) : t0 < t < 0, k0 (-t) < r}`. -/
def extDom (t0 k0 : ℝ) : Set (ℝ × ℝ) := {p | t0 < p.1 ∧ p.1 < 0 ∧ k0 * (-p.1) < p.2}

/-- A smooth radial wave map `W(t, r)` outside the cone. It agrees with the self-similar field
for `k0 < r/(-t) < k1` and is the constant `c` for `r - t > R`. -/
structure IsExterior (w η : ℝ) (g : ℝ → ℂ) (t0 k0 k1 R : ℝ) (c : ℂ) (W : ℝ × ℝ → ℂ) : Prop where
  t0_lt : t0 < -1
  one_le : 1 ≤ k0
  lt : k0 < k1
  le : k1 ^ 2 ≤ 1 + η
  smooth : ContDiffOn ℝ ∞ W (extDom t0 k0)
  upper : ∀ p ∈ extDom t0 k0, 0 < (W p).im
  eqn : ∀ p ∈ extDom t0 k0, RadialEq W p
  agree : ∀ p ∈ extDom t0 k0, p.2 < k1 * (-p.1) → W p = selfSim w g p
  const : ∀ p ∈ extDom t0 k0, R < p.2 - p.1 → W p = c

/-- **Radial exterior.** -/
def RadialExterior : Prop :=
  ∀ (w η : ℝ) (g g1 g2 : ℝ → ℂ), IsProfile w η g g1 g2 →
    ∃ (t0 k0 k1 R : ℝ) (c : ℂ) (W : ℝ × ℝ → ℂ), IsExterior w η g t0 k0 k1 R c W

/-- **Assembly** from the radial exterior. -/
def Assembly : Prop := RadialExterior → Exterior

end

end WaveMapProof.Frame
end

section
/-!
## A global solver for the covariant characteristic system

State `u = (a, b, Z)`. With `D₋ = ∂_t - ∂_x`, `D₊ = ∂_t + ∂_x`, coefficient `c` and offset `y0`:

* `D₋ a = c (-b - i (Re b) a)`
* `D₊ b = c (a - i (Re a) b)`
* `D₊ Z = c (Im Z + y0) a`

plus a source term. For `c = 1/x` and `Im Z + y0 > 0` this is the radial wave map system with
`D₊ Z = c (Im Z) a` and `D₋ Z = c (Im Z) b`.
-/

open Set
open scoped ContDiff

namespace WaveMapProof.Frame

noncomputable section

/-- State `(a, b, Z)`. -/
abbrev St := ℂ × ℂ × ℂ

/-- The nonlinearity of the covariant system. -/
def covN (c y0 : ℝ) (u : St) : St :=
  ((c : ℂ) * (-u.2.1 - Complex.I * (u.2.1.re : ℂ) * u.1),
   (c : ℂ) * (u.1 - Complex.I * (u.1.re : ℂ) * u.2.1),
   ((c * (u.2.2.im + y0) : ℝ) : ℂ) * u.1)

/-- Characteristic derivatives `(D₋ a, D₊ b, D₊ Z)` of a field. -/
def covD (X : ℝ × ℝ → St) (p : ℝ × ℝ) : St :=
  ((fderiv ℝ X p (1, -1)).1, (fderiv ℝ X p (1, 1)).2.1, (fderiv ℝ X p (1, 1)).2.2)

/-- `X` solves the system with coefficient `c` and source `S` at `p`. -/
def CovAt (c : ℝ × ℝ → ℝ) (y0 : ℝ) (S X : ℝ × ℝ → St) (p : ℝ × ℝ) : Prop :=
  covD X p = covN (c p) y0 (X p) + S p

/-- The open backward triangle of `(t, x)` down to time `0`, including its base. -/
def tri (t x : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ t ∧ |p.2 - x| ≤ t - p.1}

/-- **Global smooth solvability and local uniqueness** for the covariant system with
compactly supported coefficient, source and data. -/
def CovSolver : Prop :=
  ∀ (A y0 : ℝ) (c : ℝ × ℝ → ℝ) (S : ℝ × ℝ → St) (X0 : ℝ → St),
    0 < A → ContDiff ℝ ∞ c → ContDiff ℝ ∞ S → ContDiff ℝ ∞ X0 →
    (∀ p : ℝ × ℝ, A ≤ |p.1| ∨ A ≤ |p.2| → c p = 0 ∧ S p = 0) →
    (∀ x : ℝ, A ≤ |x| → X0 x = 0) →
    ∃ X : ℝ × ℝ → St, ContDiff ℝ ∞ X ∧ (∀ x, X (0, x) = X0 x) ∧ (∀ p, CovAt c y0 S X p) ∧
      ∀ (Y : ℝ × ℝ → St) (t x : ℝ), 0 ≤ t → ContDiff ℝ ∞ Y →
        (∀ y, |y - x| ≤ t → Y (0, y) = X0 y) → (∀ p ∈ tri t x, CovAt c y0 S Y p) →
        X (t, x) = Y (t, x)

/-- From the solver to the radial exterior. -/
def Reduction : Prop := CovSolver → RadialExterior

end

end WaveMapProof.Frame
end

end
