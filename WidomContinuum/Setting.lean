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

public import WidomContinuum.Defs

@[expose] public section

/-!
# The lemniscate setting and the parts of the proof

Route. A continuum `K` is rescaled and enclosed in a lemniscate `L = {∏ i, ‖z - x i‖ ≤ 1}` of
capacity `1` whose exterior map `ψ` is explicit. All estimates are made for `L`.
Section, equation, lemma and proposition numbers in the comments of this library refer to the
informal proof reproduced in `PROOF.md`.

The propositions `DistortionC`, `GreenC`, `KernelC`, `WeightC` and `DualC` state the parts of
the proof. Each of them is proved in a later module.
-/

namespace WidomContinuum.Proof.Core

open Real

noncomputable section

/-- `∏ i, ‖z - x i‖`. -/
def prodNorm {N : ℕ} (x : Fin N → ℂ) (z : ℂ) : ℝ := ∏ i, ‖z - x i‖

/-- The filled lemniscate of capacity `1`. -/
def lemniscate {N : ℕ} (x : Fin N → ℂ) : Set ℂ := {z | prodNorm x z ≤ 1}

/-- The Green function of the lemniscate, `0` on it. -/
def green {N : ℕ} (x : Fin N → ℂ) (z : ℂ) : ℝ := Real.log (max (prodNorm x z) 1) / N

/-- The exterior of the unit disc. -/
def ext : Set ℂ := {w | 1 < ‖w‖}

/-- The point `exp (s + i θ)`. -/
def wpt (s θ : ℝ) : ℂ := Complex.exp (s + θ * Complex.I)

/-- Integral over one period `[0, 2π]`. -/
def circ (f : ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..2 * π, f θ

/-- A connected lemniscate of capacity `1` with its exterior conformal map. -/
structure Setting where
  N : ℕ
  x : Fin N → ℂ
  /-- Exterior map `{‖w‖ > 1} → ℂ \ L`. -/
  ψ : ℂ → ℂ
  /-- `ψ w = w * h w⁻¹`, with `h` holomorphic on the unit disc. -/
  h : ℂ → ℂ
  N_pos : 1 ≤ N
  compact : IsCompact (lemniscate x)
  connected : IsConnected (lemniscate x)
  /-- The lemniscate has diameter at least `1/2`. -/
  spread : ∃ a ∈ lemniscate x, ∃ b ∈ lemniscate x, (1 / 2 : ℝ) ≤ ‖a - b‖
  holo : DifferentiableOn ℂ ψ ext
  inj : Set.InjOn ψ ext
  image : ψ '' ext = (lemniscate x)ᶜ
  eval : ∀ w ∈ ext, ∏ i, (ψ w - x i) = w ^ N
  h_holo : DifferentiableOn ℂ h (Metric.ball 0 1)
  h_zero : h 0 = 1
  h_eq : ∀ w ∈ ext, ψ w = w * h w⁻¹

namespace Setting
variable (E : Setting)
/-- The lemniscate. -/
def L : Set ℂ := lemniscate E.x
/-- Its Green function. -/
def G : ℂ → ℝ := green E.x
/-- The level line `{G = s}`, parametrized by harmonic measure. -/
def pt (s θ : ℝ) : ℂ := E.ψ (wpt s θ)
/-- Distance from the level line to `L`. -/
def dist (s θ : ℝ) : ℝ := Metric.infDist (E.pt s θ) E.L
end Setting

/-! ### Shared interface predicates -/

/-- Lemma 5: polynomial distortion along the level line. -/
def LevelDistortion (E : Setting) (s C : ℝ) (b : ℕ) : Prop :=
  ∀ θ t : ℝ, |t| ≤ π →
    ‖E.pt s (θ + t) - E.pt s θ‖ ≤ C * (1 + |t| / s) ^ b * E.dist s θ ∧
    E.dist s θ ≤ C * (1 + |t| / s) ^ b * E.dist s (θ + t)

/-- One half of (2.3). -/
def DerivBound (E : Setting) (s C : ℝ) : Prop :=
  ∀ θ : ℝ, s * ‖deriv E.ψ (wpt s θ)‖ ≤ C * E.dist s θ

/-- Lemma 7 (packing), written with `dθ = s dλ`. -/
def Packing (C s : ℝ) (ζ : ℝ → ℂ) (d : ℝ → ℝ) : Prop :=
  ∀ (c : ℂ) (R : ℝ), 0 < R →
    circ (fun θ => if ‖ζ θ - c‖ ≤ R ∧ d θ ≤ R then d θ ^ 2 else 0) ≤ C * s * R ^ 2

/-- Smoothed mass `∫ (1 + ‖c - v‖ / r)⁻⁶ dμ(v)` of the atomic measure `μ = ∑ ω i δ_{v i}`. -/
def smooth {k : ℕ} (v : Fin k → ℂ) (ω : Fin k → ℝ) (c : ℂ) (r : ℝ) : ℝ :=
  ∑ i, ω i / (1 + ‖c - v i‖ / r) ^ 6

/-- The dyadic scale `2 ^ j`. -/
def scale (j : ℤ) : ℝ := (2 : ℝ) ^ j

/-- Some point of the curve lies within `r` of `x`. -/
def Active (ζ : ℝ → ℂ) (x : ℂ) (r : ℝ) : Prop := ∃ θ : ℝ, ‖ζ θ - x‖ ≤ r

/-- Content of Lemmas 3, 4 and 8: an atomic measure of mass at most `1` on `L` such that, at
every `x ∈ L`, the quantity `(smooth x (2^j) / s) ^ (-1/2)` has a majorant `β j` that is
summable over the active dyadic scales `j ≤ J`. -/
def MassData (C s : ℝ) (J : ℤ) (L : Set ℂ) (ζ : ℝ → ℂ) {k : ℕ} (v : Fin k → ℂ)
    (ω : Fin k → ℝ) : Prop :=
  (∀ i, v i ∈ L) ∧ (∀ i, 0 ≤ ω i) ∧ ∑ i, ω i ≤ 1 ∧
  ∀ x ∈ L, ∃ β : ℤ → ℝ, (∀ j, 0 ≤ β j) ∧
    (∀ j ≤ J, Active ζ x (scale j) → s ≤ β j ^ 2 * smooth v ω x (scale j)) ∧
    ∀ F : Finset ℤ, (∀ j ∈ F, j ≤ J ∧ Active ζ x (scale j)) → ∑ j ∈ F, β j ≤ C

/-- `a(θ, z) = (d / ‖ζ - z‖) ^ 4`. -/
def kern (ζ : ℝ → ℂ) (d : ℝ → ℝ) (θ : ℝ) (z : ℂ) : ℝ := (d θ / ‖ζ θ - z‖) ^ 4

/-- Conclusion of Proposition 9, written with `dθ = s dλ`:
`∫ y dλ ≤ C / s` and `∫ a(θ, z) / y dλ ≤ C`. -/
def GoodWeight (C s : ℝ) (L : Set ℂ) (ζ : ℝ → ℂ) (d y : ℝ → ℝ) : Prop :=
  Measurable y ∧ (∃ lo hi : ℝ, 0 < lo ∧ ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), lo ≤ y θ ∧ y θ ≤ hi) ∧
  circ y ≤ C ∧ ∀ z ∈ L, circ (fun θ => kern ζ d θ z / y θ) ≤ C * s

/-- Conclusion of Lemma 6 for one point of the level line, with degree bound `n`. -/
def HasKernel (E : Setting) (s C : ℝ) (n : ℕ) (θ : ℝ) : Prop :=
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ n ∧ Q.eval (E.pt s θ) = 1 ∧
    ∀ z ∈ E.L, ‖Q.eval z‖ ≤ C * (E.dist s θ / ‖E.pt s θ - z‖) ^ 3

/-! ### The parts of the proof -/

/-- **Distortion.** Bounded size, (2.3), Lemma 5 and Lemma 7. -/
def DistortionC : Prop :=
  ∃ (C D : ℝ) (b : ℕ), 0 < C ∧ 1 ≤ D ∧ ∀ E : Setting,
    (∀ a ∈ E.L, ∀ c ∈ E.L, ‖a - c‖ ≤ D) ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      (∀ θ : ℝ, ∀ z ∈ E.L, ‖E.pt s θ - z‖ ≤ D) ∧
      DerivBound E s C ∧ LevelDistortion E s C b ∧ Packing C s (E.pt s) (E.dist s)

/-- **Green.** Lemmas 3, 4 and 8, packaged as `MassData`. -/
def GreenC : Prop :=
  ∀ (D : ℝ) (J : ℤ), ∃ C : ℝ, ∀ (E : Setting) (s : ℝ), 0 < s → s ≤ 1 / 2 →
    (∀ a ∈ E.L, ∀ c ∈ E.L, ‖a - c‖ ≤ D) →
    ∃ (k : ℕ) (v : Fin k → ℂ) (ω : Fin k → ℝ), MassData C s J E.L (E.pt s) v ω

/-- **Kernel.** Lemma 6, given Lemma 5. -/
def KernelC : Prop :=
  ∀ (Cd : ℝ) (b : ℕ), ∃ (l : ℕ) (C : ℝ), 1 ≤ l ∧ ∀ (E : Setting) (m : ℕ), 2 ≤ m →
    LevelDistortion E (1 / m) Cd b → ∀ θ : ℝ, HasKernel E (1 / m) C (l * m) θ

/-- **Weight.** Proposition 9 in an abstract form. -/
def WeightC : Prop :=
  ∀ (Cp Cg D : ℝ), ∃ (J : ℤ) (C : ℝ),
    ∀ (s : ℝ) (L : Set ℂ) (ζ : ℝ → ℂ) (d : ℝ → ℝ) (k : ℕ) (v : Fin k → ℂ) (ω : Fin k → ℝ),
      0 < s → s ≤ 1 / 2 → L.Nonempty → Continuous ζ → Continuous d →
      (∀ θ, 0 < d θ ∧ d θ = Metric.infDist (ζ θ) L) →
      (∀ θ, ∀ z ∈ L, ‖ζ θ - z‖ ≤ D) →
      Packing Cp s ζ d → MassData Cg s J L ζ v ω →
      ∃ y : ℝ → ℝ, GoodWeight C s L ζ d y

/-- **Duality and assembly of Section 5.** -/
def DualC : Prop :=
  ∀ Ck Cd Cw B : ℝ, ∃ C : ℝ, ∀ (E : Setting) (n : ℕ) (s : ℝ) (y : ℝ → ℝ),
    1 ≤ n → 0 < s → s ≤ 1 / 2 → n * s ≤ B →
    DerivBound E s Cd → (∀ θ, HasKernel E s Ck n θ) →
    GoodWeight Cw s E.L (E.pt s) (E.dist s) y →
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = n ∧ ∀ z ∈ E.L, ‖p.eval z‖ ≤ C

end

end WidomContinuum.Proof.Core
