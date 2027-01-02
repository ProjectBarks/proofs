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

public import SuperApproximation.Local.Setup

/-!
# Interface for the local construction

`LocAt M na nz c₀ ρ T θ` is what the gluing needs from the local construction for given
depths `na` and `nz`, number `T` of units and ratio `θ > 0`.

The set `A` comes with a lower bound on its mass under the walk of length `n`. From this bound and the ratio `θ` one derives
`Cfg.Picks` for `A` and for `A² ∩ X.S.H` by `NC.picks`.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Finset
open SuperApproximation (gen)
open Shared (Model gens)
open Calculus.Ad (Cfg)
open Calculus.Ad.Cfg (cp t wt dp Thin Fl)
open Real (exp)

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

/-- The local construction for a fixed number `T` of units and a fixed ratio `θ`. -/
structure LocAt (M : Model q₀ d Ω) (na nz c₀ : ℕ) (ρ : ℝ) (T : ℕ) (θ : ℝ) where
  /-- The length of the words used. -/
  B : ℕ
  /-- The least unit. -/
  t₀ : ℕ
  /-- The least weight. -/
  L₀ : ℝ
  /-- The allowed loss of mass per unit weight. -/
  ε : ℝ
  /-- The length of the walk per unit weight. -/
  K : ℝ
  ε_pos : 0 < ε
  K_nonneg : 0 ≤ K
  gen : ∀ {X : Cfg M} (f : Fin M.𝔤.r) (C : Finset X.I) (A : Finset (gen Ω)) (n : ℕ),
    X.na = na → X.T = T → c₀ ≤ X.c → (∀ p ∈ X.l.primeFactors, t₀ ≤ X.unit p) →
    Thin C → (∀ i ∈ C, (cp i).i = f) → L₀ ≤ wt C → θ * wt (univ : Finset X.I) ≤ wt C →
    (∀ a ∈ A, a⁻¹ ∈ A) → K * (1 + wt C) ≤ n →
    exp (-ε * wt C) ≤ Expansion.pr (gens Ω) n (· ∈ A) →
    ∃ C' ⊆ C, ρ * wt C ≤ wt C' ∧ Fl (A : Set (gen Ω)) B C' (dp nz) X.S.m

end

end StrongApprox.Gl
