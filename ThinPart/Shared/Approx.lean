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

public import ThinPart.Shared.Core

@[expose] public section

set_option linter.all false

/-!
# Strong approximation on the top layer

Let `L` be a Lie lattice and `v` an unramified prime of large residue characteristic at which
`L` is self-dual and the order `𝓞 k [Γ]` is the full endomorphism ring of `L`. Consider the
automorphisms of `ck` over `k` that normalize the order, preserve `L` and are congruent to `1`
modulo `w^n` at every prime `w` of a finite set `T ∌ v`. For any fixed `e > 0`, every group
containing the `e`-th powers of these automorphisms fills all unipotent automorphisms of
`L / v L`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Shared

open Matrix ThinPart Real OrbitGeom NumberField IsDedekindDomain

noncomputable section

variable {A : Amb} {P : Arith A}

/-- At `v` the order `𝓞 k [Γ]` is the ring of endomorphisms of `L`. -/
def Rat.EndAt (r : Rat P) (L : Submodule (𝓞 P.k) (Vec P.D P.k)) (v : Plc P.k) : Prop :=
  ∀ M : Mat P.D P.k, (∃ d : 𝓞 P.k, d ∉ v.asIdeal ∧ d • M ∈ LieArith.repLat r.σ) ↔
    ∀ y ∈ L, InPow L v 0 (M *ᵥ y)

/-- `g` is an automorphism over `k` normalizing the order, preserving `L`, and congruent to
`1` modulo `w^n` for `w ∈ T`. -/
def Rat.DeepOff (r : Rat P) (L : Submodule (𝓞 P.k) (Vec P.D P.k)) (T : Finset (Plc P.k))
    (n : ℕ) (g : (Mat P.D P.k)ˣ) : Prop :=
  PreservesBracket P.ck (g : Mat P.D P.k) ∧
    (∀ M, LieArith.cju g M ∈ LieArith.repLat r.σ ↔ M ∈ LieArith.repLat r.σ) ∧
    (∀ y, (g : Mat P.D P.k) *ᵥ y ∈ L ↔ y ∈ L) ∧
    ∀ w ∈ T, AgreeAt L w n (g : Mat P.D P.k) 1

/-- **Approximation.** -/
def ApproxC (A : Amb) : Prop :=
  ∀ e : ℕ, 0 < e → ∃ p₀ : ℕ, ∀ (P : Arith A) (r : Rat P)
    (L : Submodule (𝓞 P.k) (Vec P.D P.k)) (v : Plc P.k),
    IsLattice L → (∀ y ∈ L, ∀ z ∈ L, br P.ck y z ∈ L) →
    p₀ < chr v → (chr v : 𝓞 P.k) ∉ v.asIdeal ^ 2 → SelfDualAt L v P.ck → r.EndAt L v →
    ∀ (T : Finset (Plc P.k)) (n : ℕ), v ∉ T → ∀ Y : Subgroup (Mat P.D P.k)ˣ,
      (∀ g, r.DeepOff L T n g → g ^ e ∈ Y) →
      ∀ u, UnipAt L v P.ck u → ∃ y ∈ Y, r.DeepOff L T n y ∧ AgreeAt L v 1 (y : Mat P.D P.k) u

end

end Shared
