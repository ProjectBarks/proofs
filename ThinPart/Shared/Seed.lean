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

public import ThinPart.Shared.Approx

@[expose] public section

set_option linter.all false

/-!
# Splitting strong approximation on the top layer

`SeedC` asks, in the situation of `ApproxC`, for one nonzero nilpotent vector `x` of
`L / v L` such that every element `exp (t ad x)` of its one-parameter group is the reduction
of an element of `Rat.DeepOff L T n`. `SpreadC` deduces `ApproxC` from it.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Shared

open Matrix ThinPart Real OrbitGeom NumberField IsDedekindDomain

noncomputable section

/-- The truncated exponential `∑_{i < D} X^i / i!`. -/
def expT {k : Type} [Field k] {D : ℕ} (X : Mat D k) : Mat D k :=
  ∑ i ∈ Finset.range D, ((i.factorial : k)⁻¹) • X ^ i

/-- **Seed.** One full one-parameter unipotent group modulo `v` is reached. -/
def SeedC (A : Amb) : Prop :=
  ∃ p₀ : ℕ, ∀ (P : Arith A) (r : Rat P)
    (L : Submodule (𝓞 P.k) (Vec P.D P.k)) (v : Plc P.k),
    IsLattice L → (∀ y ∈ L, ∀ z ∈ L, br P.ck y z ∈ L) →
    p₀ < chr v → (chr v : 𝓞 P.k) ∉ v.asIdeal ^ 2 → SelfDualAt L v P.ck → r.EndAt L v →
    ∀ (T : Finset (Plc P.k)) (n : ℕ), v ∉ T →
      ∃ x ∈ L, ¬ InPow L v 1 x ∧ AgreeAt L v 1 (ad P.ck x ^ P.D) 0 ∧
        ∀ t : 𝓞 P.k, ∃ g : (Mat P.D P.k)ˣ, r.DeepOff L T n g ∧
          AgreeAt L v 1 (g : Mat P.D P.k) (expT ((t : P.k) • ad P.ck x))

/-- **Spread.** One full one-parameter group suffices for all unipotents. -/
def SpreadC (A : Amb) : Prop := SeedC A → ApproxC A

end

end Shared
