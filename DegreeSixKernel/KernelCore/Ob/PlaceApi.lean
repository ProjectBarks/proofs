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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Ob.IsoApi
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Placement of cubic subfields inside the order. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.Ob

open NumberField IsDedekindDomain DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ap

noncomputable section
/-- **Contract.** Two commuting integral elements have a common conjugate in `O`. -/
def BaseC : Prop :=
  ∀ (Z : Setup), OrderApi Z → ∀ S : Md, (∀ v, Z.Ram v → v ∈ S.V) →
    ∀ x y : Z.D, IsIntegral ℤ x → IsIntegral ℤ y → Commute x y →
    ∃ c : Z.D, c ≠ 0 ∧ c⁻¹ * x * c ∈ Z.O ∧ c⁻¹ * y * c ∈ Z.O

/-- An involution together with the places `S₀` at which `k0` ramifies. -/
structure Placed (Z : Setup) where
  I : Invol Z
  S₀ : Md
  ram : ∀ v, Z.Ram v → v ∈ S₀.V
  ramR : RamR S₀.m I.r
  out : ∀ v ∉ S₀.V, 5 ≤ v.prime ∧ ¬ (v.prime : ℤ) ∣ I.r
  /-- Every cubic inert on `S₀` embeds in `Cn`. -/
  emb : ∀ (g : Cub) (L : Type) [Field L] [NumberField L] (u : 𝓞 L), Inert S₀.m g →
    IsField L g u → ∃ ψ : L →ₐ[ℚ] Z.D, ∀ y, Commute (ψ y) I.s
  /-- Some cubic inert on `S` has a root in `Cn` that is integral on `S`. -/
  ref : ∀ S : Md, S₀.V ⊆ S.V →
    ∃ (g : Cub) (L : Type) (_ : Field L) (_ : NumberField L) (u : 𝓞 L) (ψ : L →ₐ[ℚ] Z.D),
      Inert S.m g ∧ IsField L g u ∧ (∀ y, Commute (ψ y) I.s) ∧ Dm S.V 0 (ψ u)

/-- **Contract.** -/
def PlaceC : Prop := Arith → BaseC → ∀ (Z : Setup), OrderApi Z → Nonempty (Placed Z)

/-- **Contract.** A root of a cubic close to `f₀` can be moved close to `θ₀` inside `Cn`, and
`J₀` can be moved to a nearby element commuting with it. The loss `b` is uniform. -/
def NearC : Prop := Arith →
  ∀ (Z : Setup), OrderApi Z → ∀ (I : Invol Z) (S : Md) (f₀ : Cub) (θ₀ J₀ : Z.D),
    Inert S.m f₀ → Commute θ₀ I.s → ev f₀ θ₀ = 0 → Dm S.V 0 θ₀ →
    AntiS I J₀ → Commute J₀ θ₀ → J₀ ≠ 0 →
    ∃ b : ℕ, ∀ (k : ℕ) (g : Cub) (θ : Z.D), g.Cong (S.m ^ (k + b + 1)) f₀ →
      Commute θ I.s → ev g θ = 0 →
      ∃ X J : Z.D, UnC I X ∧ Dm S.V k (X⁻¹ * θ * X - θ₀) ∧
        AntiS I J ∧ Commute J (X⁻¹ * θ * X) ∧ Dm S.V k (J - J₀)

end

end KernelCore.Ob
end
