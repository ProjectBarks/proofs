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

public import SuperApproximation.Shared.CoverLadder
public import SuperApproximation.Escape.Escape
public import SuperApproximation.Product.Factors
public import SuperApproximation.Algebraic.Semisimple
public import SuperApproximation.BoundedAffine.Bounded
public import SuperApproximation.Nori.Quasi
public import SuperApproximation.Nori.Layers
public import SuperApproximation.Product.Main
public import SuperApproximation.Cocycles.Main
public import SuperApproximation.Algebraic.Necessity

/-!
# The ladder in the models and the assembly of the theorem
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Chain

open Shared SuperApproximation

theorem nonConc : NonConcC := Expansion.nonConc (Calculus.escape Shared.zariski)

theorem selection : SelectionC := Expansion.selection nonConc

theorem factors : FactorsC :=
  ProductTheory.factors StrongApprox.strong StrongApprox.quasi Expansion.gowers
    (ProductTheory.product StrongApprox.strong StrongApprox.quasi Expansion.gowers)
    (ProductTheory.hier StrongApprox.strong StrongApprox.placeSpan)

theorem cosets : CosetsC := Expansion.cosets StrongApprox.strong nonConc StrongApprox.noCommon

theorem bounded : BoundedC :=
  Expansion.bounded Expansion.varju factors cosets StrongApprox.strong StrongApprox.layers StrongApprox.quasi
    Expansion.gowers

theorem commWidth : CommWidthC := Expansion.commWidth StrongApprox.strong factors StrongApprox.layers

theorem affBounded : AffBoundedC :=
  Expansion.affBounded Expansion.varju factors cosets StrongApprox.strong StrongApprox.layers StrongApprox.quasi
    Expansion.gowers ProductTheory.cocycle (Shared.vecSelection selection)

theorem affCommWidth : AffCommWidthC :=
  Expansion.affCommWidth StrongApprox.strong factors StrongApprox.layers ProductTheory.cocycle

/-- Growth in the adjoint model. -/
theorem grows (hD : DeepC) : ForModels fun M => M.Grows := fun q₀ d Ω M =>
  Shared.ladder _ _ _ _ _ (Expansion.inv_mem_gens M.valid.2.2) (Expansion.mfam M)
    (Expansion.mker_kcomm M) (bounded q₀ d Ω M) (commWidth q₀ d Ω M) (hD q₀ d Ω M)

/-- Exact covers in the affine model. -/
theorem covers (hD : AffDeepC) :
    ForAff fun {q₀ _ Ω} M => CoverGrowth (gens Ω) (moduli q₀) M.kA := fun q₀ d Ω M =>
  Shared.coverLadder _ _ _ _ _ (Expansion.inv_mem_gens M.valid.2.2) (Expansion.afam M)
    (Expansion.kA_kcomm M) (affBounded q₀ d Ω M) (affCommWidth q₀ d Ω M) (hD q₀ d Ω M)

/-- Super-approximation in the linked adjoint model. -/
theorem linked (hD : DeepC) (hM : MultC) {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}
    {M : Model q₀ d Ω} {c B : ℕ} {J : ℕ → Subgroup (SuperApproximation.gen Ω)} (hL : Linked M c B J) :
    SuperApprox q₀ Ω :=
  let ⟨δ, hδ, h⟩ := hM q₀ d Ω M c B J hL
  Shared.lift q₀ d Ω M c B J hL δ hδ h (grows hD q₀ d Ω M)

/-- Sufficiency for perfect groups. -/
theorem suff (hD : DeepC) (hM : MultC) (hA : AffDeepC) (hS : AffSetupC) {q₀ d : ℕ}
    {Ω : Finset (GL (Fin d) ℚ)} (hv : Valid q₀ Ω) (hP : IsPerfect (G0 Ω)) :
    SuperApprox q₀ Ω := by
  rcases finite_or_infinite (SuperApproximation.gen Ω) with h | h
  · exact (Expansion.transferUp q₀ d Ω hv).1 h
  obtain ⟨Ω', hv', hf, h'⟩ := hS q₀ d Ω hv h hP
  refine (Expansion.transferUp q₀ d Ω hv).2 Ω' hv' hf ?_
  rcases h' with ⟨M, c, B, J, hL⟩ | ⟨M, hM'⟩
  · exact linked hD hM hL
  · exact hM' (covers hA q₀ d Ω' M)

/-- The main theorem from the remaining intermediate statements. -/
theorem conclude (hD : DeepC) (hM : MultC) (hA : AffDeepC) (hS : AffSetupC)
    (hG : ∀ {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}, (∀ g ∈ Ω, InGL q₀ g) →
      (∀ g ∈ Ω, g⁻¹ ∈ Ω) → Infinite (SuperApproximation.gen Ω) → SuperApprox q₀ Ω →
      SpectralGap q₀ Ω) :
        ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), 1 ≤ q₀ →
      (∀ g ∈ Ω, SuperApproximation.InGL q₀ g) → (∀ g ∈ Ω, g⁻¹ ∈ Ω) →
      (1 ≤ d → Infinite (SuperApproximation.gen Ω) →
        (SuperApproximation.SuperApprox q₀ Ω ↔ SuperApproximation.IsPerfect (SuperApproximation.G0 Ω)) ∧ (SuperApproximation.IsPerfect (SuperApproximation.G0 Ω) → SuperApproximation.SpectralGap q₀ Ω)) ∧
      (SuperApproximation.IsSemisimple (SuperApproximation.G0 Ω) → SuperApproximation.SuperApprox q₀ Ω) ∧
      (SuperApproximation.IsAbsAlmostSimple (SuperApproximation.G0 Ω) → SuperApproximation.SuperApprox q₀ Ω) := by
  intro q₀ d Ω hq hΩ hs
  have hv : Valid q₀ Ω := ⟨hq, hΩ, hs⟩
  have S := suff hD hM hA hS hv
  exact ⟨fun hd hi => ⟨⟨ModelSetup.necessity Expansion.transferDown q₀ d Ω hv hd hi, S⟩,
      fun hP => hG hΩ hs hi (S hP)⟩,
    fun h => S (ModelSetup.semisimplePerfect d Ω (.inl h)),
    fun h => S (ModelSetup.semisimplePerfect d Ω (.inr h))⟩

end ProductTheory.Chain
