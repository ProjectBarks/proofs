/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/HaarFiniteCoverLattice.lean, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/HaarFiniteCoverLattice.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.LieArith.Packing
public import ThinPart.BorelHarishChandra.Compact.QuotientLattice

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Haar Finite Cover Lattice -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.HaarFiniteCoverLattice.Construction

noncomputable section

/-! A finite-volume cover for inverse Haar measure makes a discrete
subgroup a lattice, deriving unimodularity from a fundamental domain. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem lattice_of_inverseHaar_finite_cover
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H) [DiscreteTopology Γ]
    (μ : Measure H) [IsHaarMeasure μ] [InnerRegular μ]
    (D : Set H) (hD : MeasurableSet D) (hfin : μ.inv D < ⊤)
    (hcover : ∀ x : H, ∃ c ∈ D, ∃ γ ∈ Γ, x = c * γ) : IntegralLattice.IsLattice Γ := by
  let : PolishSpace H := by
    let : UniformSpace H := IsTopologicalGroup.rightUniformSpace H
    let : IsRightUniformGroup H := ⟨rfl⟩
    let : CompleteSpace H := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace H
    let : (uniformity H).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
    infer_instance
  let : Countable Γ := (TopologicalSpace.separableSpace_iff_countable (α := Γ)).mp inferInstance
  obtain ⟨F, hFD, hFmeas, hF⟩ := FiniteDomainMeasureRigidity.Construction.exists_fundamentalDomain_subset_of_discrete Γ μ.inv D hD
    (fun x => by
      obtain ⟨c, hc, γ, hγ, rfl⟩ := hcover x
      refine ⟨⟨MulOpposite.op γ⁻¹, Γ.inv_mem hγ⟩, ?_⟩
      simpa using hc)
  have hFfin : μ.inv F < ⊤ := (measure_mono hFD).trans_lt hfin
  let : IsMulLeftInvariant μ.inv := InverseHaarTranslations.Construction.inverseHaar_left_invariant_of_finite_fundamentalDomain
    μ (NeZero.ne μ.inv) Γ F hFmeas hF hFfin
  exact QuotientMeasure.Construction.lattice_of_finite_fundamental_domain Γ μ.inv (NeZero.ne μ.inv) F hF hFfin

theorem packing_of_inverseHaar_finite_cover
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H) [DiscreteTopology Γ]
    (μ : Measure H) [IsHaarMeasure μ] [InnerRegular μ]
    (D : Set H) (hD : MeasurableSet D) (hfin : μ.inv D < ⊤)
    (hcover : ∀ x : H, ∃ c ∈ D, ∃ γ ∈ Γ, x = c * γ) : LieArith.Packing Γ := by
  let : PolishSpace H := by
    let : UniformSpace H := IsTopologicalGroup.rightUniformSpace H
    let : IsRightUniformGroup H := ⟨rfl⟩
    let : CompleteSpace H := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace H
    let : (uniformity H).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
    infer_instance
  let : Countable Γ := (TopologicalSpace.separableSpace_iff_countable (α := Γ)).mp inferInstance
  obtain ⟨F, hFD, hFmeas, hF⟩ := FiniteDomainMeasureRigidity.Construction.exists_fundamentalDomain_subset_of_discrete Γ μ.inv D hD
    (fun x => by
      obtain ⟨c, hc, γ, hγ, rfl⟩ := hcover x
      refine ⟨⟨MulOpposite.op γ⁻¹, Γ.inv_mem hγ⟩, ?_⟩
      simpa using hc)
  have hFfin : μ.inv F < ⊤ := (measure_mono hFD).trans_lt hfin
  let : IsMulLeftInvariant μ.inv := InverseHaarTranslations.Construction.inverseHaar_left_invariant_of_finite_fundamentalDomain
    μ (NeZero.ne μ.inv) Γ F hFmeas hF hFfin
  exact LieArith.packing_of_cover Γ μ.inv D hfin.ne hcover

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.HaarFiniteCoverLattice.Construction
