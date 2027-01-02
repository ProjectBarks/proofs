/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OpenHomQuotient.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OpenHomQuotient.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.CosetMapInclusion

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Open Hom Quotient -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OpenHomQuotient.Construction

noncomputable section

/-! A continuous open surjective homomorphism identifies a quotient
by a subgroup's inverse image with the quotient by that subgroup. -/

open scoped Classical

def homComapCosetEquiv
    {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    (Γ : Subgroup H) : (G ⧸ Γ.comap f) ≃ (H ⧸ Γ) :=
  Equiv.ofBijective (CosetMapInclusion.Construction.cosetMapOfInclusion f (Γ.comap f) Γ le_rfl) ⟨by
    intro a b
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    intro h
    apply QuotientGroup.eq.mpr
    have he : (f x)⁻¹ * f y ∈ Γ := QuotientGroup.eq.mp h
    change f (x⁻¹ * y) ∈ Γ
    simpa only [map_mul, map_inv] using he, by
    intro q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨QuotientGroup.mk x, rfl⟩⟩

def openHomComapCosetHomeomorph
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hsurj : Function.Surjective f) (hf : Continuous f) (hopen : IsOpenMap f)
    (Γ : Subgroup H) : (G ⧸ Γ.comap f) ≃ₜ (H ⧸ Γ) := by
  let e := homComapCosetEquiv f hsurj Γ
  have hecont : Continuous e := CosetMapInclusion.Construction.continuous_cosetMapOfInclusion f hf (Γ.comap f) Γ le_rfl
  have heopen : IsOpenMap e := by
    apply IsOpenMap.of_comp (QuotientGroup.continuous_mk (N := Γ.comap f))
      QuotientGroup.mk_surjective
    exact QuotientGroup.isOpenMap_coe.comp hopen
  exact e.toHomeomorphOfContinuousOpen hecont heopen

theorem open_surjective_hom_comap_quotient_compact
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hsurj : Function.Surjective f) (hf : Continuous f) (hopen : IsOpenMap f)
    (Γ : Subgroup H) [CompactSpace (H ⧸ Γ)] : CompactSpace (G ⧸ Γ.comap f) :=
  (openHomComapCosetHomeomorph f hsurj hf hopen Γ).symm.compactSpace

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OpenHomQuotient.Construction
