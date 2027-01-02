/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/CosetMapInclusion.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/CosetMapInclusion.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.QuotientMeasure

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Coset Map Inclusion -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.CosetMapInclusion.Construction

noncomputable section

/-! Maps between coset spaces when a homomorphism sends one subgroup
into another, without assuming either subgroup is normal. -/

def cosetMapOfInclusion
    {H K : Type*} [Group H] [Group K]
    (f : H →* K) (Γ : Subgroup H) (Δ : Subgroup K) (h : Γ ≤ Δ.comap f) :
    H ⧸ Γ → K ⧸ Δ :=
  Quotient.map' f fun x y hxy => by
    apply QuotientGroup.leftRel_apply.mpr
    have hm := h (QuotientGroup.leftRel_apply.mp hxy)
    simpa only [Subgroup.mem_comap, map_mul, map_inv] using hm

theorem cosetMapOfInclusion_mk
    {H K : Type*} [Group H] [Group K]
    (f : H →* K) (Γ : Subgroup H) (Δ : Subgroup K) (h : Γ ≤ Δ.comap f) (g : H) :
    cosetMapOfInclusion f Γ Δ h (QuotientGroup.mk g) = QuotientGroup.mk (f g) := rfl

theorem continuous_cosetMapOfInclusion
    {H K : Type*} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]
    (f : H →* K) (hf : Continuous f) (Γ : Subgroup H) (Δ : Subgroup K) (h : Γ ≤ Δ.comap f) :
    Continuous (cosetMapOfInclusion f Γ Δ h) := hf.quotient_map' _

theorem cosetMapOfInclusion_range
    {H K : Type*} [Group H] [Group K]
    (f : H →* K) (Γ : Subgroup H) (Δ : Subgroup K) (h : Γ ≤ Δ.comap f) :
    Set.range (cosetMapOfInclusion f Γ Δ h) =
      Set.range (fun g : H => (QuotientGroup.mk (f g) : K ⧸ Δ)) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, rfl⟩

theorem compact_closure_coset_image_of_representatives
    {H K : Type*} [Group H] [Group K] [TopologicalSpace K]
    (f : H →* K) (Δ : Subgroup K) [T2Space (K ⧸ Δ)]
    (C : Set K) (hC : IsCompact C)
    (hrep : ∀ g : H, ∃ γ ∈ Δ, f g * γ ∈ C) :
    IsCompact (closure (Set.range (fun g : H => (QuotientGroup.mk (f g) : K ⧸ Δ)))) := by
  have hcompact : IsCompact ((QuotientGroup.mk : K → K ⧸ Δ) '' C) :=
    hC.image (QuotientGroup.continuous_mk (N := Δ))
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hcompact.isClosed
  rintro _ ⟨g, rfl⟩
  obtain ⟨γ, hγ, hγC⟩ := hrep g
  exact ⟨f g * γ, hγC, QuotientGroup.mk_mul_of_mem (f g) hγ⟩

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.CosetMapInclusion.Construction
