/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/LatticeEquivTransport.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/LatticeEquivTransport.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OpenHomQuotient
public import ThinPart.BorelHarishChandra.Finite.KernelDiscrete

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Lattice Equiv Transport -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.LatticeEquivTransport.Construction

noncomputable section

section

/-! Lattices pull back through continuous open surjective homomorphisms
with finite kernel, using the actual quotient homeomorphism. -/

open _root_.MeasureTheory

theorem lattice_comap_of_open_surjective_finite_kernel
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hsurj : Function.Surjective f) (hf : Continuous f) (hopen : IsOpenMap f)
    [Finite f.ker] (Γ : Subgroup H) (hΓ : IntegralLattice.IsLattice Γ) : IntegralLattice.IsLattice (Γ.comap f) := by
  let : MeasurableSpace (G ⧸ Γ.comap f) := borel (G ⧸ Γ.comap f)
  let : BorelSpace (G ⧸ Γ.comap f) := ⟨rfl⟩
  let : MeasurableSpace (H ⧸ Γ) := borel (H ⧸ Γ)
  let : BorelSpace (H ⧸ Γ) := ⟨rfl⟩
  obtain ⟨hdisc, μ, hμprob, hμinv⟩ := hΓ
  let : DiscreteTopology Γ := hdisc
  let : DiscreteTopology (Γ.comap f) := Lattices.Finite.KernelDiscrete.Construction.discrete_comap_of_finite_kernel f hf Γ
  let e := OpenHomQuotient.Construction.openHomComapCosetHomeomorph f hsurj hf hopen Γ
  have he : ∀ (g : G) (x : G ⧸ Γ.comap f), e (g • x) = f g • e x := by
    intro g x
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    change QuotientGroup.mk (f (g * x)) = (QuotientGroup.mk (f g * f x) : H ⧸ Γ)
    rw [map_mul]
  have hei : ∀ (g : G) (y : H ⧸ Γ), e.symm (f g • y) = g • e.symm y := by
    intro g y
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  let : SMulInvariantMeasure G (G ⧸ Γ.comap f) (μ.map e.symm) := by
    constructor
    intro g s hs
    rw [Measure.map_apply e.symm.measurable (hs.preimage (measurable_const_smul g)),
      Measure.map_apply e.symm.measurable hs]
    have hp : e.symm ⁻¹' ((g • ·) ⁻¹' s) = (f g • ·) ⁻¹' (e.symm ⁻¹' s) := by
      ext y
      simp only [Set.mem_preimage, hei]
    rw [hp]
    exact SMulInvariantMeasure.measure_preimage_smul (f g) (hs.preimage e.symm.measurable)
  exact ⟨inferInstance, μ.map e.symm,
    inferInstance, inferInstance⟩

end

/-! The lattice property pulls back through a topological group equivalence. -/

theorem lattice_of_continuous_equiv_map
    {H K : Type*} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]
    [IsTopologicalGroup H] [IsTopologicalGroup K] [T2Space H]
    (e : H ≃ₜ* K) (Γ : Subgroup H) (hΓ : IntegralLattice.IsLattice (Γ.map e.toMonoidHom)) : IntegralLattice.IsLattice Γ := by
  let f := e.toMonoidHom
  let : Subsingleton f.ker := ⟨fun x y => Subtype.ext (e.injective (x.property.trans y.property.symm))⟩
  let : Finite f.ker := inferInstance
  have ht := lattice_comap_of_open_surjective_finite_kernel f e.surjective e.continuous e.isOpenMap _ hΓ
  have he : (Γ.map f).comap f = Γ := by
    ext g
    constructor
    · rintro ⟨x, hx, he⟩
      exact e.injective he ▸ hx
    · intro hg
      exact ⟨g, hg, rfl⟩
  rwa [he] at ht

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.LatticeEquivTransport.Construction
