/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/IntegralDiscrete.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/IntegralDiscrete.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Integral.OperatorBracketStability

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Integral Discrete -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.IntegralDiscrete.Construction

noncomputable section

/-! The ambient integral operator subgroup is discrete, by its
faithful action on the finite integral basis frame. -/

open scoped Classical

theorem ambientIntegralOperatorGroup_discrete
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) : DiscreteTopology (VolumeOperatorSiegelCover.Construction.ambientIntegralOperatorGroup b) := by
  let Λ := Submodule.span ℤ (Set.range b)
  let : DiscreteTopology Λ := inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b.toBasis)))
  let f : VolumeOperatorSiegelCover.Construction.ambientIntegralOperatorGroup b → Fin m → Λ := fun g i =>
    ⟨g.val.val.val (b i), Integral.OperatorBracketStability.Construction.ambientIntegralOperatorGroup_maps_lattice b g.val g.property (b i)
      (Submodule.subset_span (Set.mem_range_self i))⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · apply continuous_pi
    intro i
    exact ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)).clm_apply
      continuous_const).subtype_mk _
  · intro g h he
    have hlin : g.val.val.val.toLinearMap = h.val.val.val.toLinearMap := by
      apply b.toBasis.ext
      intro i
      exact congrArg (fun u : Fin m → Λ => (u i).val) he
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    ext x
    exact LinearMap.congr_fun hlin x

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.IntegralDiscrete.Construction
