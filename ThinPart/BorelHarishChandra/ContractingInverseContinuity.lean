/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ContractingInverseContinuity.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ContractingInverseContinuity.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Topology.ContinuousOn

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Contracting Inverse Continuity -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.ContractingInverseContinuity.Construction

noncomputable section

/-! An equivariant bijection has a continuous inverse everywhere if
its target contracts into a region where that inverse is continuous. -/

open scoped _root_.Topology
open Filter

theorem continuous_inverse_of_contracting_equivariance
    {E F ι : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E ≃ F) (a c : ι → E → E) (b : ι → F → F)
    (hc : ∀ t, Continuous (c t)) (hb : ∀ t, Continuous (b t))
    (hca : ∀ t x, c t (a t x) = x) (heq : ∀ t x, f (a t x) = b t (f x))
    (l : Filter ι) [NeBot l] (y₀ : F)
    (hcontract : ∀ y, Tendsto (fun t => b t y) l (𝓝 y₀))
    (hlocal : ∀ᶠ y in 𝓝 y₀, ContinuousAt f.symm y) : Continuous f.symm := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨t, ht⟩ := ((hcontract y).eventually hlocal).exists
  have hid : f.symm = fun z => c t (f.symm (b t z)) := by
    funext z
    rw [← f.apply_symm_apply z, ← heq]
    simp only [f.symm_apply_apply, hca]
  rw [hid]
  exact (hc t).continuousAt.comp (ht.comp (hb t).continuousAt)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.ContractingInverseContinuity.Construction
