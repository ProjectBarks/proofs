/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ContractingInverseFunctionTheorem.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ContractingInverseFunctionTheorem.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.ContractingLocalHomeomorphism
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Contracting Inverse Function Theorem -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.ContractingInverseFunctionTheorem.Construction

noncomputable section

/-! A globally contracting equivariant map with an invertible derivative
at its fixed point is a global homeomorphism. -/

open Filter
open scoped _root_.Topology

theorem exists_homeomorph_of_contracting_strict_derivative
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Continuous f) (e : E ≃L[ℝ] F) (x₀ : E)
    (hdf : HasStrictFDerivAt f e.toContinuousLinearMap x₀)
    (a : ι → E ≃ₜ E) (b : ι → F ≃ₜ F)
    (heq : ∀ t x, f (a t x) = b t (f x)) (l : Filter ι) [NeBot l]
    (ha : ∀ x, Tendsto (fun t => a t x) l (𝓝 x₀))
    (hb : ∀ y, Tendsto (fun t => b t y) l (𝓝 (f x₀))) :
    ∃ h : E ≃ₜ F, (h : E → F) = f :=
  ContractingLocalHomeomorphism.Construction.exists_homeomorph_of_contracting_local_homeomorphism f hf
    (hdf.toOpenPartialHomeomorph f) hdf.toOpenPartialHomeomorph_coe x₀
    hdf.mem_toOpenPartialHomeomorph_source a b heq l ha hb

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.ContractingInverseFunctionTheorem.Construction
