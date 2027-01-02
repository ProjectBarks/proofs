/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SimultaneousOrthonormalEigenbasis.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SimultaneousOrthonormalEigenbasis.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib
public import ThinPart.BorelHarishChandra.RegularSelfAdjointCombination

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Simultaneous Orthonormal Eigenbasis -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.SimultaneousOrthonormalEigenbasis.Construction

noncomputable section

/-! A commuting family of real self-adjoint operators has a common
orthonormal eigenbasis, including families with an infinite index type. -/

open scoped Classical
open _root_.Module.End

theorem exists_simultaneous_orthonormal_eigenbasis
    {L ι : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    (T : ι → L →ₗ[ℝ] L) (hT : ∀ i, (T i).IsSymmetric)
    (hc : Pairwise (fun i j => Commute (T i) (T j))) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ L)) ℝ L)
      (w : Fin (Module.finrank ℝ L) → ι → ℝ), ∀ i j, T j (b i) = w i j • b i := by
  let P : (ι → ℝ) → Submodule ℝ L := fun χ => ⨅ j, eigenspace (T j) (χ j)
  have horth := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  have hind : iSupIndep P := horth.independent
  let J := {χ : ι → ℝ // P χ ≠ ⊥}
  let : Fintype J := hind.fintypeNeBotOfFiniteDimensional
  let Q : J → Submodule ℝ L := fun χ => P χ.val
  have hQorth : OrthogonalFamily ℝ (fun χ => Q χ) (fun χ => (Q χ).subtypeₗᵢ) :=
    horth.comp Subtype.val_injective
  have htop : (⨆ χ, Q χ) = ⊤ := by
    change (⨆ χ : {χ : ι → ℝ // P χ ≠ ⊥}, P χ.val) = ⊤
    rw [iSup_ne_bot_subtype]
    exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hc
  have hint : DirectSum.IsInternal Q := hQorth.isInternal_iff.mpr (by rw [htop, Submodule.top_orthogonal_eq_bot])
  let b := hint.subordinateOrthonormalBasis rfl hQorth
  let w : Fin (Module.finrank ℝ L) → ι → ℝ := fun i =>
    (hint.subordinateOrthonormalBasisIndex rfl i hQorth).val
  refine ⟨b, w, fun i j => ?_⟩
  have hi := hint.subordinateOrthonormalBasis_subordinate rfl i hQorth
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hi j)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.SimultaneousOrthonormalEigenbasis.Construction
