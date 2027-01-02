/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Integral/BilinearCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Integral/BilinearCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bilinear.DiagonalCoordinates
public import ThinPart.BorelHarishChandra.Integral.RealCoordinates

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Bilinear Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Integral.BilinearCoordinates.Construction

noncomputable section

/-! Integral bracket coordinates are equivalent to integral values
on basis pairs, hence to preservation of the basis lattice by the bracket. -/

open Set
open scoped Classical

theorem mem_integralRealCoordinates_iff {ι : Type*} (x : ι → ℝ) :
    x ∈ RealCoordinates.Construction.integralRealCoordinates ι ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = x i := by
  constructor
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, rfl⟩
  · intro h
    choose z hz using h
    exact ⟨z, funext hz⟩

theorem integral_bilinear_coordinates_iff
    {L ι : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [Fintype ι]
    (b : Module.Basis ι ℝ L) (B : L →L[ℝ] L →L[ℝ] L) :
    Bilinear.DiagonalCoordinates.Construction.continuousBilinearCoordinates b B ∈ RealCoordinates.Construction.integralRealCoordinates (ι × ι × ι) ↔
      ∀ i j, B (b i) (b j) ∈ Submodule.span ℤ (Set.range b) := by
  rw [mem_integralRealCoordinates_iff]
  constructor
  · intro h i j
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro l
    exact h (i, j, l)
  · rintro h ⟨i, j, l⟩
    exact (b.mem_span_iff_repr_mem ℤ _).mp (h i j) l

theorem bilinear_basis_lattice_mem
    {L ι : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (b : Module.Basis ι ℝ L) (B : L →L[ℝ] L →L[ℝ] L)
    (hB : ∀ i j, B (b i) (b j) ∈ Submodule.span ℤ (Set.range b))
    (x y : L) (hx : x ∈ Submodule.span ℤ (Set.range b))
    (hy : y ∈ Submodule.span ℤ (Set.range b)) :
    B x y ∈ Submodule.span ℤ (Set.range b) := by
  let Λ := Submodule.span ℤ (Set.range b)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hB i j
    | zero => simpa only [map_zero] using Λ.zero_mem
    | add x y _ _ hxy hyy => simpa only [map_add] using Λ.add_mem hxy hyy
    | smul z y _ ih => simpa only [map_zsmul] using Λ.smul_mem z ih
  | zero => simpa only [map_zero, zero_apply] using Λ.zero_mem
  | add x z _ _ ihx ihz => simpa only [map_add, add_apply] using Λ.add_mem ihx ihz
  | smul z x _ ih => simpa only [map_zsmul, smul_apply] using Λ.smul_mem z ih

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Integral.BilinearCoordinates.Construction
