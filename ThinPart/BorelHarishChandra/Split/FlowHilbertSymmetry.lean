/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/FlowHilbertSymmetry.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/FlowHilbertSymmetry.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Weight.RaisingSplitFlow

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Flow Hilbert Symmetry -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Split.FlowHilbertSymmetry.Construction

noncomputable section

/-! Split conjugation is symmetric for the Hilbert--Schmidt inner
product, expressed through Euclidean endomorphism coordinates. -/

open NormedSpace
open scoped Classical

theorem split_conjugation_euclidean_inner
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (H : L →L[ℝ] L) (hH : H.toLinearMap.IsSymmetric)
    (w : Fin m → ℝ) (heig : ∀ i, H (b i) = w i • b i)
    (t : ℝ) (X Y : L →L[ℝ] L) :
    inner ℝ (EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates b.toBasis (exp ((-t) • H) * X * exp (t • H)))
      (EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates b.toBasis Y) =
    inner ℝ (EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates b.toBasis X)
      (EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates b.toBasis (exp ((-t) • H) * Y * exp (t • H))) := by
  change (∑ p : Fin m × Fin m, EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates b.toBasis Y p *
      EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates b.toBasis (exp ((-t) • H) * X * exp (t • H)) p) =
    ∑ p : Fin m × Fin m,
      EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates b.toBasis (exp ((-t) • H) * Y * exp (t • H)) p *
      EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates b.toBasis X p
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  simp only [EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates_apply, Module.Basis.equivFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]
  rw [Weight.ConjugationCoordinates.Construction.split_exponential_conjugation_coordinate b H hH w heig,
    Weight.ConjugationCoordinates.Construction.split_exponential_conjugation_coordinate b H hH w heig]
  ring

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Split.FlowHilbertSymmetry.Construction
