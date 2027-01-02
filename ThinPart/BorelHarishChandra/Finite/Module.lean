/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Finite/Module.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Finite/Module.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Module -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Finite.Module.Construction

noncomputable section

/-! Finite congruence quotients of finitely generated integral modules. -/

open scoped Classical Pointwise

theorem finite_of_finitely_generated_torsion_by
    {R M : Type*} [CommRing R] [Ring.HasFiniteQuotients R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (d : R) (hd : d ≠ 0) (ht : Module.IsTorsionBy R M d) : Finite M := by
  let I : Ideal R := Ideal.span {d}
  have hI : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using hd
  let : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  have hset : Module.IsTorsionBySet R M I :=
    (Module.isTorsionBySet_span_singleton_iff d).mpr ht
  let : Module (R ⧸ I) M := hset.module
  let : IsScalarTower R (R ⧸ I) M := hset.isScalarTower
  let : Module.Finite (R ⧸ I) M := Module.Finite.of_restrictScalars_finite R (R ⧸ I) M
  exact Module.finite_of_finite (R ⧸ I)

theorem finite_quotient_element_smul
    {R M : Type*} [CommRing R] [Ring.HasFiniteQuotients R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (d : R) (hd : d ≠ 0) : Finite (M ⧸ d • (⊤ : Submodule R M)) :=
  finite_of_finitely_generated_torsion_by d hd (Module.isTorsionBy_quotient_element_smul M d)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Finite.Module.Construction
