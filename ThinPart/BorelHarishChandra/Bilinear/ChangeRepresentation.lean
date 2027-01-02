/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bilinear/ChangeRepresentation.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bilinear/ChangeRepresentation.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.ContinuousBracketChange

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Change Representation -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Bilinear.ChangeRepresentation.Construction

noncomputable section

/-! Infinitesimal changes of basis on bilinear operations form a
representation of the commutator algebra of endomorphisms. -/

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L]

def bilinearChangeInfinitesimal (A : L →ₗ[k] L) :
    (L →ₗ[k] L →ₗ[k] L) →ₗ[k] (L →ₗ[k] L →ₗ[k] L) where
  toFun B := B.compr₂ A - B.compl₁₂ A LinearMap.id - B.compl₁₂ LinearMap.id A
  map_add' B C := by
    ext x y
    change A ((B + C) x y) - (B + C) (A x) y - (B + C) x (A y) = _
    simp only [LinearMap.add_apply, map_add, LinearMap.sub_apply,
      LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply]
    abel
  map_smul' c B := by
    ext x y
    change A ((c • B) x y) - (c • B) (A x) y - (c • B) x (A y) = _
    simp only [LinearMap.smul_apply, map_smul, LinearMap.sub_apply,
      LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply, smul_sub, RingHom.id_apply]

theorem bilinearChangeInfinitesimal_apply (A : L →ₗ[k] L) (B : L →ₗ[k] L →ₗ[k] L) (x y : L) :
    bilinearChangeInfinitesimal A B x y = A (B x y) - B (A x) y - B x (A y) := rfl

theorem bilinearChangeInfinitesimal_commutator (A C : L →ₗ[k] L) :
    bilinearChangeInfinitesimal (A * C - C * A) =
      bilinearChangeInfinitesimal A * bilinearChangeInfinitesimal C -
        bilinearChangeInfinitesimal C * bilinearChangeInfinitesimal A := by
  ext B x y
  simp only [bilinearChangeInfinitesimal_apply, LinearMap.sub_apply, Module.End.mul_apply,
    map_sub, LinearMap.sub_apply]
  abel

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Bilinear.ChangeRepresentation.Construction
