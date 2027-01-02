/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PolynomialSpectralFunctions.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PolynomialSpectralFunctions.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.EigenbasisSemisimple
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Polynomial Spectral Functions -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.PolynomialSpectralFunctions.Construction

noncomputable section

/-! A function of the eigenvalues of a finite eigenbasis is a polynomial
in the original endomorphism, and therefore preserves its invariant subspaces. -/

open scoped Classical

theorem eigenvalue_function_is_polynomial
    {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (b : Module.Basis ι k V) (f g : Module.End k V) (eigenvalue : ι → k) (ψ : k → k)
    (hf : ∀ i, f (b i) = eigenvalue i • b i)
    (hg : ∀ i, g (b i) = ψ (eigenvalue i) • b i) :
    ∃ p : Polynomial k, Polynomial.aeval f p = g := by
  obtain ⟨p, hp⟩ := (Polynomial.exists_eval_eq_iff eigenvalue (ψ ∘ eigenvalue)).mpr
    (fun i j hij => congrArg ψ hij)
  refine ⟨p, b.ext fun i => ?_⟩
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hf i), hp i, hg i]
  rfl

theorem eigenvalue_function_preserves_submodule
    {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (b : Module.Basis ι k V) (f g : Module.End k V) (eigenvalue : ι → k) (ψ : k → k)
    (hf : ∀ i, f (b i) = eigenvalue i • b i)
    (hg : ∀ i, g (b i) = ψ (eigenvalue i) • b i)
    (W : Submodule k V) (hW : W ≤ W.comap f) : W ≤ W.comap g := by
  obtain ⟨p, rfl⟩ := eigenvalue_function_is_polynomial b f g eigenvalue ψ hf hg
  exact fun _ hx => Polynomial.aeval_apply_smul_mem_of_le_comap hx p f hW

theorem eigenvalue_function_on_eigenvector
    {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (b : Module.Basis ι k V) (f g : Module.End k V) (eigenvalue : ι → k) (ψ : k → k)
    (hf : ∀ i, f (b i) = eigenvalue i • b i)
    (hg : ∀ i, g (b i) = ψ (eigenvalue i) • b i)
    (x : V) (a : k) (hx : f x = a • x) : g x = ψ a • x := by
  let values : Option ι → k := Option.elim' a eigenvalue
  obtain ⟨p, hp⟩ := (Polynomial.exists_eval_eq_iff values (ψ ∘ values)).mpr
    (fun i j hij => congrArg ψ hij)
  have hpi (i : ι) : p.eval (eigenvalue i) = ψ (eigenvalue i) := hp (some i)
  have hpa : p.eval a = ψ a := hp none
  have heq : Polynomial.aeval f p = g := by
    apply b.ext
    intro i
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hf i), hpi i, hg i]
  rw [← heq, Module.End.aeval_apply_of_mem_apply_eq_smul hx, hpa]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.PolynomialSpectralFunctions.Construction
