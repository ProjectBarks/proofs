/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/DenseRegularSplitElements.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/DenseRegularSplitElements.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.KillingSplit
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Dense Regular Split Elements -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! Regular points for a finite family of real linear forms are dense. -/

open scoped Classical

theorem DenseRegularSplitElements.Construction.regular_linear_forms_dense
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    (w : ι → E →ₗ[ℝ] ℝ) : Dense {x : E | ∀ i, w i x = 0 ↔ w i = 0} := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let J := {i : ι // w i ≠ 0}
  have ho (i : J) : IsOpen {x : E | w i.val x ≠ 0} :=
    (isClosed_eq (w i.val).continuous_of_finiteDimensional continuous_const).isOpen_compl
  have hd (i : J) : Dense {x : E | w i.val x ≠ 0} := by
    change Dense (((w i.val).ker : Set E)ᶜ)
    rw [← interior_eq_empty_iff_dense_compl]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he := (w i.val).ker.eq_top_of_nonempty_interior' ⟨x, hx⟩
    exact i.property (LinearMap.ker_eq_top.mp he)
  have h := dense_iInter_of_isOpen ho hd
  apply h.mono
  intro x hx i
  constructor
  · intro hi
    by_contra hn
    exact (Set.mem_iInter.mp hx ⟨i, hn⟩) hi
  · intro hi
    rw [hi]
    rfl

theorem KillingSplit.Construction.KillingSplitWeightData.regular_elements_dense
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {B : L →L[ℝ] L →L[ℝ] L} (d : KillingSplit.Construction.KillingSplitWeightData B) :
    Dense {A : d.subspace | ∀ i, d.weight i A = 0 ↔ d.weight i = 0} := by
  let : NormedAddCommGroup d.subspace := inferInstance
  let : NormedSpace ℝ d.subspace := inferInstance
  exact DenseRegularSplitElements.Construction.regular_linear_forms_dense (E := d.subspace) d.weight

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
