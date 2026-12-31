/-
Copyright 2026 Brandon Barker.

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

public import Fried.Anosov.Recut
public import Fried.Final.Basic
public import Fried.Thurston.CellFlat

/-! The affine map obtained by following a re-cutting with the inverse of a cell permutation. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Fried.Anosov

open Set Filter Topology

noncomputable section

variable {A B Q I : Type} {G : Gluing A B Q} {S : Surface}

/-- A re-cutting followed by the inverse of a cell permutation is cellwise affine. -/
lemma isAffineOn_of_finAff {R : Realization G S} {σ σ' : Gluing.Shape A B} {h τ : S ≃ₜ S}
    {π : Q → Q} (H : FinAff R σ σ' h) (hτ : R.IsCellPerm π τ) {M : Mat2}
    (hM : ∀ q r, act M (G.coord σ' (π q) r) = G.coord σ q r) :
    R.IsAffineOn σ (h.trans τ.symm) M := by
  intro q q' p hp r hr e
  have e' : h (R.cell q p) = R.cell (π q') r := by
    rw [← hτ q' r (sq_of_open hr), ← e]; simp
  obtain ⟨t, ht⟩ := H.near h.continuous hp hr e'
  have hadd : ∀ u v, act M (u + v) = act M u + act M v := fun u v => by ext <;> simp [act] <;> ring
  have key : ∀ p' r', G.coord σ' (π q') r' = G.coord σ q p' + t →
      G.coord σ q' r' = act M (G.coord σ q p') + act M t := fun p' r' h => by rw [← hM, h, hadd]
  obtain ⟨r0, hr0, e0, c0⟩ := ht.self_of_nhds
  obtain ⟨-, rfl⟩ := eq_of_cell_eq R hr (sq_of_open hr0) (e'.symm.trans e0)
  refine ⟨act M t, key _ _ c0, ?_⟩
  filter_upwards [ht] with p' ⟨r', hr', e1, c1⟩
  refine ⟨r', hr', ?_, key _ _ c1⟩
  rw [Homeomorph.trans_apply, e1, ← hτ q' r' (sq_of_open hr'), Homeomorph.symm_apply_apply]

end

end Fried.Anosov
