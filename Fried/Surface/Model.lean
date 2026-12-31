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

public import Fried.Surface.Build
public import Fried.Surface.Twist

/-! Certifying genus at least two from winding numbers. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Surface

open Set Filter Topology

noncomputable section

/-! ### Genus -/

lemma hasWinding_W {X : Type} [TopologicalSpace X] (φ : C(X, UnitAddCircle)) (c : Loop X) :
    HasWinding (φ.comp c) (Growth.W φ c) :=
  have h := Growth.isLift_lift (φ.comp c)
  ⟨_, h.cont, h.coe, by have := h.add 0; rwa [zero_add] at this⟩

lemma genus_of_W {S : Fried.Surface} (φ : Fin 4 → C(S, UnitAddCircle)) (γ : Fin 4 → Loop S)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i j, Growth.W (φ i) (γ j) = M i j) (hM : M.det ≠ 0) :
    GenusAtLeastTwo S := ⟨φ, γ, M, fun i j => h i j ▸ hasWinding_W _ _, hM⟩

lemma det_ne_zero_of_ker {M : Matrix (Fin 4) (Fin 4) ℤ} (h : ∀ v, M.mulVec v = 0 → v = 0) :
    M.det ≠ 0 := fun e => by
  obtain ⟨v, hv, e'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
  exact hv (h v e')

lemma W_self {A B Q I : Type} {G : Fried.Gluing A B Q} (S : Side G I) (i j : I) :
    Growth.W (S.dual i) (S.core j) = 0 := by
  by_cases e : i = j
  · exact e ▸ S.W_dual_self i
  · rw [S.W_core j _ (fun _ => 0) fun q hq s hs => ?_]
    · simp
    · rw [S.dual_pt _ _ (S.mem_sw hs half_mem01), Side.tr, ite_eq_right (hq ▸ Ne.symm e)]; simp

end

end Fried.Surface
