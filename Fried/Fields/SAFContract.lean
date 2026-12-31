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

public import Fried.SAFContracts
public import Fried.Fields.SAFCyclic

/-! The contract `SAFVanishes`. -/

@[expose] public section

namespace Fried.Fields

open IntermediateField Matrix

/-- **The vanishing criterion** for the Sah–Arnoux–Fathi invariant on the flat structure of
shaped cells. -/
theorem safVanishes : Contract.SAFVanishes := by
  intro x hx hmu h S F hF
  obtain ⟨A, B, Q, _, _, _, _, _, G, R, σ, L, k, hσ, hL, hR, hk, ⟨w, c, hu, hc⟩, ⟨w', c', hv, hc'⟩⟩ := hF
  exact ⟨A, B, Q, inferInstance, inferInstance, inferInstance, G, R, σ, L, hσ, hL, hR,
    shapeSAF_eq_zero G σ _ w hx hmu h hk hu hc, shapeSAF_eq_zero G σ _ w' hx hmu h hk hv hc'⟩

/-- The invariant shape of a cyclic datum satisfies `HasPennerShape`. -/
theorem hasPennerShape_cycShape {x : ℝ} (D : CyclicDatum x) (hx : 1 < x) {Q : Type} [Fintype Q]
    {G : Gluing D.VA D.VB Q} (hG : G.inter = D.inter) {S : Surface} {R : Realization G S}
    {F : FlatStructure S} (hF : R.IsFlatOf (cycShape D hx) 1 F) : HasPennerShape F x := by
  have h0 : x ^ D.m ≠ 0 := pow_ne_zero _ (by linarith)
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    G, R, _, 1, D.m, pennerShape_valid G (cycU_pos D hx) (cycV_pos D hx), by simp, hF,
    by have := D.three_le; omega, ?_, ?_⟩
  · rw [edge_actL_one, hG]; simp only [cycShape, pennerShape, edge_shapeOf_dx]
    exact ⟨_, _, cycU_eigen D hx, Or.inl rfl⟩
  · rw [edge_actL_one, hG]; simp only [cycShape, pennerShape, edge_shapeOf_dy]
    exact ⟨_, _, flip_eigen _ _ h0 (cycV_eigen D hx), Or.inr (Or.inr (Or.inl rfl))⟩

/-- The same on a cyclic model. -/
theorem hasPennerShape_cycModel {x : ℝ} (D : CyclicDatum x) (hx : 1 < x) (M : CyclicModel D)
    {F : FlatStructure M.S} (hF : M.R.IsFlatOf (cycShape D hx) 1 F) : HasPennerShape F x :=
  hasPennerShape_cycShape D hx (gluing_inter_eq D M.G M.row_eq M.col_eq) hF

end Fried.Fields
