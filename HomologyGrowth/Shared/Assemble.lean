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

public import HomologyGrowth.Shared.Iso
public import HomologyGrowth.Shared.Retr
public import HomologyGrowth.FormTheory.AsmA
public import HomologyGrowth.FormTheory.AsmB
public import HomologyGrowth.FormTheory.InfD
public import HomologyGrowth.FormTheory.IsoDet
public import HomologyGrowth.ReductionTheory.Final
public import HomologyGrowth.AcyclicityTheory.Bridge
public import HomologyGrowth.AcyclicityTheory.DGM
public import HomologyGrowth.AcyclicityTheory.Planes

@[expose] public section

/-!
# Assembly of Theorems A and B
-/

set_option autoImplicit false

namespace Shared

open FormTheory (Eps ch_A toForm_nondeg acyc_posetA) in
theorem assemble (hc : CheapC') (ha : ∀ T, IsoArchC T) : HomologyGrowth.ThmA ∧ HomologyGrowth.ThmB := by
  obtain ⟨T, hT, hv⟩ := hc
  refine ⟨?_, FormTheory.asmB ⟨T, hv⟩ AcyclicityTheory.selC AcyclicityTheory.planesC FormTheory.splitC FormTheory.infC
    ReductionTheory.fpAnisoC⟩
  intro F _ _ E _ _ _ D _ _ _ _ _ d m ι h S hE hd hD hmv hm hnd hcase hS
  let X : Sp := { F := F, E := E, D := D, d := d, m := m, ε := 1, ι := ι, h := h }
  have hX : X.IsA := ⟨hE, hd, hD, hmv, rfl, hm, hnd, hcase⟩
  have : Eps X := ⟨Or.inl rfl⟩
  refine ⟨FormTheory.splitC X (Or.inl hX), fun Γ hΓ ↦ ?_⟩
  apply hv
  rw [show m - 2 + 1 = X.m - 1 by change _ = m - 1; omega]
  refine ch_A T (toForm_nondeg h _ hnd) hm (acyc_posetA AcyclicityTheory.selC AcyclicityTheory.dgmC X hX) Γ ?_
    (torusC X hX S hS Γ hΓ)
  by_cases han : h.Aniso
  · exact fun B hB ↦ ReductionTheory.fpAnisoC T X (Or.inl hX) han S Γ hΓ B ⊥ hB
  · exact fpIsoC T hT (ha T) (FormTheory.isoDetC T hT) X hX han S hS Γ hΓ

end Shared
