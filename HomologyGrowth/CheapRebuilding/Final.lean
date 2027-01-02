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

public import HomologyGrowth.CheapRebuilding.Cyclic
public import HomologyGrowth.CheapRebuilding.Restrict
public import HomologyGrowth.CheapRebuilding.Vanish
public import HomologyGrowth.Shared.Retr

@[expose] public section

/-!
# The concrete cheap rebuilding theory
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp

open Shared

/-- The concrete cheap rebuilding theory. -/
def theory : Theory where
  FP Γ _ := Cx.FP Γ
  Ch Γ _ w := Cx.ChG Γ w
  fp_model _ _ h := fp_model h
  fp_bar _ _ h := fp_bar h
  fp_act _ _ _ _ _ P := fp_act P
  fp_finite _ _ _ := fp_finite
  fp_zpowers _ _ a := fp_zpowers a
  fp_iso _ _ _ _ e h := Cx.FP.iso e h
  fp_sub _ _ H _ h := Cx.FP.sub H h
  fp_over _ _ H _ h := fp_over H h
  fp_ext _ _ N _ hN hQ := fp_ext N hN hQ
  ch_zero _ _ := .inl rfl
  ch_mono _ _ _ _ h H := Cx.ChG.mono h H
  ch_iso _ _ _ _ _ e H := Cx.ChG.iso e H
  ch_sub _ _ H _ _ C := Cx.ChG.sub H C
  ch_normal _ _ N _ _ hG hN := ch_normal N hG hN
  ch_cyclic _ _ a w := ch_cyclic a w
  comb _ _ _ _ _ P N _ a w := comb_ch P N a w

theorem theory_vanishes (Γ : Type) [Group Γ] (n : ℕ) (h : theory.Ch Γ (n + 1)) :
    HomologyGrowth.Vanishes Γ n :=
  vanishes_of_cheapAt (Cx.ChG.at h (k := n + 1) (by omega) le_rfl) (by omega)

theorem cheapC : CheapC := ⟨theory, theory_vanishes⟩

theorem cheapC' : CheapC' := ⟨theory, retrC theory fun _ _ => Iff.rfl, theory_vanishes⟩

end
end CheapRebuilding
