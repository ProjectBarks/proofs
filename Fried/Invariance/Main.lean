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

public import Fried.Invariance.Upper
public import Fried.Invariance.Isolated
public import Fried.Final.Nudge
public import Fried.NormalForm.Split

/-! Every filling pair is realized by a gluing of squares. Importing this module gives both
`realizeFilling` and `growthLeStretch`. -/

@[expose] public section

namespace Fried.Invariance

open Fried.NormalForm (Cross)

noncomputable section

/-- A filling of a drawing, carried along an equality of grids. -/
def Drawing.castFill {Q : Type} [Nonempty Q] {S : Surface} {Γ Γ' : Grid Q} (h : Γ = Γ')
    (D : Drawing Γ S) (hne : ∀ d, Γ.opp d ≠ d) (hrot : ∀ d, (D.web hne).nxt d = ccw d)
    (hF : Fills (D.web hne).K) : Fill (D.cast h) := by
  subst h
  exact D.fill hrot hF

/-- Every filling pair is realized by a gluing of one square per crossing. -/
theorem realizeFilling : NormalForm.RealizeFilling := fun _ _ _ P =>
  haveI := nonempty_cross (P := P)
  let h := good_sgn (P := P)
  let F := (drawn P (sgn P)).castFill (gridOf_gluing h).symm (opp_ne_self P (sgn P))
    (rot_sgn (fills_cweb _)) (fills_cweb _)
  ⟨Cross P, NormalForm.gluing P h, Final.realize_of_fill' h F⟩

end
end Fried.Invariance
