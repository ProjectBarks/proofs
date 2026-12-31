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

public import Fried.Growth.Strip

/-! `PennerNormalForm` split into a realization statement and a uniqueness statement for
Dehn twists about the core curves of a realized gluing. -/

@[expose] public section

namespace Fried.NormalForm

open Fried.Growth (core)

/-- Every filling pair is realized by a gluing of squares with the same intersection matrix
whose core curves lie in the classes of the given curves. -/
def RealizeFilling : Prop :=
  ∀ (S : Surface) (a b : ℕ) (P : FillingPair S (Fin a) (Fin b)),
    ∃ (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (R : HalfRealization G S),
      G.inter = P.inter ∧ ∀ v, SameClass (P.curve v) (core R v)

/-- On a realized gluing, every Dehn twist of the right sign about an essential curve in the
class of a core curve is homotopic to the shear about that core curve. -/
def TwistUnique : Prop :=
  ∀ (a b : ℕ) (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (S : Surface)
    (R : HalfRealization G S) (v : Fin a ⊕ Fin b) (c : Loop S) (f t : S ≃ₜ S),
    IsEssential c → SameClass c (core R v) → IsDehnTwist c v.isLeft f → R.IsShear v t →
    Homotopic f t

theorem pennerNormalForm_of (hR : RealizeFilling) (hT : TwistUnique) :
    Contract.PennerNormalForm := by
  intro S a b P
  obtain ⟨Q, G, R, hG, hc⟩ := hR S a b P.toFillingPair
  exact ⟨Q, G, R, hG, fun v t ht => hT a b Q G S R v _ _ t (P.essential v) (hc v) (P.isTwist v) ht⟩

end Fried.NormalForm
