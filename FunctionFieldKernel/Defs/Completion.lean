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

public import FunctionFieldKernel.Defs.Setting
public import FunctionFieldKernel.Defs.Ext

/-!
# Larger sets of places and Frobenius classes
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore

noncomputable section

/-! ## Larger sets of places -/

namespace Setup

variable (Z : Setup)

/-- The norm-one elements of `O` with the places of `S ∪ W` inverted. -/
def GammaW (W : Set (Place Z.k)) : Subgroup Z.G :=
  gammaW Z.isOrder ((Z.S : Set (Place Z.k)) ∪ W)

/-- The congruence kernel for `S ∪ W` is trivial: every normal finite-index subgroup of
`GammaW W` contains a principal congruence subgroup of level prime to `S ∪ W`. -/
def CSPW (W : Set (Place Z.k)) : Prop :=
  ∀ N : Subgroup (Z.GammaW W), N.Normal → N.FiniteIndex →
    ∃ l : Level ((Z.S : Set (Place Z.k)) ∪ W), congW Z.isOrder _ l.1 ≤ N

end Setup

/-! ## Frobenius classes of multiquadratic extensions -/

section Frob

variable {k : Type} [Field k] [FFld k]

/-- `b` is a square modulo `v`. -/
def ResSq (v : Place k) (b : OInt k) : Prop := ∃ x : OInt k, x * x - b ∈ v.asIdeal

variable (k) in
/-- An element of the Galois group of `k(i, √b₁, …, √b_r)` over `k(i)`: `sq i` records
whether it fixes `√(b i)`. The signs respect every multiplicative relation among the
square classes of `-1` and the `b i`. -/
structure Frob where
  r : ℕ
  b : Fin r → OInt k
  sq : Fin r → Bool
  ne_zero : ∀ i, b i ≠ 0
  consistent : ∀ T : Finset (Fin r),
    (IsSquare ((∏ i ∈ T, b i : OInt k) : k) ∨ IsSquare (-((∏ i ∈ T, b i : OInt k) : k))) →
      Even (T.filter fun i => sq i = false).card

/-- The generalized arithmetic progression of the odd places `v ∤ ∏ b i` at which `-1` is
a square and `b i` is a square exactly when `sq i`. -/
def Frob.places (F : Frob k) : Set (Place k) :=
  {v | (2 : OInt k) ∉ v.asIdeal ∧ ResSq v (-1) ∧
    ∀ i, F.b i ∉ v.asIdeal ∧ (ResSq v (F.b i) ↔ F.sq i = true)}

end Frob

/-- The sets `W` used in the proof of Lemma 6: all but finitely many places of a
Frobenius class, avoiding `S` and `Ram`. -/
def Setup.Admits (Z : Setup) (F : Frob Z.k) (W : Set (Place Z.k)) : Prop :=
  W ⊆ F.places ∧ (F.places \ W).Finite ∧ ∀ v ∈ W, v ∉ Z.S ∧ ¬ Z.Ram v

end

end KernelCore
