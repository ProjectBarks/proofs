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

public import Fried.Full.Geo

/-! Statements joining the geometric parts of the proof. -/

@[expose] public section


namespace Fried.Full.Contract

/-- Proposition 4.5: the surface of the fibre, its deck shift and its genus. -/
def BuildFibre : Prop := ∀ (d : Datum) (m : ℕ), d.Below m → Nonempty (FibreModel d m)

/-- Proposition 5.1: the sides shaped by the eigenvectors, and one step of staggered twists. -/
def Shapes : Prop := ∀ (d : Datum) (m : ℕ) (x : ℝ) (p : Bool → ℝ),
  d.Below m → 1 < x → (∀ i, 0 < p i) → d.Solves x m p → Nonempty (Step d m x)

/-- Proposition 6.3: re-cutting the columns or the rows of any gluing between two valid shapes that
differ by twists gives a homeomorphism that is a translation in flat coordinates. -/
def Recut : Prop := ∀ (A B Q : Type) [Fintype A] [Fintype B] (G : Gluing A B Q) (S : Surface)
  (R : Realization G S) (σ σ' : Gluing.Shape A B), σ.Valid G → σ'.Valid G →
  ((∃ k, ColTwist G σ σ' k) ∨ ∃ k, RowTwist G σ σ' k) →
  ∃ h : S ≃ₜ S, Anosov.FinAff R σ σ' h

/-- Theorem 4.2: a positive solution of a datum realizes `x`. -/
def Direct : Prop := ∀ (d : Datum) (m : ℕ) (x : ℝ) (p : Bool → ℝ),
  d.Below m → 1 < x → (∀ i, 0 < p i) → d.Solves x m p → Realizes x

end Fried.Full.Contract
