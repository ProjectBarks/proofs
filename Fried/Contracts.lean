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

public import Fried.Algebra

/-! Algebraic contracts between the parts of the proof. Each `Prop` is proved by one part and
may be taken as a hypothesis by the others. -/

@[expose] public section

namespace Fried.Contract

/-- A positive eigenvector of a nonnegative matrix gives the spectral radius. -/
def PerronBasic : Prop :=
  ∀ (V : Type) [Fintype V] (M : Matrix V V ℝ) (ρ : ℝ) (w : V → ℝ),
    (∀ i j, 0 ≤ M i j) → (∀ i, 0 < w i) → M.mulVec w = ρ • w → Nonempty V → IsSpectralRadius M ρ

/-- The forward algebra of Theorem A, realizing `mu lam` itself. -/
def Forward : Prop :=
  ∀ lam : ℝ, IsBiPerron lam → OffCircle lam → Nonempty (CyclicDatum (mu lam))

/-- Shin–Strenner's obstruction for general intersection matrices. -/
def Converse : Prop :=
  ∀ (a b : ℕ) (Ω : Matrix (Fin a) (Fin b) ℕ) (w : List (Fin a ⊕ Fin b)) (ρ : ℝ),
    0 < a → 0 < b → (∀ v, v ∈ w) →
    (∃ k : ℕ, ∀ i j, 0 < ((1 + bipartiteAdj Ω) ^ k) i j) →
    IsSpectralRadius ((penner (bipartiteAdj Ω) w).map (fun k : ℕ => (k : ℝ))) ρ →
    ∀ (lam : ℝ) (k : ℕ), IsBiPerron lam → 1 ≤ k → lam ^ k = ρ → OffCircle lam

/-- The algebraic content of Liechti–Pankau, Theorem 1. -/
def Pankau : Prop :=
  ∀ lam : ℝ, IsBiPerron lam → RealOrCircle lam → ∃ k : ℕ, 1 ≤ k ∧ ThurstonRealizes (lam ^ k)

/-- The degree count of Corollary B. -/
def DegreeCount : Prop :=
  ∀ lam : ℝ, IsBiPerron lam → (Odd (degree lam) ∨ degree lam ≤ 6) → OffCircle lam ∨ RealOrCircle lam

/-- The algebra of Corollary C. -/
def Fields : Prop :=
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K →
    ∃ α : ℝ, IsBiPerron α ∧ OffCircle α ∧ mu α = α ∧ traceField α = K

/-- The algebra of Remark 6.2. -/
def FieldsSAF : Prop :=
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K → 3 ≤ Module.finrank ℚ K →
    ∃ α : ℝ, IsBiPerron α ∧ OffCircle α ∧ mu α = α ∧
      IntermediateField.adjoin ℚ {α} = K ∧ traceField α = K

/-- The algebra of Corollary D. -/
def Yazdi : Prop :=
  ∀ N : ℕ, ∃ α : ℝ, IsBiPerron α ∧ OffCircle α ∧ mu α = α ∧ degree α = 6 ∧ PFDegreeGt α N

end Fried.Contract
