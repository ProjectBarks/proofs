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

public import Fried.Fields.SAFFlat

/-! Contracts tying the Sah–Arnoux–Fathi invariant of Remark 6.2 to the flat structure of the
pseudo-Anosov map of Lemma 2.2. -/

@[expose] public section

namespace Fried

open Matrix

/-- `e` is an eigenvector of the Penner matrix of some word with eigenvalue `±x^(±k)`. -/
def IsPennerEigen {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Ω : Matrix A B ℕ) (x : ℝ) (k : ℕ) (e : A ⊕ B → ℝ) : Prop :=
  ∃ (w : List (A ⊕ B)) (c : ℝ), Fields.toR (Fields.pennerQ Ω w) *ᵥ e = c • e ∧
    (c = x ^ k ∨ c = -x ^ k ∨ c = (x ^ k)⁻¹ ∨ c = -(x ^ k)⁻¹)

/-- The flat structure `F` of `f` is that of shaped cells whose two edge cocycles are
eigenvectors of Penner matrices. -/
def HasPennerShape {S : Surface} (F : FlatStructure S) (x : ℝ) : Prop :=
  ∃ (A B Q : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype Q) (_ : DecidableEq A)
    (_ : DecidableEq B) (G : Gluing A B Q) (R : Realization G S) (σ : Gluing.Shape A B)
    (L : Mat2) (k : ℕ),
    Gluing.Shape.Valid G σ ∧ 0 < L.det ∧ R.IsFlatOf σ L F ∧ 1 ≤ k ∧
    IsPennerEigen G.inter x k (Fields.edge σ (Fields.dx ∘ₗ Fields.actL L)) ∧
    IsPennerEigen G.inter x k (Fields.edge σ (Fields.dy ∘ₗ Fields.actL L))

end Fried

namespace Fried.Contract

/-- `CyclicAnosov` with the flat structure and its shape exposed. -/
def CyclicAnosovFlat : Prop :=
  ∀ x : ℝ, 1 < x → ∀ D : CyclicDatum x, ∃ (S : Surface) (f : S ≃ₜ S) (F : FlatStructure S),
    GenusAtLeastTwo S ∧ F.IsTranslation ∧ F.IsAffine f (stretch x) ∧
      ArisesFromPenner (hpow f D.m) ∧ HasPennerShape F x

/-- Both foliations of such a structure have vanishing Sah–Arnoux–Fathi
invariant when `ℚ(x) = ℚ(x + 1/x)`. -/
def SAFVanishes : Prop :=
  ∀ x : ℝ, IsBiPerron x → mu x = x → traceField x = IntermediateField.adjoin ℚ {x} →
    ∀ (S : Surface) (F : FlatStructure S), HasPennerShape F x → Fields.FlatSAFZero F

end Fried.Contract
