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

public import Fried.Final.Powers
public import Fried.Fields.SAFFlat

/-! The main statements as named propositions, used inside the proof. -/

@[expose] public section

namespace Fried

open Set Filter Topology

/-! ### Statements -/

/-- **Theorem A.** -/
def TheoremA : Prop :=
  ∀ lam : ℝ, IsBiPerron lam → (OffCircle lam ↔ PennerPower lam) ∧ (OffCircle lam → RootOfPenner lam)

/-- **Corollary B.** -/
def CorollaryB : Prop :=
  ∀ lam : ℝ, IsBiPerron lam →
    ((OffCircle lam ∨ RealOrCircle lam) → StretchPower lam) ∧
    ((Odd (degree lam) ∨ degree lam ≤ 6) → StretchPower lam)

/-- **Corollary C.** -/
def CorollaryC : Prop :=
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K →
    ∃ (S : Surface) (f : S ≃ₜ S) (lam : ℝ), IsPseudoAnosov f lam ∧ traceField lam = K

/-- **Corollary D.** -/
def CorollaryD : Prop :=
  ∀ N : ℕ, ∃ lam : ℝ, IsStretchFactor lam ∧ degree lam = 6 ∧ PFDegreeGt lam N

/-- **Remark 6.2**, first sentence. -/
def Remark62 : Prop :=
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K → 3 ≤ Module.finrank ℚ K →
    ∃ (S : Surface) (f : S ≃ₜ S) (lam : ℝ), IsPseudoAnosovOrientable f lam ∧
      IntermediateField.adjoin ℚ {lam} = K ∧ traceField lam = K

/-- **Remark 6.2**, with vanishing Sah–Arnoux–Fathi invariant of both invariant foliations. -/
def Remark62SAF : Prop :=
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K → 3 ≤ Module.finrank ℚ K →
    ∃ (S : Surface) (f : S ≃ₜ S) (lam : ℝ) (F : FlatStructure S), 1 < lam ∧ F.IsTranslation ∧
      F.IsAffine f (stretch lam) ∧ IntermediateField.adjoin ℚ {lam} = K ∧ traceField lam = K ∧
      Fields.FlatSAFZero F

end Fried
