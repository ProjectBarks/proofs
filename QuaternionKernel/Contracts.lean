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

public import QuaternionKernel.Defs.Completion
public import QuaternionKernel.Iface.Assume
public import QuaternionKernel.Iface.Count
public import QuaternionKernel.Iface.Local
public import QuaternionKernel.Boxes.Extra

/-!
# Contracts between the parts

Each part `p` proves `theorem p : QuaternionKernel.Contract.P` in `QuaternionKernel/<Folder>/Main.lean`, taking
the results of other parts as hypotheses.
-/

@[expose] public section

open NumberField

namespace QuaternionKernel.Contract

noncomputable section

/-- Proved in `QuaternionKernel.Algebra`. -/
def Algebra : Prop :=
  Presentation ∧ (∀ Q : Alg, ExistsMaxOrder Q ∧ FiniteRam Q) ∧ ∀ Z : Setup, OrderApi Z

/-- Proved in `QuaternionKernel.Group`. -/
def Group : Prop :=
  ∀ Z : Setup, OrderApi Z →
    (Z.Reduced Z.S → StrongApprox Z → GroupApi Z) ∧
    (Z.InScope Z.S → (∀ S₀ ⊆ Z.S, Z.Reduced S₀ → StrongApprox (Z.withS S₀)) → Reduction Z)

/-- Proved in `QuaternionKernel.Local`. -/
def Local : Prop := ∀ Z : Setup, OrderApi Z → LocalTheory Z

/-- Proved in `QuaternionKernel.Squares`. -/
def Squares : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → FiniteRam Z.toAlg → ManyNonsq Z.k → SqCriteria Z.k →
    ∀ δ : Defect Z, ∃ B : Fixed Z, B.δ = δ ∧ B.Api

/-- Proved in `QuaternionKernel.Detect`. -/
def Detect : Prop :=
  ∀ (k : Type) [Field k] [NumberField k], ManyNonsq k ∧ FrobInfinite k

/-- Proved in `QuaternionKernel.Boxes`. -/
def Boxes : Prop := ∀ (k : Type) [Field k] [NumberField k], QuaternionKernel.Boxes.Statements k

/-- Proved in `QuaternionKernel.Sieve`. -/
def Sieve : Prop := ∀ (k : Type) [Field k] [NumberField k], BrunSieve k ∧ BoxSieve k

/-- Proved in `QuaternionKernel.Ideals`. -/
def Ideals : Prop := ∀ (k : Type) [Field k] [NumberField k], IdealSums k

/-- Proved in `QuaternionKernel.Clean`. **Proposition 10.** -/
def Clean : Prop :=
  ∀ Z : Setup, BrunSieve Z.k → BoxSieve Z.k → QuaternionKernel.Boxes.Statements Z.k → IdealSums Z.k →
    ∀ B : Fixed Z, B.Api → ∃ m, B.r < m ∧ B.CleanCount m

/-- **Lemma 18** from Stark's lemmas. Unused: `Zeta` proves the same bound directly. -/
def Classes : Prop := ∀ (k : Type) [Field k] [NumberField k], StarkInputs k → ClassBound k

/-- Proved in `QuaternionKernel.Orbits`. **Lemma 15.** -/
def Orbits : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → EmbedThm Z.toAlg → ∃ δ : Defect Z, δ.Api

/-- Proved in `QuaternionKernel.Approx`. -/
def Approx : Prop := ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → StrongApprox Z

/-- Proved in `QuaternionKernel.Embed`. -/
def Embed : Prop := ∀ Q : Alg, EmbedThm Q

/-- Proved in `QuaternionKernel.Zeta`. -/
def Zeta : Prop := ∀ (k : Type) [Field k] [NumberField k], ClassBound k

/-- Proved in `QuaternionKernel.Abelian`. The window of Section 9. -/
def Abelian : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → GroupApi Z → LocalTheory Z → DetectApi Z →
    ∀ (B : Fixed Z) (X : Completion Z) m, B.r < m → ¬ X.TopPerfect →
      ∃ (l : ℕ) (Qv : Finset (Place Z.k)) (mfix : Z.Lev) (C₁ R₀ : ℝ),
        l.Prime ∧ B.AdmSet m Qv ∧ (∀ v ∈ Qv, resChar v ≠ l) ∧ PrimeTo Qv mfix.1 ∧ 1 ≤ C₁ ∧
        ∀ R : ℝ, R₀ ≤ R → Nonempty (AbWindow X l Qv mfix C₁ R)

/-- Proved in `QuaternionKernel.Abelian2`. **Proposition 21.** -/
def Abelian2 : Prop :=
  Abelian → ∀ Z : Setup, Z.Reduced Z.S → GroupApi Z → LocalTheory Z → DetectApi Z →
    ∀ (B : Fixed Z) (X : Completion Z) m, B.r < m →
      (∀ Qv, B.AdmSet m Qv → NoCoverFor (Z := Z) Qv) → X.TopPerfect

/-- Proved in `QuaternionKernel.Layer`. The nonabelian layer. -/
def Layer : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → GroupApi Z → LocalTheory Z → DetectApi Z →
    ∀ (B : Fixed Z) (X : Completion Z) m, B.r < m → X.C ≠ ⊥ → X.TopPerfect →
      Nonempty (LayerData B X m)

/-- Proved in `QuaternionKernel.Layer2`. The window, level and tests of Section 10. -/
def Layer2 : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → GroupApi Z → LocalTheory Z →
    ∀ (B : Fixed Z) (X : Completion Z) m, B.r < m →
      (∀ Qv, B.AdmSet m Qv → NoCoverFor (Z := Z) Qv) → LayerData B X m → False

end

end QuaternionKernel.Contract
