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

public import QuaternionKernel.Iface.Walk
public import QuaternionKernel.Iface.Count
public import QuaternionKernel.Boxes.Extra

/-!
# Contracts for the walk and for Sections 7 and 8
-/

@[expose] public section

namespace QuaternionKernel.Contract

noncomputable section

/-- Proved in `QuaternionKernel.Hyperbolic`. -/
def Hyperbolic : Prop := ∀ Q : Alg, HypApi Q

/-- Proved in `QuaternionKernel.Trees`. The trees, their kernel and **Lemma 11**. -/
def Trees : Prop := ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → Nonempty (TreeSys Z) ∧ FarGen Z

/-- Proved in `QuaternionKernel.Lattice`. -/
def Lattice : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → HypApi Z.toAlg → ∀ Tr : TreeSys Z, LatApi Tr

/-- Proved in `QuaternionKernel.Kernel`. **Lemma 12** and the product kernel. -/
def Kernel : Prop := ∀ Z : Setup, Z.Reduced Z.S → ∀ Tr : TreeSys Z, KernFor Tr

/-- Proved in `QuaternionKernel.Criterion`. The assembled walk, **Lemmas 13 and 14**, **Proposition 20**. -/
def Criterion : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S →
    (∀ Tr : TreeSys Z, LatApi Tr → KernFor Tr → Nonempty (WalkSys Z)) ∧
    ∀ (μ : ℕ → Z.Gamma → ℝ) (Qv : Finset (Place Z.k)),
      QuaternionKernel.Criterion.Decay μ → SupplyFor μ Qv → NoCoverFor (Z := Z) Qv

/-- Proved in `QuaternionKernel.Orbital`. **Lemmas 16 and 17.** -/
def Orbital : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → SqCriteria Z.k → HypApi Z.toAlg →
    ∀ B : Fixed Z, B.δ.ManyOrbits → ∀ W : WalkSys Z, OrbitalMass B W.toWalkData

/-- Proved in `QuaternionKernel.Mass`. **Proposition 19.** -/
def Mass : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → SqCriteria Z.k → QuaternionKernel.Boxes.Statements Z.k →
    ClassBound Z.k → FarGen Z →
    ∀ B : Fixed Z, B.δ.Deepens → B.Api → ∀ m, B.r < m → B.CleanCount m →
      ∀ W : WalkData Z, OrbitalMass B W → ∀ Qv, B.AdmSet m Qv → SupplyFor W.μ Qv

end

end QuaternionKernel.Contract
