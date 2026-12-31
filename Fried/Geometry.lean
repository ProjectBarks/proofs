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

/-! Geometric vocabulary used inside the proof. -/

@[expose] public section

namespace Fried

open Set Filter Topology

/-- An orientation-preserving homeomorphism. On a connected surface one point decides. -/
def PreservesOrientation {S : Surface} (f : S ≃ₜ S) : Prop :=
  ∃ e ∈ S.atlas, ∃ p ∈ e.target, S.PositiveAt (fun q => f (e.symm q)) e.target p

/-- The image of a curve under a homeomorphism. -/
def Loop.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) (c : Loop X) :
    Loop Y := (toC f).comp c

/-- The geometric intersection matrix. -/
noncomputable def FillingPair.inter {S : Surface} {A B : Type} (P : FillingPair S A B) :
    Matrix A B ℕ := fun a b => (intersectionNumber (P.curve (.inl a)) (P.curve (.inr b))).toNat

/-! ### Growth -/

/-- `s n` grows like `ρ ^ n` up to constant factors. -/
def GrowsAt (s : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, c * ρ ^ n ≤ s n ∧ s n ≤ C * ρ ^ n

/-- Total intersection number of `g^[n] c` with the curves of the family `F`. -/
noncomputable def totalInter {X V : Type} [TopologicalSpace X] [Fintype V] (g : X ≃ₜ X)
    (c : Loop X) (F : V → Loop X) (n : ℕ) : ℝ :=
  ∑ v, ((intersectionNumber (Loop.map (hpow g n) c) (F v)).toNat : ℝ)

/-- `totalInter` is eventually at least a positive multiple of `ρ ^ n`. -/
def InterGrowsGe {X V : Type} [TopologicalSpace X] [Fintype V] (g : X ≃ₜ X)
    (c : Loop X) (F : V → Loop X) (ρ : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ᶠ n in atTop, k * ρ ^ n ≤ totalInter g c F n

/-- `totalInter` is eventually finite and at most a multiple of `ρ ^ n`. -/
def InterGrowsLe {X V : Type} [TopologicalSpace X] [Fintype V] (g : X ≃ₜ X)
    (c : Loop X) (F : V → Loop X) (ρ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ n in atTop, (∀ v, intersectionNumber (Loop.map (hpow g n) c) (F v) ≠ ⊤) ∧
    totalInter g c F n ≤ K * ρ ^ n

end Fried
