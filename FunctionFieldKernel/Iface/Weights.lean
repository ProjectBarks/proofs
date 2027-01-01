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

public import FunctionFieldKernel.Iface.Local

/-!
# The walk as seen from the count of good elements

`WalkData Z` is everything the supply of good elements sees of the walk on the product of
the trees at `∞` and at the places of `S`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open IsDedekindDomain

namespace KernelCore

noncomputable section

/-- The index set of the trees: `none` is `∞`. -/
abbrev Setup.Tv (Z : Setup) : Type := Option {v // v ∈ Z.S}

/-- `q_i = Nm(p_i)`. -/
def treeQ (Z : Setup) : Z.Tv → ℕ
  | none => qcard Z.k
  | some v => resCard v.1

/-- `ord_{p_i}`. -/
def treeOrd (Z : Setup) : Z.Tv → Z.k → ℤ
  | none => ordInf
  | some v => ordv v.1

/-- `Sz(j) = ∏_i q_i ^ j_i`. -/
def treeSz (Z : Setup) (j : Z.Tv → ℕ) : ℝ := ∏ i : Z.Tv, (treeQ Z i : ℝ) ^ j i

/-- `(A) = ∏_{v ∈ S} v ^ j_v`. -/
def GenAt (Z : Setup) (j : Z.Tv → ℕ) (A : OInt Z.k) : Prop :=
  Ideal.span {A} = ∏ v : {v // v ∈ Z.S}, v.1.asIdeal ^ j (some v)

/-- `ord_{p_i}(c² z / A) = -j_i` at every tree. -/
def DispAt (Z : Setup) (j : Z.Tv → ℕ) (A c z : OInt Z.k) : Prop :=
  z ≠ 0 ∧ ∀ i, treeOrd Z i ((c : Z.k) ^ 2 * z / A) = -(j i : ℤ)

/-- The walk. At each large time `T` it singles out half-distances `j T`, exponentially
far out in every tree, at which the kernel is at least `dens T`. -/
structure WalkData (Z : Setup) where
  V : Type
  [act : MulAction Z.Gamma V]
  M : Crit.Model Z.Gamma V
  j : ℕ → Z.Tv → ℕ
  dens : ℕ → ℝ
  T₀ : ℕ
  c : ℝ
  a : ℝ
  e : ℕ
  c_pos : 0 < c
  a_pos : 0 < a
  far : ∀ T, T₀ ≤ T → ∀ i, 1 ≤ j T i ∧ j T i ≤ T ∧
    a * (12 / 11 : ℝ) ^ T ≤ (treeQ Z i : ℝ) ^ j T i
  dens_ge : ∀ T, T₀ ≤ T → c / ((T : ℝ) + 1) ^ e / treeSz Z (j T) ^ 2 ≤ dens T

attribute [instance] WalkData.act

/-- **Orbital mass.** For a member of the family with displacements `j T`, with
`m₀ lev ∣ c`, there is a finite set of elements of `Γ(lev)` of trace `tr t`, each commuting
with an element of trace `2x` for every deep unit `x + y√F`, whose mass is at least
`κ dens(T) |Cl(L)| Reg_L`. -/
def OrbitalMass {Z : Setup} (B : Fixed Z) (W : WalkData Z) : Prop :=
  ∃ (κ : ℝ) (T₀ : ℕ), 0 < κ ∧ ∀ T : ℕ, T₀ ≤ T →
    ∀ (l : Z.Lev) (A c z : OInt Z.k),
      GenAt Z (W.j T) A → DispAt Z (W.j T) A c z → c ∈ Ideal.span {B.δ.m₀} * l.1 →
      B.Member A c z →
      ∀ (L : Type) [Field L] [FFld L] [Algebra Z.k L], IsQuad (radF A c z : Z.k) L →
        Compat Z.k L →
        ∃ E : Finset Z.Gamma,
          (∀ g ∈ E, g ∈ Z.cong l ∧ (g : Z.G).tr = famTr A c z ∧
            ∀ x y : Z.k, B.δ.DeepUnit (radF A c z) x y →
              ∃ g' : Z.Gamma, g' * g = g * g' ∧ (g' : Z.G).tr = 2 * x) ∧
          κ * W.dens T * hR (radF A c z) L ≤ ∑ g ∈ E, W.M.mu T g

end

end KernelCore
