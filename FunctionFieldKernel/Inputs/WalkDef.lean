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

public import FunctionFieldKernel.Inputs.Defs

/-!
# The interface between the walk on the trees and the orbital mass

`WalkSys Z` is a walk on (a part of) the product of the trees at `∞` and at the places of
`S`, with the geometry that the orbital mass needs. All counting happens on the slice of
vertices whose components at the places of `S` agree with those of the base vertex `o`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

namespace Inputs

open KernelCore

noncomputable section

/-- The walk with its geometry. -/
structure WalkSys (Z : Setup) extends WalkData Z where
  /-- The base vertex. At the places of `S` it is the vertex attached to `O`. -/
  o : V
  /-- The distance between the components of two vertices in the tree at `i`. -/
  d : Z.Tv → V → V → ℕ
  d_smul : ∀ i (g : Z.Gamma) x y, d i (g • x) (g • y) = d i x y
  d_self : ∀ i x, d i x x = 0
  d_comm : ∀ i x y, d i x y = d i y x
  d_le : ∀ i x y z, d i x z ≤ d i x y + d i y z
  /-- An element of `Γ` moving a vertex of the slice through `o` into that slice lies in `O`. -/
  fix : ∀ (g : Z.Gamma) (x : V), (∀ v, d (some v) o x = 0) → (∀ v, d (some v) o (g • x) = 0) →
    (g : Z.G).val ∈ Z.O
  /-- Displacement at a place of `S`: if `s g ∈ O` with `ord_v s ≤ a` and the trace of `g`
  has `ord_v ≤ -a`, then `g` moves the component of `x` by `2a` whenever that component
  agrees with the one of `o`. -/
  disp : ∀ (g : Z.Gamma) (v : {v // v ∈ Z.S}) (x : V) (s : Z.k) (a : ℕ),
    d (some v) o x = 0 → s ≠ 0 → s • (g : Z.G).val ∈ Z.O → ordv v.1 s ≤ a →
    (g : Z.G).tr ≠ 0 → ordv v.1 (g : Z.G).tr ≤ -a → d (some v) x (g • x) = 2 * a
  /-- The kernel at the chosen displacements. -/
  kern : ∀ T, T₀ ≤ T → ∀ x y : V, (∀ i, d i x y = 2 * j T i) →
    dens T ≤ Crit.kpow M.kernel T x y
  /-- The axis at `∞` of a torus `k(r)`, `r² = F`, split at `∞`: vertices `x m` on the slice
  through `o`, spaced by `2` along the axis. Every element `g` of the torus moves each of
  them at `∞` by twice the pole order of its trace. -/
  axis : ∀ (F : Z.k) (r : Z.D), F ≠ 0 → InfSq F → IsRoot Z.toAlg F r →
    ∃ x : ℕ → V, (∀ m v, d (some v) o (x m) = 0) ∧
      (∀ m n, d none (x m) (x n) = 2 * ((m : ℤ) - n).natAbs) ∧
      ∀ (g : Z.Gamma) (a b : Z.k), (g : Z.G).val = qelt Z.toAlg r a b →
        ∀ m, d none (x m) (g • x m) = 2 * (-ordInf (g : Z.G).tr).toNat

/-- The trees, the finiteness of orbits and stabilizers, and the walk. -/
def Contract.Trees : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → Nonempty (WalkSys Z)

/-- The orbital mass on a given walk. -/
def Contract.Orbital : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → SqCriteria Z.k →
    ∀ B : Fixed Z, B.δ.ManyOrbits → ∀ W : WalkSys Z, OrbitalMass B W.toWalkData

/-- The two halves give the contract `Walk`. -/
theorem walk_of (hT : Contract.Trees) (hO : Contract.Orbital) : Contract.Walk :=
  fun Z hZ hA hC B hB =>
    let ⟨W⟩ := hT Z hZ hA
    ⟨W.toWalkData, hO Z hZ hA hC B hB W⟩

end

end Inputs
