/-
Original code: Peter W. Murphy, The Boundaries of Class (2026),
https://github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
-- Adapted from github.com/DrMurphyIsIn/boundaries-of-class (commit d7d82c36, Apache-2.0), file ELEM/Defs.lean.
-- Changes: the order is Z[sqrt(-q)], the grid is square and the parameters are simpler.
-- This file was also given a `module` header and its declarations were made public.

/-!
# Objects of the determinant method

Green's derivative determinant (hexagon 2610.00311) with van Dijk's auxiliary prime
(hexagon 2610.00409), in the order `ℤ[√(-q)]`.
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Zeta.Det

open QuadraticAlgebra

/-- Kept so that the adapted files read unchanged: the radicand itself. -/
abbrev cq (q : ℕ) : ℕ := q

/-- `ℤ[√(-c)]`. -/
abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

/-- `𝔽_p[√(-c)]`. -/
abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

/-- `-c` is not a square mod `p`. -/
def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

/-- Number of powers of `z̄`. -/
def Sof (R : ℕ) : ℕ := R / 16

/-- Number of derivatives. -/
abbrev Jof (R : ℕ) : ℕ := Sof R

/-- Side of the square grid of nodes. -/
def Gof (R : ℕ) : ℕ := Nat.sqrt R + 1

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (_q R : ℕ) : Type := Fin (Gof R) × Fin (Gof R)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

/-- The node `i + j √(-q)`. -/
def node (q R : ℕ) (n : Node q R) : OK (cq q) := ⟨((n.1 : ℕ) : ℤ), ((n.2 : ℕ) : ℤ)⟩

/-- Entry `(r)_k z^(r-k) z̄^s`. -/
def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end CubicSupply.Zeta.Det
end
