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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Preliminaries for the classification of unimodular ternary forms. -/

namespace CountCover.Cl.BB

abbrev M3 (R : Type) := Matrix (Fin 3) (Fin 3) R
abbrev SL3 (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 3) R

def castM (R : Type) [CommRing R] (M : M3 ℤ) : M3 R := M.map (Int.castRingHom R)
def pb {R : Type} [CommRing R] (g B : M3 R) : M3 R := g.transpose * B * g
def qf {R : Type} [CommRing R] (A : M3 R) (v : Fin 3 → R) : R := dotProduct v (A.mulVec v)
def Unimod {R : Type} [CommRing R] (B : M3 R) : Prop := B.transpose = B ∧ B.det = 1
def std (b : Bool) : M3 ℤ := if b then !![0, 0, 1; 0, -1, 0; 1, 0, 0] else 1
def IsoVec : Prop := ∀ A : M3 ℤ, Unimod A → (∃ v, qf A v ≤ 0 ∧ v ≠ 0) → ∃ v, qf A v = 0 ∧ v ≠ 0

end CountCover.Cl.BB
end
