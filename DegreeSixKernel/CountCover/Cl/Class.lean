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
public import DegreeSixKernel.CountCover.Cl.Main
public import DegreeSixKernel.CountCover.Cl.Indef
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Indefinite unimodular ternary forms of determinant one are equivalent to `2xz - y²` -/

namespace CountCover.Cl

open BB

theorem exists_pb_eq_std {A : M3 ℤ} (hA : Unimod A) (h : ∃ v, qf A v ≤ 0 ∧ v ≠ 0) :
    ∃ g : G3, pb (mm g) A = std true := by
  obtain ⟨v, h0, hv⟩ := Iv.isoVec_main A hA h
  exact indef hA h0 hv

end CountCover.Cl
end
