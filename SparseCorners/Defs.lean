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

public import Mathlib

/-!
# Definitions

The definition of `Challenge.lean`, repeated verbatim for the proof.
-/

@[expose] public section

namespace SparseCorners

open MeasureTheory Filter Topology

universe u

/-- The multiple ergodic average `(1/N) ∑_{n=1}^N ∏_i f_i(T_i^{a(n)} x)`. Here `T^m f = f ∘ T^m`.
The value at `N = 0` is `0` and plays no role in limits as `N → ∞`. -/
noncomputable def multipleAverage {X : Type u} [MeasurableSpace X] {l : ℕ} (T : Fin l → X ≃ᵐ X) (f : Fin l → X → ℂ)
    (a : ℕ → ℕ) (N : ℕ) (x : X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i, f i ((⇑(T i))^[a n] x)

end SparseCorners

end
