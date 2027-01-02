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

public import SuperApproximation.Perfect.Radical

/-!
# The input for the rational affine data of a `RadSys`

Given a `RadSys` and coordinates `φ` on `R ⧸ [R, R]` with the induced action `f` of `𝔤`,
later modules produce the rational part of an `AffModel`: the action `σ` of `Γ` on
`R ⧸ [R, R]` and the cocycle `v` relative to a Levi section modulo `[R, R]`.
-/

@[expose] public section

set_option linter.all false

open Shared Matrix
open ModelSetup.PO

namespace ModelSetup.AB

variable {d n : ℕ}

/-- Coordinates `φ` on `R ⧸ [R, R]` and the induced representation `f`. -/
structure VecIn (Γ : Subgroup (GL (Fin d) ℚ)) (𝔤 : LieModel) (π : QMat d →ₗ[ℚ] QVec 𝔤.D)
    (φ : QMat d →ₗ[ℚ] QVec n) (f : QVec 𝔤.D →ₗ[ℚ] QMat n) : Prop where
  sys : RadSys Γ 𝔤 π
  pos : 0 < n
  surj : ∀ w, ∃ x ∈ rad Γ π, φ x = w
  ker : ∀ x ∈ rad Γ π, φ x = 0 ↔ x ∈ brSpan (rad Γ π)
  lie : ∀ x ∈ lieQ Γ, ∀ y ∈ rad Γ π, φ (bq x y) = f (π x) *ᵥ φ y

end ModelSetup.AB
