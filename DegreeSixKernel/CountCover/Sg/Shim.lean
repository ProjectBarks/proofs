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
/-! # `SL₃` preliminaries -/

set_option linter.all false

namespace CountCover.Sg

open Matrix Matrix.SpecialLinearGroup

abbrev SL3 (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 3) R
abbrev M3 (R : Type*) := Matrix (Fin 3) (Fin 3) R
abbrev Mat3 (R : Type*) := Matrix (Fin 3) (Fin 3) R
abbrev Vec3 (R : Type*) := Fin 3 → R

def mmap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat3 R) : Mat3 S := A.map φ
theorem mmap_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A B : Mat3 R) :
    mmap φ (A * B) = mmap φ A * mmap φ B := Matrix.map_mul
theorem mmap_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mmap φ (1 : Mat3 R) = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
theorem det_mmap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Mat3 R) :
    (mmap φ A).det = φ A.det := (φ.map_det A).symm

/-- Every entry is at most `R` in absolute value. -/
def Bnd (R : ℝ) (M : M3 ℝ) : Prop := ∀ i j, |M i j| ≤ R

/-- The two standard forms: the identity and `2xz - y²`. -/
def std (b : Bool) : M3 ℤ := if b then !![0, 0, 1; 0, -1, 0; 1, 0, 0] else 1

section Ring
variable {R : Type*} [CommRing R]

abbrev mat (g : SL3 R) : M3 R := g.1
theorem sl_ext {g h : SL3 R} (H : mat g = mat h) : g = h := Subtype.ext H
@[simp] theorem mat_mul (g h : SL3 R) : mat (g * h) = mat g * mat h := rfl
@[simp] theorem mat_one : mat (1 : SL3 R) = 1 := rfl
@[simp] theorem mat_mk (A : M3 R) (h : A.det = 1) : mat (⟨A, h⟩ : SL3 R) = A := rfl
@[simp] theorem mat_inv_mul (g : SL3 R) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul]; simp
@[simp] theorem mat_mul_inv (g : SL3 R) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul]; simp
theorem det_mat (g : SL3 R) : (mat g).det = 1 := g.2
def dg (d : Fin 3 → R) (h : d 0 * d 1 * d 2 = 1) : SL3 R :=
  ⟨diagonal d, by rw [det_diagonal, Fin.prod_univ_three, h]⟩
@[simp] theorem mat_dg (d : Fin 3 → R) (h : d 0 * d 1 * d 2 = 1) : mat (dg d h) = diagonal d := rfl
end Ring

end CountCover.Sg
end
