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
public import DegreeSixKernel.KernelCore.Ord.Model
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The diagonal form of good elements -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KernelCore.Dg

open KernelCore KernelCore.Ord DegreeSixKernel WithZero Polynomial

noncomputable section
section Gen

open Matrix Finset IsLocalRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `∏_{j ∈ s} (X - r j)`. -/
def prodX (s : Finset n) (r : n → R) : R[X] := ∏ j ∈ s, (X - C (r j))

theorem monic_prodX (s : Finset n) (r : n → R) : (prodX s r).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_prodX [Nontrivial R] (s : Finset n) (r : n → R) :
    (prodX s r).natDegree = s.card := by
  rw [prodX, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp

theorem eval_prodX (s : Finset n) (r : n → R) (x : R) :
    (prodX s r).eval x = ∏ j ∈ s, (x - r j) := by simp [prodX, eval_prod]

theorem map_prodX {S : Type*} [CommRing S] (f : R →+* S) (s : Finset n) (r : n → R) :
    (prodX s r).map f = prodX s fun j => f (r j) := by simp [prodX, Polynomial.map_prod]

theorem prodX_eq (r : n → R) (i : n) :
    prodX univ r = (X - C (r i)) * prodX (univ.erase i) r :=
  (mul_prod_erase _ (fun j => X - C (r j)) (mem_univ i)).symm

theorem eval_deriv_prodX (r : n → R) (i : n) :
    (derivative (prodX univ r)).eval (r i) = (prodX (univ.erase i) r).eval (r i) := by
  rw [prodX_eq r i]; simp

end Gen

/-! ## Over `ℤ_v` -/

variable {Z : Setup} {v : Place}

/-- An integral matrix over `ℤ_v`. -/
def toInt {d : ℕ} {A : Mat d (Kv v)} (h : MDp v 0 A) : Mat d (Zv v) :=
  Matrix.of fun i j ↦ ⟨A i j, mem_Zv.2 (h i j)⟩

theorem map_toInt {d : ℕ} {A : Mat d (Kv v)} (h : MDp v 0 A) :
    (Ov v).subtype.mapMatrix (toInt h) = A := rfl

theorem map_diag {d : ℕ} (r : Fin d → Zv v) :
    (Ov v).subtype.mapMatrix (Matrix.diagonal r) = Matrix.diagonal fun i ↦ (r i : Kv v) :=
  Matrix.diagonal_map (map_zero _)

theorem mdp_model (M : MatModel Z v) {n : ℕ} {x : Z.Dv v} : MDp v n (M.ψ x) ↔ Dp v n x :=
  (M.mem n x).symm

end

end KernelCore.Dg
end
