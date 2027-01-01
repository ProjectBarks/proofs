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
public import DegreeSixKernel.CountCover.Cl.Shim
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Symmetric integral ternary forms in coordinates -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CountCover.Cl

noncomputable section

open Matrix CountCover.Cl.BB

abbrev G3 := SL3 ℤ

/-- The symmetric matrix with diagonal `a, b, c` and off-diagonal entries `x, y, z`. -/
def sm (a b c x y z : ℤ) : M3 ℤ := !![a, x, y; x, b, z; y, z, c]

/-- The matrix of an element of `SL₃(ℤ)`. -/
abbrev mm (g : G3) : M3 ℤ := g.1

def mk (M : M3 ℤ) (h : M.det = 1) : G3 := ⟨M, h⟩

@[simp] theorem mm_mk (M : M3 ℤ) (h : M.det = 1) : mm (mk M h) = M := rfl

theorem mm_mul (g h : G3) : mm (g * h) = mm g * mm h := rfl

theorem det_mm (g : G3) : (mm g).det = 1 := g.2

theorem pb_mul (g h : G3) (A : M3 ℤ) : pb (mm (g * h)) A = pb (mm h) (pb (mm g) A) := by
  simp only [pb, mm_mul, transpose_mul, Matrix.mul_assoc]

theorem pb_one (A : M3 ℤ) : pb (mm 1) A = A := by
  change (1 : M3 ℤ)ᵀ * A * 1 = A; simp

theorem pb_inv {g : G3} {A B : M3 ℤ} (h : pb (mm g) A = B) : pb (mm g⁻¹) B = A := by
  rw [← h, ← pb_mul, mul_inv_cancel, pb_one]

theorem pb_app (E A : M3 ℤ) (i j : Fin 3) :
    pb E A i j = ∑ k, ∑ l, E k i * A k l * E l j := by
  simp only [pb, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]; ring

theorem uni_pb (g : G3) {A : M3 ℤ} (h : Unimod A) : Unimod (pb (mm g) A) := by
  refine ⟨?_, ?_⟩
  · simp only [pb, transpose_mul, transpose_transpose, h.1, Matrix.mul_assoc]
  · simp [pb, det_mm, h.2]

theorem qf_pb (E A : M3 ℤ) (v : Fin 3 → ℤ) : qf (pb E A) v = qf A (E *ᵥ v) := by
  simp only [qf, pb_app, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem eq_sm {A : M3 ℤ} (h : Aᵀ = A) :
    A = sm (A 0 0) (A 1 1) (A 2 2) (A 0 1) (A 0 2) (A 1 2) := by
  have s : ∀ i j, A j i = A i j := fun i j ↦ congrFun (congrFun h i) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sm, s 0 1, s 0 2, s 1 2]

theorem ex_sm {A : M3 ℤ} (h : Aᵀ = A) : ∃ a b c x y z, A = sm a b c x y z := ⟨_, _, _, _, _, _, eq_sm h⟩

theorem det_sm (a b c x y z : ℤ) :
    (sm a b c x y z).det = a * b * c + 2 * x * y * z - a * z ^ 2 - b * y ^ 2 - c * x ^ 2 := by
  simp [sm, det_fin_three]; ring

theorem qf_sm (a b c x y z u v w : ℤ) :
    qf (sm a b c x y z) ![u, v, w] =
      a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * x * u * v + 2 * y * u * w + 2 * z * v * w := by
  simp [sm, qf, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem sm_inj {a b c x y z a' b' c' x' y' z' : ℤ} (h : sm a b c x y z = sm a' b' c' x' y' z') :
    a = a' ∧ b = b' ∧ c = c' ∧ x = x' ∧ y = y' ∧ z = z' :=
  ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 1) 1, congrFun (congrFun h 2) 2,
    congrFun (congrFun h 0) 1, congrFun (congrFun h 0) 2, congrFun (congrFun h 1) 2⟩

theorem vec3 (v : Fin 3 → ℤ) : v = ![v 0, v 1, v 2] := by
  ext i; fin_cases i <;> rfl

theorem ne3 {u v w : ℤ} (h : ¬ (u = 0 ∧ v = 0 ∧ w = 0)) : (![u, v, w] : Fin 3 → ℤ) ≠ 0 := by
  intro e; exact h ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩

/-- Upper unitriangular change of basis. -/
def up (k l m : ℤ) : G3 := mk !![1, k, m; 0, 1, l; 0, 0, 1] (by simp [det_fin_three])

theorem pb_up (a b c x y z k l m : ℤ) :
    pb (mm (up k l m)) (sm a b c x y z) =
      sm a (b + 2 * k * x + k ^ 2 * a)
        (c + 2 * l * z + l ^ 2 * b + 2 * m * (y + l * x) + m ^ 2 * a)
        (x + k * a) (y + l * x + m * a) (z + l * b + k * (y + l * x) + m * (x + k * a)) := by
  ext i j; rw [pb_app]
  fin_cases i <;> fin_cases j <;> simp [up, sm, Fin.sum_univ_three] <;> ring

def sw1 : G3 := mk !![0, -1, 0; 1, 0, 0; 0, 0, 1] (by simp [det_fin_three])
def sw2 : G3 := mk !![1, 0, 0; 0, 0, -1; 0, 1, 0] (by simp [det_fin_three])

theorem pb_sw1 (a b c x y z : ℤ) : pb (mm sw1) (sm a b c x y z) = sm b a c (-x) z (-y) := by
  ext i j; rw [pb_app]
  fin_cases i <;> fin_cases j <;> simp [sw1, sm, Fin.sum_univ_three]

theorem pb_sw2 (a b c x y z : ℤ) : pb (mm sw2) (sm a b c x y z) = sm a c b y (-x) (-z) := by
  ext i j; rw [pb_app]
  fin_cases i <;> fin_cases j <;> simp [sw2, sm, Fin.sum_univ_three]

/-- A least value of a natural-valued function on a nonempty set. -/
theorem ex_min {α : Type} (f : α → ℕ) (P : α → Prop) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have h' : ∃ n, ∃ a, P a ∧ f a = n := let ⟨a, ha⟩ := h; ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, e⟩ := Nat.find_spec h'
  exact ⟨a, ha, fun b hb ↦ e ▸ Nat.find_min' h' ⟨b, hb, rfl⟩⟩

end

end CountCover.Cl
end
