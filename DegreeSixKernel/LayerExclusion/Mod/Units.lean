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
public import DegreeSixKernel.LayerExclusion.Mod.Main
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Lemma 20(a) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace LayerExclusion.Mod

open Matrix Finset

variable {v n : ℕ} [hv : Fact v.Prime]

/-- Some small multiple makes two affine expressions units. -/
theorem exists_shift (hv' : 5 ≤ v) (hn : 1 ≤ n) {a b c d : ZMod (v ^ n)} (hb : IsUnit b)
    (hd : IsUnit d) : ∃ l : ZMod (v ^ n), IsUnit (a + l * b) ∧ IsUnit (c + l * d) := by
  by_contra hno
  push Not at hno
  have h : ∀ l : ℕ, redv v hn a + l * redv v hn b = 0 ∨ redv v hn c + l * redv v hn d = 0 := by
    intro l
    by_contra hl
    push Not at hl
    exact hno l (isUnit_of_redv hn (by simpa using hl.1)) (isUnit_of_redv hn (by simpa using hl.2))
  have hb' := redv_ne_zero hn hb
  have hd' := redv_ne_zero hn hd
  have key : ∀ (A B : ZMod v) (i j : ℕ), B ≠ 0 → i < 3 → j < 3 → A + i * B = 0 → A + j * B = 0 →
      i = j := by
    intro A B i j hB hi hj h1 h2
    have : (i : ZMod v) = j := mul_right_cancel₀ hB (by linear_combination h1 - h2)
    rw [ZMod.natCast_eq_natCast_iff] at this
    exact this.eq_of_lt_of_lt (by omega) (by omega)
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2
  all_goals first
    | exact absurd (key _ _ _ _ hb' (by omega) (by omega) h0 h1) (by omega)
    | exact absurd (key _ _ _ _ hb' (by omega) (by omega) h0 h2) (by omega)
    | exact absurd (key _ _ _ _ hb' (by omega) (by omega) h1 h2) (by omega)
    | exact absurd (key _ _ _ _ hd' (by omega) (by omega) h0 h1) (by omega)
    | exact absurd (key _ _ _ _ hd' (by omega) (by omega) h0 h2) (by omega)
    | exact absurd (key _ _ _ _ hd' (by omega) (by omega) h1 h2) (by omega)

/-- The matrix adding `l k` times column `j` to column `k`. -/
def colAdd {R : Type*} [CommRing R] (j : Fin 4) (l : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  1 + replicateCol Unit (Pi.single j (1 : R)) * replicateRow Unit (fun k => if k = j then 0 else l k)

theorem det_colAdd {R : Type*} [CommRing R] (j : Fin 4) (l : Fin 4 → R) : (colAdd j l).det = 1 := by
  rw [colAdd, det_one_add_replicateCol_mul_replicateRow]
  simp

theorem mul_colAdd {R : Type*} [CommRing R] (y : Matrix (Fin 2) (Fin 4) R) (j : Fin 4)
    (l : Fin 4 → R) (a : Fin 2) (k : Fin 4) :
    (y * colAdd j l) a k = if k = j then y a k else y a k + l k * y a j := by
  rw [colAdd, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, ← Matrix.mul_assoc,
    Matrix.mul_apply]
  by_cases hk : k = j <;> simp [hk, mul_comm, Matrix.mul_apply, Pi.single_apply]

/-- **Lemma 20(a).** A `2 × 4` matrix over `ℤ/v^n` with some unit entry can be moved by
`SL₂ × SL₄` to one with all entries units. -/
theorem exists_all_units (hv' : 5 ≤ v) (hn : 1 ≤ n) (x : Matrix (Fin 2) (Fin 4) (ZMod (v ^ n)))
    (hx : ∃ i j, IsUnit (x i j)) :
    ∃ (g : SpecialLinearGroup (Fin 2) (ZMod (v ^ n)))
      (h : SpecialLinearGroup (Fin 4) (ZMod (v ^ n))),
      ∀ a b, IsUnit ((g.1 * x * h.1) a b) := by
  obtain ⟨i, j, hij⟩ := hx
  obtain ⟨l, hl, -⟩ := exists_shift hv' hn (a := x (i + 1) j) (c := x (i + 1) j) hij hij
  have hne : i + 1 ≠ i := by fin_cases i <;> decide
  let g : Matrix (Fin 2) (Fin 2) (ZMod (v ^ n)) := transvection (i + 1) i l
  have hy : ∀ a, IsUnit ((g * x) a j) := by
    intro a
    by_cases ha : a = i + 1
    · subst ha; rwa [transvection_mul_apply_same]
    · simp only [g]
      rw [transvection_mul_apply_of_ne (ha := ha)]
      have : a = i := by fin_cases a <;> fin_cases i <;> simp_all
      rwa [this]
  choose m hm using fun k => exists_shift hv' hn (a := (g * x) 0 k) (c := (g * x) 1 k) (hy 0) (hy 1)
  refine ⟨⟨g, det_transvection_of_ne _ _ hne l⟩, ⟨colAdd j m, det_colAdd j m⟩, fun a b => ?_⟩
  change IsUnit ((g * x * colAdd j m) a b)
  rw [mul_colAdd]
  split_ifs with hb
  · subst hb; exact hy a
  · fin_cases a
    exacts [(hm b).1, (hm b).2]

/-- Indexing of rows. -/
def row (a : Bool) : Fin 2 := if a then 1 else 0

/-- Indexing of columns. -/
def col (p b : Bool) : Fin 4 := ⟨2 * p.toNat + b.toNat, by cases p <;> cases b <;> decide⟩

/-- Reading a matrix in the coordinates of `UMat`. -/
def ofMat {R : Type*} (x : Matrix (Fin 2) (Fin 4) R) : UMat R := fun a p b => x (row a) (col p b)

end LayerExclusion.Mod
end
