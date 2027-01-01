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

public import GapLabelling.Arith.Basic

@[expose] public section

section
/-!
# The arithmetic certificate

`tau` are the weights of the offsets in the functional, `omega` the parity weights of lines.
-/

noncomputable section

namespace GapLabelling.Arith

open GapLabelling.Shared

/-- Common odd multiple of the norms of the determinants of pairs of normals. -/
def NN : ℤ := 1017000775

/-- The integer `n` in `𝒪`. -/
def oint (n : ℤ) : Ord := ![n, 0, 0, 0, 0, 0]

@[simp] lemma emb_oint (n : ℤ) : emb (oint n) = n := emb_int n

/-- Conjugation `r ↦ -r`. -/
def oconj (x : Ord) : Ord := ![x 0, x 1, x 2, -x 3, -x 4, -x 5]

/-- Adjugate in `ℤ[s]`. -/
def cadj (x : Ord) : Ord :=
  ![x 0 ^ 2 + 2 * x 0 * x 2 - x 1 ^ 2 - x 1 * x 2 + x 2 ^ 2, -x 0 * x 1 + x 2 ^ 2,
    -x 0 * x 2 + x 1 ^ 2 - x 2 ^ 2, 0, 0, 0]

/-- Adjugate in `𝒪`. -/
def oadj (x : Ord) : Ord := omul (oconj x) (cadj (omul x (oconj x)))

/-- Norm in `𝒪`. -/
def onorm (x : Ord) : ℤ := cnorm (omul x (oconj x) 0) (omul x (oconj x) 1) (omul x (oconj x) 2)

/-- Determinant of two normals. -/
def dl (i j : Fin 9) : Ord := odet (nrm i) (nrm j)

/-- `NN / dl i j`. -/
def inv (i j : Fin 9) : Ord := (NN / onorm (dl i j)) • oadj (dl i j)

/-- Direction of the base point. -/
def bdir (i : Fin 9) : Lam := if i = 8 then (oone, 0) else (0, oone)

/-- Oriented direction of family `i`. -/
def dd (i : Fin 9) : Lam := ((nrm i).2, -(nrm i).1)

/-- `det(bdir i, dd j)`. -/
def ca (i j : Fin 9) : Ord := odet (bdir i) (dd j)

/-- Weights of the offsets. -/
def tau : Fin 9 → Ord :=
  ![0, 0, ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], 0,
    ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1]]

/-- Parity weights of the lines of each family. -/
def omg (i : Fin 9) : Ord := if i = 8 then ![0, 0, 0, 1, 1, 1] else ![0, 0, 0, 0, 1, 1]

/-- `lam (d e²) ≡ lam (rho d e)` modulo 2. -/
def rho (d : Ord) : Ord := ![0, 0, 0, d 3, d 4 + d 5, d 4]

/-- The coefficient of `e₁` in the parity of a corner. -/
def resid (i j : Fin 9) : Ord :=
  rho (omul (dl i j) (ca i j)) + omul (tau i) (ca i j) + tau j - omul (dl i j) (omg i)

set_option maxRecDepth 100000 in
lemma cert_inv : ∀ i j : Fin 9, i ≠ j → omul (dl i j) (inv i j) = oint NN := by decide +kernel

set_option maxRecDepth 100000 in
lemma cert_resid : ∀ i j : Fin 9, i ≠ j → ∀ k : Fin 6, resid i j k % 2 = 0 := by decide +kernel

lemma cert_self : ∀ i : Fin 9, ca i i = -oone := by decide +kernel

lemma odd_NN : Odd NN := ⟨508500387, rfl⟩

end GapLabelling.Arith
end
end
