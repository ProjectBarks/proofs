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

public import GapLabelling.Shared.Surf

@[expose] public section

section
/-!
# The cobordism group of path systems

`C.T x c y` is the class of the oriented path system with base lattice `⟨x, c⟩` and step `y`.
`C.eps` is the class of odd Euler characteristic. If that class vanishes, some closed surface
family has odd Euler characteristic.
-/

noncomputable section

namespace GapLabelling.Shared

/-- `v` lies in the rational span of `x` and `c`. -/
def Dep (x c v : Lam) : Prop := ∃ n a b : ℤ, n ≠ 0 ∧ n • v = a • x + b • c

/-- `x` and `y` are linearly independent. -/
def Indep (x y : Lam) : Prop := ∀ m n : ℤ, m • x + n • y = 0 → m = 0 ∧ n = 0

/-- `(x, c)` spans a nondegenerate base lattice whose first generator lies on a line of one
of the nine families. -/
def IsBase (x c : Lam) : Prop := odet x c ≠ 0 ∧ ∃ i, ell i x = 0

/-- `(x, c, y)` describes a path system. -/
def IsPath (x c y : Lam) : Prop := IsBase x c ∧ ¬ Dep x c y

/-- An abelian group of cobordism classes of path systems. -/
structure Cob where
  /-- The group of classes. -/
  Q : Type
  [grp : AddCommGroup Q]
  /-- The class of a closed surface of odd Euler characteristic. -/
  eps : Q
  /-- The class of the path system `(x, c, y)`. -/
  T : Lam → Lam → Lam → Q
  eps_add_self : eps + eps = 0
  sound : eps = 0 → OddSurface
  /-- The step matters only modulo the base lattice. -/
  shift : ∀ x c y (m n : ℤ), IsPath x c y → T x c (y + m • x + n • c) = T x c y
  neg : ∀ x c y, IsPath x c y → T x c (-y) = -T x c y
  /-- Exchanging the generators of the base reverses the orientation. -/
  exch : ∀ x c y, IsPath x c y → IsBase c x → T c x y = -T x c y
  /-- Pair of pants over a fixed base. -/
  pants : ∀ x c a b, IsPath x c a → IsPath x c b → IsPath x c (a + b) →
    T x c (a + b) = T x c a + T x c b + u0 x c • eps
  /-- Additivity in the second generator when base generator `x` and step `y` lie on one line.
  Terms with `v` on that line count as zero. -/
  ladder : ∀ (i : Fin 9) (x y a b : Lam), ell i x = 0 → ell i y = 0 → Indep x y →
    (if ell i (a + b) = 0 then 0 else T x (a + b) y) =
      (if ell i a = 0 then 0 else T x a y) + (if ell i b = 0 then 0 else T x b y)
  /-- Exchanging the second generator and the step reverses the orientation. -/
  swap : ∀ x u v, IsPath x u v → IsPath x v u → T x u v + T x v u = 0

attribute [instance] Cob.grp

/-- A cobordism group of path systems exists. -/
def CobExists : Prop := Nonempty Cob

/-- In every such group the odd class vanishes. -/
def CobVanishes : Prop := ∀ C : Cob, C.eps = 0

end GapLabelling.Shared
end
end
