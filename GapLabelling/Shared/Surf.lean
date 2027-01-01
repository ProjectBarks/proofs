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

public import GapLabelling.Arith.Gamma
public import GapLabelling.Oper.Fold

@[expose] public section

section
/-!
# Families of combinatorial surfaces over the cut plane

A `Surf o` is a `Λ`-equivariant family, indexed by points `p` of the plane, of closed
oriented combinatorial surfaces given as rotation systems on darts `(t, g)`.
`next` goes around a face, `twin` crosses an edge, and `next ∘ twin` goes around a vertex.
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory 

/-- A dart: a type and a lattice translate. -/
abbrev Dart (n : ℕ) : Type := Fin n × Lam

/-- Translate a dart. -/
def Dart.shift {n : ℕ} (h : Lam) (d : Dart n) : Dart n := (d.1, d.2 + h)

/-- The darts following a dart along its face and across its edge. -/
structure Links (n : ℕ) where
  next : Dart n
  twin : Dart n

/-- Links of the dart `(t, g)` at `p`, from the links of `(t, 0)`. -/
def linksAt {n : ℕ} (st : Fin n → Pl → Option (Links n)) (p : Pl) (d : Dart n) :
    Option (Links n) :=
  (st d.1 (p - proj d.2)).map fun l => ⟨l.next.shift d.2, l.twin.shift d.2⟩

/-- Face successor; the identity on absent darts. -/
def nextAt {n : ℕ} (st : Fin n → Pl → Option (Links n)) (p : Pl) (d : Dart n) : Dart n :=
  ((linksAt st p d).map Links.next).getD d

/-- Opposite dart; the identity on absent darts. -/
def twinAt {n : ℕ} (st : Fin n → Pl → Option (Links n)) (p : Pl) (d : Dart n) : Dart n :=
  ((linksAt st p d).map Links.twin).getD d

/-- Rotation around the initial vertex. -/
def rotAt {n : ℕ} (st : Fin n → Pl → Option (Links n)) (p : Pl) (d : Dart n) : Dart n :=
  nextAt st p (twinAt st p d)

/-- An equivariant, locally constant family of closed oriented combinatorial surfaces. -/
structure Surf (o : Off) where
  /-- Number of dart types. -/
  n : ℕ
  /-- Links of the dart `(t, 0)` at each point, `none` where it is absent. -/
  st : Fin n → Pl → Option (Links n)
  /-- Each dart type is present only over a bounded region. -/
  bdd : ∀ t, ∃ R : ℝ, ∀ p, (st t p).isSome → |p.1| ≤ R ∧ |p.2| ≤ R
  /-- The state of each dart type is constant on the cells of finitely many lines. -/
  cut : ∀ t, ∃ L : Finset Line, ∀ p q : Pl,
    (∀ l ∈ L, (0 ≤ side o l p ↔ 0 ≤ side o l q)) → st t p = st t q
  next_some : ∀ p d, (linksAt st p d).isSome → (linksAt st p (nextAt st p d)).isSome
  twin_some : ∀ p d, (linksAt st p d).isSome → (linksAt st p (twinAt st p d)).isSome
  twin_twin : ∀ p d, twinAt st p (twinAt st p d) = d
  twin_ne : ∀ p d, (linksAt st p d).isSome → twinAt st p d ≠ d
  /-- A uniform bound on the degrees of faces and vertices. -/
  N : ℕ
  next_per : ∀ p d, ∃ k, 0 < k ∧ k ≤ N ∧ (nextAt st p)^[k] d = d
  rot_per : ∀ p d, ∃ k, 0 < k ∧ k ≤ N ∧ (rotAt st p)^[k] d = d

/-- Share of the Euler characteristic carried by the dart `(t, 0)` at `p`. -/
def Surf.weight {o : Off} (S : Surf o) (t : Fin S.n) (p : Pl) : ℝ :=
  if (S.st t p).isSome then
    1 / (Function.minimalPeriod (rotAt S.st p) (t, 0) : ℝ) +
      1 / (Function.minimalPeriod (nextAt S.st p) (t, 0) : ℝ) - 1 / 2
  else 0

/-- The integrated Euler characteristic `∫ (V - E + F)` per fundamental domain of `Λ`. -/
def Surf.euler {o : Off} (S : Surf o) : ℝ := ∑ t, ∫ p, S.weight t p

/-- Half the Euler characteristic of any such family is a trace. -/
def HalfEuler : Prop :=
  ∀ (o : Off) (S : Surf o), S.euler / 2 ∈ traceRange 10 (GapLabelling.Oper.mu o)

/-- Some family has Euler characteristic of odd value under `phi`. -/
def OddSurface : Prop :=
  ∃ (S : Surf GapLabelling.Arith.off) (z : ℤ), GapLabelling.Arith.Holds S.euler z ∧ Odd z

end GapLabelling.Shared
end
end
