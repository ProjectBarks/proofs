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

public import GapLabelling.Shared.Mesh
public import GapLabelling.Shared.Datum
public import GapLabelling.Shared.Surf

@[expose] public section

section
/-!
# Interface for the Sobolev spaces on squares

`Fib` serves both as the space `H¹` of one unit square and as the space of `L²` vector
fields on it. `grad` is the gradient, `J` the rotation of vector fields by a right angle,
`tr s` the trace on side `s`, and `hat a`, `hat1 a` multiplication by the bilinear hat
function of corner `a` on functions and on vector fields. `Exact P` collects what is needed
about the complex `H¹(P) → L²(P) → H₀¹(P)*` on a finite set `P` of squares.
-/

noncomputable section

namespace GapLabelling.Shared

open GapLabelling.Oper
open scoped InnerProductSpace

/-- The Hilbert space attached to one square. -/
abbrev Fib : Type := HSum ℕ ℂ

/-- Operators on `Fib`. -/
abbrev FOp : Type := Fib →L[ℂ] Fib

/-- The operator commutes with complex conjugation. -/
def IsRe (T : FOp) : Prop := (kConj ℕ).op T = T

/-- Spaces and operators on one square. -/
structure Sq where
  grad : FOp
  J : FOp
  /-- Trace on side `s`, read in the direction of increasing parameter. -/
  tr : Fin 4 → FOp
  /-- The constant function `1`. -/
  one : Fib
  /-- Multiplication of functions by the hat function of corner `a`. -/
  hat : Fin 4 → FOp
  /-- Multiplication of vector fields by the hat function of corner `a`. -/
  hat1 : Fin 4 → FOp
  /-- Action on traces of a hat at the initial corner of the side. -/
  tlo : FOp
  /-- Action on traces of a hat at the final corner of the side. -/
  thi : FOp

/-- An adjacency: the square and side glued to each side of each square. -/
abbrev Nbr (C : Type) : Type := C → Fin 4 → C × Fin 4

namespace Sq

variable (M : Sq) {C : Type} (nb : Nbr C) (P : Finset C)

/-- `∑ ⟪∇ g, J w⟫` over the squares of `P`; for `w = ∇ f` this is `∫ df ∧ dg`. -/
def wedge (w g : C → Fib) : ℂ := ∑ c ∈ P, ⟪M.grad (g c), M.J (w c)⟫_ℂ

/-- Families with matching traces inside `P`. -/
def Conf (f : C → Fib) : Prop :=
  ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → M.tr s (f c) = M.tr (nb c s).2 (f (nb c s).1)

/-- Families with matching traces inside `P` and zero trace on its boundary. -/
def Conf0 (f : C → Fib) : Prop :=
  M.Conf nb P f ∧ ∀ c ∈ P, ∀ s, (nb c s).1 ∉ P → M.tr s (f c) = 0

/-- The de Rham complex of `P` is a complex and contracts onto the constants. -/
structure Exact : Prop where
  green : ∀ f g, M.Conf nb P f → M.Conf0 nb P g → M.wedge P (fun c => M.grad (f c)) g = 0
  const : ∀ f, M.Conf nb P f → (∀ c ∈ P, M.grad (f c) = 0) →
    ∃ z : ℂ, ∀ c ∈ P, f c = z • M.one
  poinc : ∀ w : C → Fib, (∀ g, M.Conf0 nb P g → M.wedge P w g = 0) →
    ∃ f, M.Conf nb P f ∧ ∀ c ∈ P, M.grad (f c) = w c
  dirich : ∃ K : ℝ, ∀ g, M.Conf0 nb P g →
    ∑ c ∈ P, ‖g c‖ ^ 2 ≤ K * ∑ c ∈ P, ‖M.grad (g c)‖ ^ 2

end Sq

/-- Laws on one square. -/
structure Sq.Valid (M : Sq) : Prop where
  real : IsRe M.grad ∧ IsRe M.J ∧ (∀ s, IsRe (M.tr s)) ∧ ∀ a, IsRe (M.hat a)
  J_sq : M.J * M.J = -1
  J_star : star M.J = -M.J
  one_ne : M.one ≠ 0
  grad_one : M.grad M.one = 0
  tr_one : ∀ s t, M.tr s M.one = M.tr t M.one
  hat_sum : ∑ a, M.hat a = 1
  hat1_sum : ∑ a, M.hat1 a = 1
  tr_lo : ∀ s f, M.tr s (M.hat (sideLo s) f) = M.tlo (M.tr s f)
  tr_hi : ∀ s f, M.tr s (M.hat (sideHi s) f) = M.thi (M.tr s f)
  tr_off : ∀ s a f, a ≠ sideLo s → a ≠ sideHi s → M.tr s (M.hat a f) = 0

/-- A complete model. -/
structure Model : Type where
  sq : Sq
  valid : sq.Valid
  exact : ∀ (D : Type) (R : RSys D) (k : Kind) (d : D) (P : Finset (Cell D)),
    (∀ c, c ∈ P ↔ R.Mem k d c) → sq.Exact R.nbr P

/-- The Sobolev model on squares exists. -/
def ModelExists : Prop := Nonempty Model

/-! ### Local operators on a patch -/

/-- A block matrix indexed by squares; `B x y` leads from `y` to `x`. -/
abbrev Blk (C : Type) : Type := C → C → FOp

/-- Action of a block matrix on families over `P`. -/
def Blk.ap {C : Type} (P : Finset C) (B : Blk C) (f : C → Fib) (x : C) : Fib :=
  ∑ y ∈ P, B x y (f y)

/-- `φ` identifies the patch `P` under `nb` with the patch `P'` under `nb'`. -/
structure PatchIso {C C' : Type} (nb : Nbr C) (P : Finset C) (nb' : Nbr C') (P' : Finset C')
    (φ : C → C') : Prop where
  inj : Set.InjOn φ P
  surj : ∀ x ∈ P', ∃ c ∈ P, φ c = x
  maps : ∀ c ∈ P, φ c ∈ P'
  mem : ∀ c ∈ P, ∀ s, (nb' (φ c) s).1 ∈ P' ↔ (nb c s).1 ∈ P
  comm : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → nb' (φ c) s = (φ (nb c s).1, (nb c s).2)

/-- Operators on one patch for the complex `range p → (all families) → range r` with
`d₀ f = ∇ (p f)` and `d₁ w = r (∇* J w)`. -/
structure LocOps (C : Type) where
  /-- Orthogonal projection onto `Conf`. -/
  p : Blk C
  /-- Orthogonal projection onto `Conf0`. -/
  r : Blk C
  /-- The functional `f ↦ ∑ y ∈ P, avg y (f y)`, inverting the inclusion of constants. -/
  avg : C → Fib →L[ℂ] ℂ
  /-- Homotopy from degree `1` to degree `0`. -/
  h0 : Blk C
  /-- Homotopy from degree `2` to degree `1`. -/
  h1 : Blk C

/-- `d₁ w = r (∇* J w)`. -/
def LocOps.d1 {C : Type} (M : Sq) (P : Finset C) (L : LocOps C) (w : C → Fib) : C → Fib :=
  L.r.ap P fun c => ContinuousLinearMap.adjoint M.grad (M.J (w c))

/-- Laws of the local operators. Equalities of families are on `P`. -/
structure LocOps.Valid {C : Type} (M : Sq) (nb : Nbr C) (P : Finset C) (L : LocOps C) :
    Prop where
  supp : ∀ x y, x ∉ P ∨ y ∉ P → L.p x y = 0 ∧ L.r x y = 0 ∧ L.h0 x y = 0 ∧ L.h1 x y = 0
  avg_supp : ∀ y, y ∉ P → L.avg y = 0
  p_star : ∀ x y, star (L.p x y) = L.p y x
  r_star : ∀ x y, star (L.r x y) = L.r y x
  p_real : ∀ x y, IsRe (L.p x y)
  p_mem : ∀ f, M.Conf nb P (L.p.ap P f)
  p_fix : ∀ f, M.Conf nb P f → ∀ x ∈ P, L.p.ap P f x = f x
  r_mem : ∀ f, M.Conf0 nb P (L.r.ap P f)
  r_fix : ∀ f, M.Conf0 nb P f → ∀ x ∈ P, L.r.ap P f x = f x
  avg_one : ∑ y ∈ P, L.avg y M.one = 1
  avg_p : ∀ f, ∑ y ∈ P, L.avg y (L.p.ap P f y) = ∑ y ∈ P, L.avg y (f y)
  h0_mem : ∀ w, M.Conf nb P (L.h0.ap P w)
  h1_r : ∀ g, ∀ x ∈ P, L.h1.ap P (L.r.ap P g) x = L.h1.ap P g x
  col0 : ∀ f, M.Conf nb P f → ∀ x ∈ P,
    (∑ y ∈ P, L.avg y (f y)) • M.one + L.h0.ap P (fun c => M.grad (f c)) x = f x
  col1 : ∀ w, ∀ x ∈ P, M.grad (L.h0.ap P w x) + L.h1.ap P (L.d1 M P w) x = w x
  col2 : ∀ g, M.Conf0 nb P g → ∀ x ∈ P, L.d1 M P (L.h1.ap P g) x = g x

/-- A choice of local operators for all patches, natural under isomorphisms of patches. -/
structure LocFam (M : Sq) where
  ops : ∀ {C : Type}, Nbr C → Finset C → LocOps C
  valid : ∀ {C : Type} (nb : Nbr C) (P : Finset C), P.Nonempty → M.Exact nb P →
    (ops nb P).Valid M nb P
  iso : ∀ {C C' : Type} (nb : Nbr C) (P : Finset C) (nb' : Nbr C') (P' : Finset C')
    (φ : C → C'), PatchIso nb P nb' P' φ → ∀ x ∈ P, ∀ y ∈ P,
      (ops nb' P').p (φ x) (φ y) = (ops nb P).p x y ∧
      (ops nb' P').r (φ x) (φ y) = (ops nb P).r x y ∧
      (ops nb' P').h0 (φ x) (φ y) = (ops nb P).h0 x y ∧
      (ops nb' P').h1 (φ x) (φ y) = (ops nb P).h1 x y ∧
      (ops nb' P').avg (φ y) = (ops nb P).avg y

/-- Canonical local operators exist for every valid square model. -/
def LocFamExists : Prop := ∀ M : Sq, M.Valid → Nonempty (LocFam M)

/-- From a model, every surface family yields a valid datum with the same Euler
characteristic. -/
def DatumExists : Prop :=
  ∀ M : Model, LocFam M.sq → ∀ (o : Off) (S : Surf o), ∃ (τ : Type) (_ : Fintype τ) (X : Datum o τ ℕ),
    X.Valid ∧ X.euler = S.euler

end GapLabelling.Shared
end
end
