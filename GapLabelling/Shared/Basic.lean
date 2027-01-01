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

public import GapLabelling.Defs

@[expose] public section

section
/-!
# Shared definitions

Shared definitions for the counterexample to the gap labelling conjecture.
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory 
open scoped InnerProductSpace

/-! ### The order `𝒪 = ℤ[s, r]`, `s^3 = s + 1`, `r^2 = 2` -/

/-- Elements of `𝒪` in coordinates: index `i + 3j` is the coefficient of `s^i r^j`. -/
abbrev Ord : Type := Fin 6 → ℤ

/-- The lattice `Λ = 𝒪^2`. -/
abbrev Lam : Type := Ord × Ord

/-- Product in `ℤ[s]`. -/
def cmul (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 0 * b 0 + a 1 * b 2 + a 2 * b 1,
    a 0 * b 1 + a 1 * b 0 + a 1 * b 2 + a 2 * b 1 + a 2 * b 2,
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2]

/-- Product in `𝒪`. -/
def omul (x y : Ord) : Ord :=
  let a : Fin 3 → ℤ := ![x 0, x 1, x 2]
  let b : Fin 3 → ℤ := ![x 3, x 4, x 5]
  let c : Fin 3 → ℤ := ![y 0, y 1, y 2]
  let d : Fin 3 → ℤ := ![y 3, y 4, y 5]
  let lo := cmul a c + (2 : ℤ) • cmul b d
  let hi := cmul a d + cmul b c
  ![lo 0, lo 1, lo 2, hi 0, hi 1, hi 2]

/-- The unit of `𝒪`. -/
def oone : Ord := ![1, 0, 0, 0, 0, 0]

/-- The real root of `x^3 - x - 1`. -/
def sR : ℝ := Classical.epsilon fun x : ℝ => x ^ 3 = x + 1

/-- The embedding `𝒪 ⊂ ℝ`. -/
def emb (x : Ord) : ℝ :=
  (x 0 + x 1 * sR + x 2 * sR ^ 2) + Real.sqrt 2 * (x 3 + x 4 * sR + x 5 * sR ^ 2)

/-- `λ : 𝒪 → ℤ`, the coefficient of `r`. -/
def lam (x : Ord) : ℤ := x 3

/-- Determinant on `𝒪^2`. -/
def odet (g h : Lam) : Ord := omul g.1 h.2 - omul g.2 h.1

/-- The form `u_0 = λ ∘ det`. -/
def u0 (g h : Lam) : ℤ := lam (odet g h)

/-! ### The nine families of lines -/

/-- The slopes `t_1, …, t_8`. -/
def slope : Fin 8 → Ord :=
  ![![0, 0, 0, 1, 1, 0], ![1, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 1, 1], ![1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 1], ![1, 0, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 0], ![1, 1, 1, 1, 1, 1]]

/-- `ℓ_i` as a pair of coefficients: `(-t_i, 1)` for `i < 8` and `(1, 0)` for `i = 8`. -/
def nrm (i : Fin 9) : Lam :=
  if h : i.val < 8 then (-slope ⟨i.val, h⟩, oone) else (oone, 0)

/-- `v_i`: `(1, t_i)` for `i < 8` and `(0, 1)` for `i = 8`. -/
def dir (i : Fin 9) : Lam :=
  if h : i.val < 8 then (oone, slope ⟨i.val, h⟩) else (0, oone)

/-- `ℓ_i(g) ∈ 𝒪`. -/
def ell (i : Fin 9) (g : Lam) : Ord := omul (nrm i).1 g.1 + omul (nrm i).2 g.2

/-- `a • v_i`, the general element of the stabilizer `Λ_i`. -/
def stab (i : Fin 9) (a : Ord) : Lam := (omul a (dir i).1, omul a (dir i).2)

/-- The internal plane. -/
abbrev Pl : Type := ℝ × ℝ

/-- `π_⊥ : Λ → ℝ^2`. -/
def proj (g : Lam) : Pl := (emb g.1, emb g.2)

/-- `ℓ_i` on the plane. -/
def ellR (i : Fin 9) (p : Pl) : ℝ := emb (nrm i).1 * p.1 + emb (nrm i).2 * p.2

/-- Offsets `o_1, …, o_9`. -/
abbrev Off : Type := Fin 9 → ℝ

/-- The line `{ℓ_i = o_i + a}` is named by `(i, a)`. -/
abbrev Line : Type := Fin 9 × Ord

/-- Signed position of `p` relative to the line `l`. -/
def side (o : Off) (l : Line) (p : Pl) : ℝ := ellR l.1 p - (o l.1 + emb l.2)

/-- `f` is bounded in support and constant on each cell cut out by finitely many lines.
Points on a line are assigned to its upper side. -/
def IsCut (o : Off) {A : Type} [Zero A] (f : Pl → A) : Prop :=
  (∃ R : ℝ, ∀ p, f p ≠ 0 → |p.1| ≤ R ∧ |p.2| ≤ R) ∧
  ∃ L : Finset Line, ∀ p q : Pl, (∀ l ∈ L, (0 ≤ side o l p ↔ 0 ≤ side o l q)) → f p = f q

/-- `Γ`, the group of integrals of elements of `C_2`. -/
def areaGroup (o : Off) : AddSubgroup ℝ :=
  AddSubgroup.closure {r | ∃ f : Pl → ℤ, IsCut o f ∧ r = ∫ p, (f p : ℝ)}

/-! ### The allowed group -/

/-- Offsets, a group `Δ ⊇ Γ` and `φ : Δ → ℤ` with `φ ∘ ω = N u_0` for an odd `N`.
The first two offsets vanish. -/
def GammaBound : Prop :=
  ∃ (o : Off) (Δ : AddSubgroup ℝ) (φ : Δ →+ ℤ) (N : ℤ),
    o 0 = 0 ∧ o 1 = 0 ∧ Odd N ∧ areaGroup o ≤ Δ ∧
    ∀ g h : Lam, ∃ hm : emb (odet g h) ∈ Δ, φ ⟨_, hm⟩ = N * u0 g h

/-! ### The crossed product of the cut plane by `Λ` -/

/-- Lebesgue measure times counting measure on `ℝ^2 × Λ`. -/
def planeMeasure : Measure (Pl × Lam) := (volume : Measure Pl).prod Measure.count

/-- `L^2(ℝ^2) ⊗ ℓ^2(Λ)`. -/
abbrev PH : Type := Lp ℂ 2 planeMeasure

/-- Bounded operators on `PH`. -/
abbrev POp : Type := PH →L[ℂ] PH

/-- Multiplication by `f`. -/
def IsPMul (f : Pl → ℂ) (T : POp) : Prop :=
  ∀ ξ : PH, (T ξ : Pl × Lam → ℂ) =ᵐ[planeMeasure] fun q => f q.1 * ξ q

/-- Translation by `h`. -/
def IsPTrans (h : Lam) (T : POp) : Prop :=
  ∀ ξ : PH, (T ξ : Pl × Lam → ℂ) =ᵐ[planeMeasure] fun q => ξ (q.1 - proj h, q.2 - h)

/-- `C_0(X_⊥) ⋊ Λ`, realized on `L^2(ℝ^2) ⊗ ℓ^2(Λ)`: the norm closure of the span of the
products of a multiplication by an element of `C_2` and a translation. -/
def planeAlgebra (o : Off) : Set POp :=
  closure (Submodule.span ℂ {T | ∃ (f : Pl → ℤ) (h : Lam) (M U : POp),
    IsCut o f ∧ IsPMul (fun p => (f p : ℂ)) M ∧ IsPTrans h U ∧ T = M * U} : Set POp)

/-- `ξ` is the indicator of the unit square `[m.1, m.1+1) × [m.2, m.2+1)` at `g = 0`. -/
def IsCell (m : ℤ × ℤ) (ξ : PH) : Prop :=
  (ξ : Pl × Lam → ℂ) =ᵐ[planeMeasure] fun q =>
    if q.2 = 0 ∧ (⌊q.1.1⌋, ⌊q.1.2⌋) = m then 1 else 0

/-- The trace of `T` induced by Lebesgue measure exists and equals `r`. -/
def HasPTrace (T : POp) (r : ℝ) : Prop :=
  ∃ ξ : ℤ × ℤ → PH, (∀ m, IsCell m (ξ m)) ∧ HasSum (fun m => (⟪ξ m, T (ξ m)⟫_ℂ).re) r

/-- `r` is the trace of a projection in a matrix algebra over `planeAlgebra o`. -/
def IsPProjTrace (o : Off) (r : ℝ) : Prop :=
  ∃ (k : ℕ) (p : Matrix (Fin k) (Fin k) POp) (t : Fin k → ℝ),
    (∀ i j, p i j ∈ planeAlgebra o) ∧ IsStarProjection p ∧
    (∀ i, HasPTrace (p i i) (t i)) ∧ r = ∑ i, t i

/-! ### The dynamical system with its trace -/

/-- For any offsets there is a free minimal `ℤ^10` action on a Cantor set with invariant
probability measure whose frequency module lies in `Γ`, whose trace range contains the
frequency module and every trace of a projection over `planeAlgebra o`. -/
def SystemExists : Prop :=
  ∀ o : Off,
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction (Lattice 10) X) (_ : ContinuousVAdd (Lattice 10) X)
      (μ : Measure X),
      IsCantorSet X ∧ IsFreeAction 10 X ∧ IsMinimalAction 10 X ∧
      IsProbabilityMeasure μ ∧
      (∀ g : Lattice 10, MeasurePreserving (fun x : X => g +ᵥ x) μ μ) ∧
      frequencyModule μ ≤ areaGroup o ∧ frequencyModule μ ≤ traceRange 10 μ ∧
      AddSubgroup.closure {r | IsPProjTrace o r} ≤ traceRange 10 μ

end GapLabelling.Shared
end
end
