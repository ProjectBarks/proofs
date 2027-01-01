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

public import CubicKernel.Base
public import CubicKernel.Interface

@[expose] public section

/-! # Intermediate statements for the parts of the upper bound -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open Matrix Filter

/-- Cast an integral matrix. -/
def castM (R : Type) [CommRing R] (M : M3 ℤ) : M3 R := M.map (Int.castRingHom R)

/-- Pullback of a form: `gᵀ B g`. -/
def pb {R : Type} [CommRing R] (g B : M3 R) : M3 R := gᵀ * B * g

/-- The value of a quadratic form. -/
def qf {R : Type} [CommRing R] (A : M3 R) (v : Fin 3 → R) : R := v ⬝ᵥ A *ᵥ v

/-- Symmetric of determinant one. -/
def Unimod {R : Type} [CommRing R] (B : M3 R) : Prop := Bᵀ = B ∧ B.det = 1

/-- The two standard forms: the identity and `2xz - y²`. -/
def std (b : Bool) : M3 ℤ := if b then !![0, 0, 1; 0, -1, 0; 1, 0, 0] else 1

/-- Every integral unimodular ternary form is equivalent to a standard one. -/
def Classify : Prop := ∀ A : M3 ℤ, Unimod A → ∃ (b : Bool) (g : SL3 ℤ), pb (g : M3 ℤ) (std b) = A

/-- Reduction modulo `q`. -/
def red (q : ℕ) : SL3 ℤ →* SL3 (ZMod q) := Matrix.SpecialLinearGroup.map (Int.castRingHom _)

/-- The proportion of `Φ` in `SL₃(ℤ/q)`. -/
def dens {q : ℕ} (Φ : Set (SL3 (ZMod q))) : ℝ := Nat.card Φ / Nat.card (SL3 (ZMod q))

/-- A pair of forms with pencil `f` and no common zero, nor common zero of the duals. -/
structure GoodPair (N : ℕ) (P Q : ℤ) (A B : M3 ℤ) : Prop where
  ua : Unimod A
  ub : Unimod B
  pencil : ∀ x : ℤ, (x • A - B).det = cub (fB N P) (fC N P Q) (-1) x
  nozero : ∀ v, qf A v = 0 → qf B v = 0 → v = 0
  nodual : ∀ v, qf A.adjugate v = 0 → qf B.adjugate v = 0 → v = 0

/-- The residues `x` for which `(A₀, xᵀ B₀ x)` satisfies `cond`. -/
def adm {q : ℕ} (cond : M3 (ZMod q) → M3 (ZMod q) → Prop) (A₀ B₀ : M3 ℤ) : Set (SL3 (ZMod q)) :=
  {x | cond (castM _ A₀) (pb (x : M3 (ZMod q)) (castM _ B₀))}

/-- The encoding of the bad members of a family by pairs of forms. -/
structure Encoding {R : Req} (F : Fam R) (C θ : ℝ) where
  q : ℕ
  q_pos : q ≠ 0
  /-- The congruence condition on pairs. -/
  cond : M3 (ZMod q) → M3 (ZMod q) → Prop
  inv : ∀ (g : SL3 (ZMod q)) A B, cond A B → cond (pb (g : M3 (ZMod q)) A) (pb (g : M3 (ZMod q)) B)
  density : ∀ A₀ B₀ : M3 ℤ, Unimod A₀ → Unimod B₀ →
    dens (adm cond A₀ B₀) ≤ C * θ ^ R.Qv.card * F.vol
  cover : ∀ (X : ℝ) (P Q : ℤ), F.Mem P Q → Member R F.N X P Q → ¬ Detected R F.N P Q →
    ∃ A B, GoodPair F.N P Q A B ∧ cond (castM _ A) (castM _ B)

/-- The bad members of every family have an encoding by pairs of forms, with a fixed factor
`θ < 1` per prime. -/
def Encode : Prop :=
  ∃ C θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (R : Req) (F : Fam R), Nonempty (Encoding F C θ)

/-- The reference diagonal `diag(-√X, -3√X, 1/(3X))`. -/
def dref (X : ℝ) : M3 ℝ := diagonal ![-√X, -3 * √X, (3 * √X ^ 2)⁻¹]

/-- Every entry is at most `R` in absolute value. -/
def Bnd (R : ℝ) (M : M3 ℝ) : Prop := ∀ i j, |M i j| ≤ R

/-- `z = p₁ c₁ dref(X) c₂ p₂` with `c₁, c₂` bounded by `R`. -/
def InCell (R X : ℝ) (p₁ p₂ z : M3 ℝ) : Prop :=
  ∃ c₁ c₂ : M3 ℝ, c₁.det = 1 ∧ c₂.det = 1 ∧ Bnd R c₁ ∧ Bnd R c₂ ∧
    z = p₁ * c₁ * dref X * c₂ * p₂

/-- Upper bound for the number of elements of `SL₃(ℤ)` in one cell and in given residue
classes. -/
def KerCount : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q ≠ 0 → ∀ Φ : Set (SL3 (ZMod q)), ∃ δ : ℝ, 0 < δ ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p₁ p₂ : M3 ℝ, p₁.det = 1 → p₂.det = 1 →
      Bnd (X ^ δ) p₁ → Bnd (X ^ δ) p₂ → ∀ S : Finset (SL3 ℤ),
      (∀ γ ∈ S, red q γ ∈ Φ ∧ InCell R X p₁ p₂ (castM ℝ (γ : M3 ℤ))) →
      (S.card : ℝ) ≤ (C * dens Φ + ε) * X ^ 3

/-- The upper bound for bad members from its parts. -/
def BadOf : Prop := Classify → Encode → KerCount → BadBound

end

end CubicKernel.Core.BB
