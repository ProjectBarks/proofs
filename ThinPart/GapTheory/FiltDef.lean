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

public import ThinPart.LevelTheory.Shell
public import ThinPart.GapTheory.LiftCg
public import ThinPart.Shared.Exp.Open

@[expose] public section

set_option linter.all false

/-!
# Interface for the matrix constructor of the filtration of a cover

`Cov r L n R` describes a cover `X` of `dl r` by block diagonal matrices of determinant one
over a finite extension `L / k`, acting by conjugation on the image of a representation `τ`
of the Lie algebra, together with a polynomial homomorphism `φ` into `coverGroup P.ρ`.

The modulus `b` controls the denominators of the matrices everywhere. The comparisons between
`lieLat r` and the standard lattice through `τ` (`Model`) are required only at primes off `b`.

`FiltC N R d` is the statement proved in `ThinPart.GapTheory.CoreFilt`: constants depending only on
bounds for `n`, `R` and `[L : k]` such that every `Cov` yields the fields `F`, `mem_Γ`,
`bad_le`, `good_le` and `lift` of `LevelTheory.Sh.Shell`, collected in `Out`.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Flt

open Matrix Finset Real NumberField ThinPart Shared
open Shared.Tor (Pm Dm Cg upv)
open Shared.Exp (und)
open GapTheory.Lat (lieLat)
open GapTheory.Lift (BD bk Loc)
open LieArith (intMat Acts)
open LevelTheory (logN)
open LevelTheory.Sh
open scoped Classical

noncomputable section

section Model

variable {k : Type} [Field k] [NumberField k] (L : Type) [Field L] [NumberField L] [Algebra k L]
  {D n R : ℕ}

/-- The `𝓞 L`-span of a lattice over `k`. -/
def extL (M : Submodule (𝓞 k) (Vec D k)) : Submodule (𝓞 L) (Vec D L) :=
  Submodule.span (𝓞 L) (upv L '' (M : Set (Vec D k)))

/-- The images of the vectors of `M`. -/
def gens (M : Submodule (𝓞 k) (Vec D k)) (τ : Vec D L →ₗ[L] Mat n L) : Set (Mat n L) :=
  (fun y => τ (upv L y)) '' (M : Set (Vec D k))

variable {L}

/-- The prime `w` of `L` does not lie over a divisor of `b`. -/
def Off (b : 𝓞 k) (w : Pm L) : Prop := b ∉ (und k w).asIdeal

/-- Compatibility of `τ` with the lattice `M` and the standard lattice at primes off `b`. -/
structure Model (M : Submodule (𝓞 k) (Vec D k)) (blk : Fin n → Fin R)
    (τ : Vec D L →ₗ[L] Mat n L) (b : 𝓞 k) : Prop where
  /-- `τ` generates all block diagonal matrices over `L`. -/
  genL : ∀ p q, blk p = blk q → Matrix.single p q (1 : L) ∈ Algebra.adjoin L (Set.range τ)
  /-- Off `b`, `τ` maps `M` to integral matrices. -/
  int : ∀ w, Off b w → ∀ y ∈ M, Dm w 0 (τ (upv L y))
  /-- Off `b`, `M` is recovered from its image. -/
  back : ∀ w, Off b w → ∀ z : Vec D L, Dm w 0 (τ z) → Loc w (extL L M) z
  /-- Off `b`, `τ M` generates the integral block diagonal matrices. -/
  gen : ∀ w, Off b w → ∀ p q, blk p = blk q → ∃ d : 𝓞 L, d ∉ w.asIdeal ∧
    (d : L) • Matrix.single p q (1 : L) ∈ Algebra.adjoin (𝓞 L) (gens L M τ)

end Model

variable {A : Amb} {P : Arith A}

/-- A cover in matrix form. -/
structure Cov (r : Rat P) (L : Type) [Field L] [NumberField L] [Algebra P.k L] (n R : ℕ) where
  X : Type
  [grp : Group X]
  rep : X →* (Mat P.D P.k)ˣ
  mem : ∀ x, rep x ∈ dl r
  /-- The matrices of the cover. -/
  u : X →* (Mat n L)ˣ
  blk : Fin n → Fin R
  bd : ∀ x, BD blk (u x : Mat n L)
  det1 : ∀ x i, (bk blk i (u x : Mat n L)).det = 1
  τ : Vec P.D L →ₗ[L] Mat n L
  act : ∀ x y, (u x : Mat n L) * τ y =
    τ ((rep x : Mat P.D P.k).map (algebraMap P.k L) *ᵥ y) * u x
  /-- The modulus. -/
  b : 𝓞 P.k
  b_ne : b ≠ 0
  int_u : ∀ x, algebraMap P.k L b • (u x : Mat n L) ∈ intMat L n
  model : Model (lieLat r) blk τ b
  /-- The transfer to `coverGroup P.ρ`. -/
  φ : X →* GL (Fin P.m) (AlgebraicClosure P.k)
  cov : ∀ x, φ x ∈ coverGroup P.ρ
  acts : ∀ x, Acts P.ρ (φ x) ((rep x : Mat P.D P.k).map (algebraMap P.k _))
  rat : ∀ x, ∃ h : Mat P.m P.k, (φ x : Mat P.m (AlgebraicClosure P.k)) = h.map (algebraMap P.k _)
  emb : L →ₐ[P.k] AlgebraicClosure P.k
  /-- The entries of `φ x` are fixed polynomials in the entries of `u x`. -/
  poly : ∃ q : Matrix (Fin P.m) (Fin P.m) (MvPolynomial (Fin n × Fin n) (AlgebraicClosure P.k)),
    ∀ x, (φ x : Mat P.m (AlgebraicClosure P.k)) =
      q.map fun q => MvPolynomial.eval (fun p => emb ((u x : Mat n L) p.1 p.2)) q
  e0 : ℕ
  lift0 : ∀ g ∈ dl r, g ^ e0 ∈ rep.range

attribute [instance] Cov.grp

variable {r : Rat P} {L : Type} [Field L] [NumberField L] [Algebra P.k L] {n R : ℕ}

/-- The fields of `Shell` built from matrices. -/
structure Out (C : Cov r L n R) (e p₀ : ℕ) (a : 𝓞 P.k) (E : ℝ) where
  F : Filt (cgL r C.rep C.mem)
  mem_Γ : ∀ x, (∀ v ∈ F.S, x ∈ F.K v (F.m v)) → InΓ r (C.rep x)
  bad_le : ∑ v ∈ F.S.filter (¬ Good a p₀ ·), log (F.idx v) ≤ E
  good_le : ∀ v ∈ F.S, Good a p₀ v → F.idx v ≤ e
  lift : ∀ v ∈ F.S, Good a p₀ v → ∃ (T : Finset (Plc P.k)) (n : ℕ), v ∉ T ∧
    ∀ g ∈ dl r, r.DeepOff (lieLat r) T n g →
      ∃ x, (∀ w ∈ F.S, w ≠ v → x ∈ F.dp w) ∧ C.rep x = g ^ e
  /-- At good primes the shallow subgroup is cut out by `u x ≡ 1` in the standard basis. -/
  good_iff : ∀ v, Good a p₀ v → ∀ x,
    x ∈ F.K v (F.s v) ↔ ∀ w : Pm L, und P.k w = v → Cg w 1 (C.u x)

/-- The size of the data controlling the cost of bad primes. -/
def size (a b : 𝓞 P.k) (p₀ : ℕ) : ℝ :=
  logN a + logN b + P.deg * (1 + log p₀.factorial) + log P.dsc

/-- **Matrix constructor of the filtration.** -/
def FiltC (N R₀ d : ℕ) : Prop :=
  ∃ (f p₁ : ℕ) (c : ℝ), 0 < f ∧ 0 ≤ c ∧
    ∀ (A : Amb) (P : Arith A) (r : Rat P) (L : Type) [Field L] [NumberField L] [Algebra P.k L]
      (n R : ℕ) (C : Cov r L n R) (e p₀ : ℕ) (a : 𝓞 P.k) (E : ℝ),
      n ≤ N → R ≤ R₀ → Module.finrank P.k L ≤ d → 0 < e → C.e0 * f ∣ e → p₁ ≤ p₀ → a ≠ 0 →
      (∀ v : Plc P.k, a ∉ v.asIdeal → C.b ∉ v.asIdeal) → c * size a C.b p₀ ≤ E →
      Nonempty (Out C e p₀ a E)

end

end GapTheory.Flt
