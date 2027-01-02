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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Separated families in the adelic points of an anisotropic torus

Let `L/k` be a Galois extension of number fields with group `Γ`, acting on `Fin m` by `π`,
and let `K` be an integer matrix whose kernel `Y ⊆ ℤ^m` is stable under `Γ` and has no
nonzero `Γ`-fixed vector. `Y` is the cocharacter lattice of an anisotropic `k`-torus `T`
split by `L`. A point of `T(k)` is a `Γ`-equivariant family `x : Fin m → Lˣ` killed by `K`.
In the application `Fin m` indexes the roots, `x i` is the value of the `i`-th root and `K`
records the relations among the roots, so that `Y` is the coweight lattice.

A second `Γ`-lattice `W = ℤ^q`, an integer `e > 0` and a matrix `Φ`, equivariant on `Y`
modulo `e`, cut out the sublattice `Y₁ = {y ∈ Y | e ∣ Φ y}`. Thus `Y/Y₁` embeds
equivariantly in `W/eW`. In the application `Y₁` is the coroot lattice.

`TorusC` asserts that there are many pairs `(δ, u)`, where `δ` is a `Y₁`-valued divisor
supported on primes of `L` completely split over `k` and outside a given finite set `B`,
and `u` is a vector of logarithms at the complex embeddings, such that no point of `T(k)`
carries one pair to within distance `s` of another. Their number is at least
`|disc k|^((r - q)/2 - ε)` up to the stated losses, `r` being the rank of `Y`.

Equivariance of `δ` and `u` is expressed through points of `T(k)`: some positive multiple
of `δ` is the divisor of a point, and `u` lies in the real span of the logarithms of points.
-/

set_option autoImplicit false

namespace Shared

open NumberField IsDedekindDomain Module Matrix

noncomputable section

namespace Torus

/-- The data presenting a torus split by `L` together with a finite index sublattice of its
cocharacters. -/
structure Datum (k L : Type) [Field k] [Field L] [Algebra k L] where
  /-- Number of coordinates. -/
  m : ℕ
  /-- The permutation action of the Galois group on the coordinates. -/
  π : (L ≃ₐ[k] L) →* Equiv.Perm (Fin m)
  /-- The relations; the cocharacter lattice `Y` is the kernel of `K`. -/
  K : Matrix (Fin m) (Fin m) ℤ
  /-- Rank of the auxiliary lattice `W = ℤ^q`. -/
  q : ℕ
  /-- The action of the Galois group on `W`. -/
  σ : (L ≃ₐ[k] L) →* Matrix (Fin q) (Fin q) ℤ
  /-- The modulus. -/
  e : ℕ
  /-- Induces the embedding `Y/Y₁ → W/eW`. -/
  Φ : Matrix (Fin q) (Fin m) ℤ

/-- The order of `x` at the prime `w`. -/
def ord {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (x : L) : ℤ :=
  -WithZero.log (w.valuation L x)

/-- The prime `w` of `L` has trivial decomposition group over `k`. -/
def Split (k : Type) {L : Type} [Field k] [Field L] [NumberField L] [Algebra k L]
    (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ g : L ≃ₐ[k] L, g ≠ 1 → ∃ a : 𝓞 L, a ∈ w.asIdeal ∧ g • a ∉ w.asIdeal

/-- A divisor with values in `ℤ^m`. -/
abbrev Div (L : Type) [Field L] [NumberField L] (m : ℕ) : Type :=
  HeightOneSpectrum (𝓞 L) → Fin m → ℤ

/-- A vector of logarithms. -/
abbrev LogVec (L : Type) [Field L] (m : ℕ) : Type := (L →+* ℂ) → Fin m → ℝ

/-- The divisor of a family of elements of `L`. -/
def divOf {L : Type} [Field L] [NumberField L] {m : ℕ} (x : Fin m → Lˣ) : Div L m :=
  fun w i => ord w (x i)

/-- The logarithms of a family of elements of `L`. -/
def logOf {L : Type} [Field L] {m : ℕ} (x : Fin m → Lˣ) : LogVec L m :=
  fun τ i => Real.log ‖τ (x i)‖

namespace Datum

variable {k L : Type} [Field k] [Field L] [NumberField L] [Algebra k L] (T : Datum k L)

/-- The action of `g` on `ℤ^m`: `(T.act g y) (T.π g i) = y i`. -/
def act (g : L ≃ₐ[k] L) (y : Fin T.m → ℤ) : Fin T.m → ℤ := fun i => y ((T.π g).symm i)

/-- `y` lies in the cocharacter lattice `Y`. -/
def Mem (y : Fin T.m → ℤ) : Prop := T.K *ᵥ y = 0

/-- The rank of `Y`. -/
def rank : ℕ := finrank ℤ (LinearMap.ker T.K.mulVecLin)

/-- `y` lies in the sublattice `Y₁`. -/
def Mem₁ (y : Fin T.m → ℤ) : Prop := T.Mem y ∧ ∀ j, (T.e : ℤ) ∣ (T.Φ *ᵥ y) j

/-- `x` is a `k`-point of the torus. -/
def IsPt (x : Fin T.m → Lˣ) : Prop :=
  (∀ (g : L ≃ₐ[k] L) (i : Fin T.m), (x (T.π g i) : L) = g (x i)) ∧
    ∀ i, ∏ j, x j ^ T.K i j = 1

/-- The hypotheses on the datum, with all sizes bounded by `n`. -/
structure Valid (n : ℕ) : Prop where
  deg_le : finrank k L ≤ n
  m_le : T.m ≤ n
  q_le : T.q ≤ n
  e_pos : 0 < T.e
  e_le : T.e ≤ n
  stable : ∀ g y, T.Mem y → T.Mem (T.act g y)
  aniso : ∀ y, T.Mem y → (∀ g, T.act g y = y) → y = 0
  equivar : ∀ g y, T.Mem y → ∀ j, (T.e : ℤ) ∣ (T.Φ *ᵥ T.act g y - T.σ g *ᵥ (T.Φ *ᵥ y)) j
  /-- Points have nontrivial absolute values at no more than `n` embeddings. -/
  few : ∃ E : Finset (L →+* ℂ), E.card ≤ n ∧
    ∀ x, T.IsPt x → ∀ τ ∉ E, ∀ i, ‖τ (x i)‖ = 1

/-- An admissible divisor: `Y₁`-valued, supported on completely split primes of absolute
degree one outside `B`,
and equivariant in the sense that a positive multiple is principal. -/
def DivOK (B : Finset (HeightOneSpectrum (𝓞 L))) (δ : Div L T.m) : Prop :=
  (∀ w, T.Mem₁ (δ w)) ∧ (∀ w, δ w ≠ 0 → w ∉ B ∧ Split k w ∧ (Ideal.absNorm w.asIdeal).Prime) ∧
    ∃ (j : ℕ) (x : Fin T.m → Lˣ), 0 < j ∧ T.IsPt x ∧ divOf x = j • δ

/-- The real span of the logarithms of points. -/
def logSpace : Submodule ℝ (LogVec L T.m) :=
  Submodule.span ℝ {u | ∃ x, T.IsPt x ∧ u = logOf x}

/-- Some point carries `(δ', u')` to within `s` of `(δ, u)`. -/
def Near (s : ℝ) (δ : Div L T.m) (u : LogVec L T.m) (δ' : Div L T.m) (u' : LogVec L T.m) :
    Prop :=
  ∃ x, T.IsPt x ∧ divOf x = δ - δ' ∧ ∀ τ i, |u τ i - u' τ i - logOf x τ i| ≤ s

end Datum

end Torus

open Torus in
/-- **Torus count.** For every valid datum, every finite set `B` of excluded primes and
every separation `s ≥ 0` there are `N` admissible pairs, no two of them near, with
`N (1+s)^c ≥ exp (-C [k:ℚ]) ρ^(-C) |disc k|^((r-q)/2-ε)`, where
`ρ = |disc L| / |disc k|^[L:k]` is the norm of the relative discriminant. -/
def TorusC : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧
    ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
      [IsGalois k L] (T : Datum k L), T.Valid n →
      ∀ (B : Finset (HeightOneSpectrum (𝓞 L))) (s : ℝ), 0 ≤ s →
        ∃ (N : ℕ) (δ : Fin N → Div L T.m) (u : Fin N → LogVec L T.m),
          (∀ a, T.DivOK B (δ a) ∧ u a ∈ T.logSpace) ∧
          (∀ a b, a ≠ b → ¬ T.Near s (δ a) (u a) (δ b) (u b)) ∧
          Real.exp (-C * finrank ℚ k) *
              (|(discr L : ℝ)| / |(discr k : ℝ)| ^ finrank k L) ^ (-C) *
              |(discr k : ℝ)| ^ (((T.rank : ℝ) - T.q) / 2 - ε) ≤ N * (1 + s) ^ c

end

end Shared
