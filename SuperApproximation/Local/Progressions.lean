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

public import SuperApproximation.Local.Dirs

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open SuperApproximation (gen InSInt)
open Shared (QMat QVec PMat toP IntM IntV LieModel Model pexp plog DvdS moduli ball gens)
open Calculus.LieLat (Gen GenMod brSum adSum Spreads Fam)
open scoped NumberField
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Calculus.Ad.Comp
open Module (finrank)

/-! # Progressions of scalars: the interface to sum-product -/

/-- A difference of two sums of `n₃` products of `n₂` elements. -/
structure SEx (G : Type) (n₂ n₃ : ℕ) where
  u : Fin n₃ → Fin n₂ → G
  w : Fin n₃ → Fin n₂ → G

/-- The product of a list, ending in `e`. -/
def lprod {R : Type*} [Mul R] (e : R) (L : List R) : R := L.foldr (· * ·) e

@[simp] theorem lprod_nil {R : Type*} [Mul R] (e : R) : lprod e [] = e := rfl
@[simp] theorem lprod_cons {R : Type*} [Mul R] (e x : R) (L : List R) :
    lprod e (x :: L) = x * lprod e L := rfl

theorem lprod_comm {R : Type*} [CommMonoid R] (L : List R) : lprod 1 L = L.prod := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [lprod_cons, ih, List.prod_cons]

namespace SEx
variable {G H : Type} {n₂ n₃ : ℕ} (E : SEx G n₂ n₃)

/-- All elements used satisfy `P`. -/
def All (P : G → Prop) : Prop := ∀ i j, P (E.u i j) ∧ P (E.w i j)

theorem All.mono {E : SEx G n₂ n₃} {P Q : G → Prop} (h : E.All P) (hPQ : ∀ g, P g → Q g) :
    E.All Q := fun i j => ⟨hPQ _ (h i j).1, hPQ _ (h i j).2⟩

/-- The value of a sum of products. -/
def sp {R : Type*} [Mul R] [AddCommMonoid R] (e : R) (f : G → R) (a : Fin n₃ → Fin n₂ → G) : R :=
  ∑ i, lprod e (List.ofFn fun j => f (a i j))

/-- The value, with `e` as unit. -/
def ev {R : Type*} [Mul R] [AddCommGroup R] (e : R) (f : G → R) : R := sp e f E.u - sp e f E.w

theorem sp_comm {R : Type*} [CommRing R] (f : G → R) (a : Fin n₃ → Fin n₂ → G) :
    sp 1 f a = ∑ i, ∏ j, f (a i j) := by simp [sp, lprod_comm, List.prod_ofFn]

end SEx

theorem ev_zero {G : Type} {R : Type*} [Ring R] {n₃ : ℕ} (E : SEx G 0 n₃) (e : R) (f : G → R) :
    E.ev e f = 0 := by simp [SEx.ev, SEx.sp]

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

namespace Cfg
variable {M : Model q₀ d Ω}

/-- Scalars attached to group elements on each component. -/
abbrev Sc (X : Cfg M) : Type := ∀ i : X.I, gen Ω → Vc i

variable {X : Cfg M}

/-- Any set of representatives of the classes of `A` modulo `p^(k t)` on `C` has at least
`exp L` elements. -/
def Many (C : Finset X.I) (A : Finset (gen Ω)) (ξ : Sc X) (k : ℕ) (L : ℝ) : Prop :=
  ∀ B ⊆ A, (∀ g ∈ A, ∃ g' ∈ B, ∀ i ∈ C, Dp (dp k i) (ξ i g - ξ i g')) → exp L ≤ #B

/-- A progression of scalars on `C`. -/
structure Prog (A : Finset (gen Ω)) (ξ : Sc X) (n₂ n₃ ng nb : ℕ) (C : Finset X.I) where
  τ : ∀ i : X.I, Vc i
  σ : X.I → ℤ
  β : X.I → ℤ
  E : ℤ → SEx (gen Ω) n₂ n₃
  all : ∀ z, (E z).All (· ∈ A)
  loc : ∀ i ∈ C, (cp i).Loc (τ i)
  σ0 : ∀ i ∈ C, 0 ≤ σ i
  dpσ : ∀ i ∈ C, Dp (σ i) (τ i)
  ndp : ∀ i ∈ C, ¬ Dp (σ i + 1) (τ i)
  gap : ∀ i ∈ C, σ i + dp ng i ≤ β i
  βle : ∀ i ∈ C, β i ≤ dp nb i
  spec : ∀ z, ∀ i ∈ C, Dp (β i) ((E z).ev (cp i).e (ξ i) - z • τ i)

end Cfg

open Cfg

/-- A generator of progressions of gap `ng`. -/
structure ScalGen (M : Model q₀ d Ω) (ng : ℕ) where
  n₂ : Fin M.𝔤.r → ℕ
  n₃ : Fin M.𝔤.r → ℕ
  /-- The depth at which classes are counted. -/
  k : ℕ
  /-- The rate of the number of classes. -/
  δ : ℝ
  /-- The fraction kept. -/
  ρ : ℝ
  /-- The bound on the precision. -/
  nb : ℕ
  /-- The least weight. -/
  L₀ : ℝ
  ρ_pos : 0 < ρ
  δ_nonneg : 0 ≤ δ
  gen : ∀ {X : Cfg M} (f : Fin M.𝔤.r) (C : Finset X.I) (A : Finset (gen Ω)) (ξ : Sc X),
    Thin C → (∀ i ∈ C, (cp i).i = f) → L₀ ≤ wt C →
    (∀ i ∈ C, ∀ g ∈ A, (cp i).Loc (ξ i g) ∧ Dp X.c (ξ i g)) → Many C A ξ k (δ * wt C) →
    ∃ C' ⊆ C, ρ * wt C ≤ wt C' ∧ Nonempty (Prog A ξ (n₂ f) (n₃ f) ng nb C')

end

end Calculus.Ad
