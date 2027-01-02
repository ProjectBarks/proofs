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

/-!
# Shared interface: chains on lists, acyclicity, and the cheap rebuilding theory

Conventions. A chain complex is presented by a set `C` of lists; a list of length `r`
is a cell of dimension `r - 1`, and `[]` carries the augmentation. `Acyc C k` says that
every cycle on lists of length `r < k` bounds, that is, the complex is `(k-2)`-acyclic in
the usual indexing by dimension. `T.Ch Γ w` means that `Γ` is `(w-1)`-cheap (no condition
for `w = 0`).
-/

set_option autoImplicit false

namespace Shared

noncomputable section

/-! ## Chains -/

/-- The simplicial boundary of a list. -/
def bdL {α : Type} : List α → (List α →₀ ℤ)
  | [] => 0
  | a :: l => Finsupp.single l 1 - Finsupp.mapDomain (List.cons a) (bdL l)

/-- The boundary map on chains. -/
def bd (α : Type) : (List α →₀ ℤ) →ₗ[ℤ] (List α →₀ ℤ) :=
  Finsupp.linearCombination ℤ bdL

/-- Chains supported on the lists of length `r` in `C`. -/
def chains {α : Type} (C : Set (List α)) (r : ℕ) : Submodule ℤ (List α →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {l | l ∈ C ∧ l.length = r}

/-- Every cycle supported on lists of length `r < k` in `C` is a boundary in `C`.
`Acyc C 1` says that `C` has a vertex; `Acyc C k` is `(k-2)`-acyclicity. -/
def Acyc {α : Type} (C : Set (List α)) (k : ℕ) : Prop :=
  ∀ r < k, ∀ z ∈ chains C r, bd α z = 0 → ∃ c ∈ chains C (r + 1), bd α c = z

/-- Strictly increasing chains in the subset `P` of a poset. -/
def ordC {α : Type} [PartialOrder α] (P : Set α) : Set (List α) :=
  {l | l.Pairwise (· < ·) ∧ ∀ a ∈ l, a ∈ P}

/-- The pointwise stabilizer of a list. -/
def stabL (Γ : Type) [Group Γ] {α : Type} [MulAction Γ α] (l : List α) : Subgroup Γ :=
  ⨅ a ∈ l, MulAction.stabilizer Γ a

/-- `Γ` acts on the poset `α` by order automorphisms preserving `P`. -/
structure PosetAct (Γ : Type) [Group Γ] {α : Type} [PartialOrder α] [MulAction Γ α]
    (P : Set α) : Prop where
  mono : ∀ (g : Γ) (x y : α), x ≤ y → g • x ≤ g • y
  inv : ∀ (g : Γ) (x : α), x ∈ P → g • x ∈ P

/-- There are finitely many `Γ`-orbits of chains of each length in `P`. -/
def Cocompact (Γ : Type) [Group Γ] {α : Type} [PartialOrder α] [MulAction Γ α]
    (P : Set α) : Prop :=
  ∀ r : ℕ, ∃ R : Finset (List α), ∀ l ∈ ordC P, l.length = r → ∃ g : Γ, l.map (g • ·) ∈ R

/-- Brown's finiteness criterion in filtered form: `Γ` acts on an increasing sequence of
cocompact subposets `P i` with finite stabilizers such that, for all `k i`, some `P j`
kills every cycle of `P i` on lists of length `r < k`. A single acyclic cocompact poset
with finite stabilizers is the case of a constant sequence. The barycentric subdivisions
of the Rips complexes of a proper left-invariant metric on `Γ` are a typical example. -/
def FinModel (Γ : Type) [Group Γ] : Prop :=
  ∃ (α : Type) (_ : PartialOrder α) (_ : MulAction Γ α) (P : ℕ → Set α),
    Monotone P ∧ (∀ i, PosetAct Γ (P i)) ∧ (∀ i, Cocompact Γ (P i)) ∧
    (∀ i, ∀ x ∈ P i, Finite (MulAction.stabilizer Γ x)) ∧
    ∀ k i : ℕ, ∃ j, i ≤ j ∧ ∀ r < k, ∀ z ∈ chains (ordC (P i)) r, bd α z = 0 →
      ∃ c ∈ chains (ordC (P j)) (r + 1), bd α c = z

/-- Brown's criterion for a filtration of the homogeneous bar complex: an increasing
sequence of `Γ`-invariant, face-closed sets `C i` of lists in `Γ`, with finitely many
orbits of lists of each length, such that cycles of `C i` bound in some `C j`. -/
def BarFilt (Γ : Type) [Group Γ] : Prop :=
  ∃ C : ℕ → Set (List Γ), Monotone C ∧ [] ∈ C 0 ∧
    (∀ i, ∀ l ∈ C i, ∀ k < l.length, l.eraseIdx k ∈ C i) ∧
    (∀ i (g : Γ), ∀ l ∈ C i, l.map (g * ·) ∈ C i) ∧
    (∀ i r : ℕ, ∃ R : Finset (List Γ), ∀ l ∈ C i, l.length = r →
      ∃ g : Γ, l.map (g * ·) ∈ R) ∧
    ∀ i r : ℕ, ∃ j, ∀ z ∈ chains (C i) r, bd Γ z = 0 →
      ∃ c ∈ chains (C j) (r + 1), bd Γ c = z

/-! ## The cheap rebuilding theory -/

/-- The interface to the cheap rebuilding theory of Section 2 of `PROOF.md`. `FP Γ`: `Γ` is of type `FP_∞`.
`Ch Γ w`: `w = 0`, or `Γ` is of type `FP_∞` and `(w-1)`-cheap. -/
structure Theory where
  FP : ∀ (Γ : Type) [Group Γ], Prop
  Ch : ∀ (Γ : Type) [Group Γ], ℕ → Prop
  /-- Brown's criterion. -/
  fp_model : ∀ (Γ : Type) [Group Γ], FinModel Γ → FP Γ
  fp_bar : ∀ (Γ : Type) [Group Γ], BarFilt Γ → FP Γ
  /-- Brown's criterion with stabilizers of type `FP_∞`. -/
  fp_act : ∀ (Γ : Type) [Group Γ] (α : Type) [PartialOrder α] [MulAction Γ α] (P : Set α),
    PosetAct Γ P → Cocompact Γ P → (∀ k, Acyc (ordC P) k) →
    (∀ l ∈ ordC P, l ≠ [] → FP (stabL Γ l)) → FP Γ
  fp_finite : ∀ (Γ : Type) [Group Γ] [Finite Γ], FP Γ
  fp_zpowers : ∀ (Γ : Type) [Group Γ] (a : Γ), FP (Subgroup.zpowers a)
  fp_iso : ∀ (Γ Δ : Type) [Group Γ] [Group Δ], Γ ≃* Δ → FP Γ → FP Δ
  /-- `FP_∞` passes to finite index subgroups. -/
  fp_sub : ∀ (Γ : Type) [Group Γ] (H : Subgroup Γ), H.FiniteIndex → FP Γ → FP H
  /-- `FP_∞` passes to finite index overgroups. -/
  fp_over : ∀ (Γ : Type) [Group Γ] (H : Subgroup Γ), H.FiniteIndex → FP H → FP Γ
  /-- `FP_∞` is stable under extensions. -/
  fp_ext : ∀ (Γ : Type) [Group Γ] (N : Subgroup Γ) [N.Normal], FP N → FP (Γ ⧸ N) → FP Γ
  ch_zero : ∀ (Γ : Type) [Group Γ], Ch Γ 0
  ch_mono : ∀ (Γ : Type) [Group Γ] (w w' : ℕ), w' ≤ w → Ch Γ w → Ch Γ w'
  ch_iso : ∀ (Γ Δ : Type) [Group Γ] [Group Δ] (w : ℕ), Γ ≃* Δ → Ch Γ w → Ch Δ w
  /-- Cheapness passes to finite index subgroups. -/
  ch_sub : ∀ (Γ : Type) [Group Γ] (H : Subgroup Γ) (w : ℕ), H.FiniteIndex → Ch Γ w → Ch H w
  /-- Lemma 2.8(1), with Bieri's theorem for the quotient. -/
  ch_normal : ∀ (Γ : Type) [Group Γ] (N : Subgroup Γ) [N.Normal] (w : ℕ),
    FP Γ → Ch N w → Ch Γ w
  /-- Lemma 2.8(2) for an infinite cyclic normal subgroup. -/
  ch_cyclic : ∀ (Γ : Type) [Group Γ] (a : Γ) (w : ℕ),
    FP Γ → ¬ IsOfFinOrder a → (Subgroup.zpowers a).Normal → Ch Γ w
  /-- Proposition 2.6 combined with the continuation of Proposition 4.2. `Γ` acts on the
  poset `P`, acyclic below `a`, and the normal subgroup `N` acts trivially. A chain of
  length `r ∈ [1, a]` (dimension `r - 1`) needs a stabilizer of weight `w + 1 - r`; in
  dimensions `≥ a` the complex is continued by free `ℤ[Γ/N]`-modules, whose stabilizers
  `N` need weight `w - a`. With `a = w` and `N = ⊥` this is Proposition 2.6. -/
  comb : ∀ (Γ : Type) [Group Γ] (α : Type) [PartialOrder α] [MulAction Γ α] (P : Set α)
    (N : Subgroup Γ) [N.Normal] (a w : ℕ),
    FP Γ → PosetAct Γ P → 1 ≤ a → a ≤ w → Acyc (ordC P) a →
    (∀ g ∈ N, ∀ x ∈ P, g • x = x) →
    (∀ l ∈ ordC P, 1 ≤ l.length → l.length ≤ a → Ch (stabL Γ l) (w + 1 - l.length)) →
    Ch N (w - a) → Ch Γ w

end

end Shared
