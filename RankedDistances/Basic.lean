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

/-!
# Orders on the cells of a matrix

An order on pairs `(i, j)` is recorded by a real matrix with different entries. This module defines
when two matrices have the same order, when an order is realizable by distances, and the linear
condition `G2` (property G in `PROOF.md`) used for matrices of size at least `4`.
-/

@[expose] public section

namespace RankedDistances.Proof

open Finset

/-- `M` and `N` put the cells in the same order. -/
def SameOrd {ι κ : Type*} (M N : ι → κ → ℝ) : Prop := ∀ i j k l, M i j < M k l ↔ N i j < N k l

/-- All entries are different. -/
def Inj {ι κ : Type*} (M : ι → κ → ℝ) : Prop := Function.Injective fun x : ι × κ => M x.1 x.2

/-- The transpose of `M`. -/
def tr {ι κ : Type*} (M : ι → κ → ℝ) : κ → ι → ℝ := fun j i => M i j

/-- The order of `M` is the order of the distances of two families of points in dimension `d`. -/
def Realizable {ι κ : Type*} (d : ℕ) (M : ι → κ → ℝ) : Prop :=
  ∃ (p : ι → EuclideanSpace ℝ (Fin d)) (q : κ → EuclideanSpace ℝ (Fin d)),
    ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ M i j < M k l

/-- Property G of the written proof: some `l` has sum zero, no zero entry, at least two positive and at least two
negative entries, and `l · (column j)` depends only on the part `w j` of the column. -/
def G2 {ι κ : Type*} [Fintype ι] (M : ι → κ → ℝ) : Prop :=
  ∃ (l : ι → ℝ) (w : κ → Bool) (c : Bool → ℝ), ∑ i, l i = 0 ∧ (∀ i, l i ≠ 0) ∧
    (∃ i i', i ≠ i' ∧ 0 < l i ∧ 0 < l i') ∧ (∃ i i', i ≠ i' ∧ l i < 0 ∧ l i' < 0) ∧ ∀ j, ∑ i, l i * M i j = c (w j)

/-- Some matrix in the order of `M`, or its transpose, satisfies `G2`. -/
def Good {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ι → κ → ℝ) : Prop := ∃ N, SameOrd M N ∧ (G2 N ∨ G2 (tr N))

end RankedDistances.Proof
