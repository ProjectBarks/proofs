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

public import GapLabelling.Oper.Transfer

@[expose] public section

section
/-!
# Kernel data computing half an Euler characteristic

A `Datum o τ κ` consists of kernels over the cut plane. Every space below is the range of an
idempotent kernel and is to be read as a separate copy, so ranges of different idempotents may
overlap inside the common ambient space.

* The de Rham complex `q → w → star q` with differentials `a` and `star a * j`.
* A Čech double complex `s i l` (level `i`, degree `l`) with de Rham differentials `d i l`,
  Čech differentials `r l : k l → s 0 l`, `e i l : s i l → s (i+1) l`, and contracting
  homotopies `hr`, `he` of each augmented row.
* A finite complex `c i` with differentials `b i`, included by `inc i` into `s i 0`, and
  contractions `pr`, `h` of each column onto it.
-/

noncomputable section

namespace GapLabelling.Shared

open GapLabelling.Oper

variable {o : Off} {τ κ : Type} [Fintype τ]

/-- `m` maps the range of `p` into the range of `q`. -/
def Maps (p q m : Ker o τ (HSum κ ℂ)) : Prop := m * p = m ∧ q * m = m

/-- The trace of a kernel with values in the coordinates `F`. -/
def ktr (F : Finset κ) (m : Ker o τ (HSum κ ℂ)) : ℝ :=
  ∑ t, ∑ i ∈ F, (∫ p, m.dco t i p).re

/-- Kernel data for the halved index. -/
structure Datum (o : Off) (τ κ : Type) [Fintype τ] where
  /-- Idempotent onto functions. -/
  q : Ker o τ (HSum κ ℂ)
  /-- Orthogonal projection onto one-forms. -/
  w : Ker o τ (HSum κ ℂ)
  /-- Gradient. -/
  a : Ker o τ (HSum κ ℂ)
  /-- Complex structure on one-forms. -/
  j : Ker o τ (HSum κ ℂ)
  /-- Spaces of the double complex, `s i l`. -/
  s : Fin 3 → Fin 3 → Ker o τ (HSum κ ℂ)
  /-- `s i l → s i (l+1)`. -/
  d : Fin 3 → Fin 2 → Ker o τ (HSum κ ℂ)
  /-- Restriction from the de Rham complex to level `0`. -/
  r : Fin 3 → Ker o τ (HSum κ ℂ)
  /-- `s i l → s (i+1) l`. -/
  e : Fin 2 → Fin 3 → Ker o τ (HSum κ ℂ)
  /-- Homotopy `s 0 l → k l`. -/
  hr : Fin 3 → Ker o τ (HSum κ ℂ)
  /-- Homotopy `s (i+1) l → s i l`. -/
  he : Fin 2 → Fin 3 → Ker o τ (HSum κ ℂ)
  /-- Spaces of the finite complex. -/
  c : Fin 3 → Ker o τ (HSum κ ℂ)
  /-- `c i → c (i+1)`. -/
  b : Fin 2 → Ker o τ (HSum κ ℂ)
  /-- `c i → s i 0`. -/
  inc : Fin 3 → Ker o τ (HSum κ ℂ)
  /-- `s i 0 → c i`. -/
  pr : Fin 3 → Ker o τ (HSum κ ℂ)
  /-- Homotopy `s i (l+1) → s i l`. -/
  h : Fin 3 → Fin 2 → Ker o τ (HSum κ ℂ)
  /-- Coordinates carrying the finite complex. -/
  F : Finset κ

namespace Datum

variable (X : Datum o τ κ)

/-- Spaces of the de Rham complex. -/
def k : Fin 3 → Ker o τ (HSum κ ℂ) := ![X.q, X.w, star X.q]

/-- Differentials of the de Rham complex. -/
def dk : Fin 2 → Ker o τ (HSum κ ℂ) := ![X.a, star X.a * X.j]

/-- Euler characteristic of the finite complex. -/
def euler : ℝ := ktr X.F (X.c 0) - ktr X.F (X.c 1) + ktr X.F (X.c 2)

/-- All laws of a datum. -/
structure Valid : Prop where
  q_idem : X.q * X.q = X.q
  w_idem : X.w * X.w = X.w
  w_star : star X.w = X.w
  a_maps : Maps X.q X.w X.a
  j_maps : Maps X.w X.w X.j
  j_sq : X.j * X.j = -X.w
  j_star : star X.j = -X.j
  green : star X.a * X.j * X.a = 0
  real : X.q.IsReal ∧ X.w.IsReal ∧ X.a.IsReal ∧ X.j.IsReal
  s_idem : ∀ i l, X.s i l * X.s i l = X.s i l
  c_idem : ∀ i, X.c i * X.c i = X.c i
  c_fin : ∀ i, (X.c i).RangeIn X.F
  d_maps : ∀ i l, Maps (X.s i l.castSucc) (X.s i l.succ) (X.d i l)
  r_maps : ∀ l, Maps (X.k l) (X.s 0 l) (X.r l)
  e_maps : ∀ i l, Maps (X.s i.castSucc l) (X.s i.succ l) (X.e i l)
  hr_maps : ∀ l, Maps (X.s 0 l) (X.k l) (X.hr l)
  he_maps : ∀ i l, Maps (X.s i.succ l) (X.s i.castSucc l) (X.he i l)
  b_maps : ∀ i, Maps (X.c i.castSucc) (X.c i.succ) (X.b i)
  inc_maps : ∀ i, Maps (X.c i) (X.s i 0) (X.inc i)
  pr_maps : ∀ i, Maps (X.s i 0) (X.c i) (X.pr i)
  h_maps : ∀ i l, Maps (X.s i l.succ) (X.s i l.castSucc) (X.h i l)
  d_sq : ∀ i, X.d i 1 * X.d i 0 = 0
  e_sq : ∀ l, X.e 1 l * X.e 0 l = 0
  e_r : ∀ l, X.e 0 l * X.r l = 0
  b_sq : X.b 1 * X.b 0 = 0
  r_comm : ∀ l, X.d 0 l * X.r l.castSucc = X.r l.succ * X.dk l
  e_comm : ∀ i l, X.d i.succ l * X.e i l.castSucc = X.e i l.succ * X.d i.castSucc l
  inc_comm : ∀ i, X.e i 0 * X.inc i.castSucc = X.inc i.succ * X.b i
  inc_d : ∀ i, X.d i 0 * X.inc i = 0
  row_k : ∀ l, X.hr l * X.r l = X.k l
  row_0 : ∀ l, X.r l * X.hr l + X.he 0 l * X.e 0 l = X.s 0 l
  row_1 : ∀ l, X.e 0 l * X.he 0 l + X.he 1 l * X.e 1 l = X.s 1 l
  row_2 : ∀ l, X.e 1 l * X.he 1 l = X.s 2 l
  col_c : ∀ i, X.pr i * X.inc i = X.c i
  col_0 : ∀ i, X.inc i * X.pr i + X.h i 0 * X.d i 0 = X.s i 0
  col_1 : ∀ i, X.d i 0 * X.h i 0 + X.h i 1 * X.d i 1 = X.s i 1
  col_2 : ∀ i, X.d i 1 * X.h i 1 = X.s i 2

end Datum

/-- Half the Euler characteristic of a valid datum is a trace. -/
def DatumIndex : Prop :=
  ∀ (o : Off) (τ κ : Type) [Fintype τ] [Countable κ] (X : Datum o τ κ), X.Valid →
    X.euler / 2 ∈ GapLabelling.traceRange 10 (GapLabelling.Oper.mu o)

end GapLabelling.Shared
end
end
