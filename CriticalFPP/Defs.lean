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
# Definitions

The definitions of `Challenge.lean`, repeated for the proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace CriticalFPP

universe u v

/-! ## Finite multigraphs -/

/-- A multigraph with vertices `V` and edges `E`. If `directed` holds, each edge may be
traversed only from `tail` to `head`; otherwise in both directions. Loops and parallel
edges are allowed. -/
structure Multigraph (V : Type u) (E : Type v) where
  tail : E → V
  head : E → V
  directed : Bool

/-- The edge `e` may be traversed from `x` to `y`. -/
def Multigraph.Step {V : Type u} {E : Type v} (G : Multigraph V E) (e : E) (x y : V) : Prop :=
  (G.tail e = x ∧ G.head e = y) ∨ (G.directed = false ∧ G.tail e = y ∧ G.head e = x)

/-- `G.Walk w x y c`: there is a finite walk from `x` to `y` whose edge weights sum to `c`. -/
inductive Multigraph.Walk {V : Type u} {E : Type v} (G : Multigraph V E) (w : E → ℕ) :
    V → V → ℕ → Prop
  | nil (x : V) : Multigraph.Walk G w x x 0
  | cons {e : E} {x y z : V} {c : ℕ} :
      G.Step e x y → Multigraph.Walk G w y z c → Multigraph.Walk G w x z (w e + c)

/-- The least total weight of a walk from some vertex of `S` to some vertex of `A`. It is `0`
if `S` meets `A`, and also `0` (the value of `sInf ∅`) if no walk joins `S` to `A`. -/
noncomputable def passageTime {V : Type u} {E : Type v} (G : Multigraph V E) (w : E → ℕ)
    (S A : Set V) : ℕ :=
  sInf {c | ∃ x ∈ S, ∃ y ∈ A, G.Walk w x y c}

/-- Independent Bernoulli weights: `w e = 0` with probability `p e` and `w e = 1` otherwise. -/
noncomputable def bernoulliWeights {E : Type v} [Fintype E] (p : E → ℝ) : Measure (E → ℕ) :=
  Measure.pi fun e => bernoulliMeasure (0 : ℕ) 1 (Set.projIcc 0 1 zero_le_one (p e))

/-- Independent Poisson weights with means `lam e`. -/
noncomputable def poissonWeights {E : Type v} [Fintype E] (lam : E → ℝ) : Measure (E → ℕ) :=
  Measure.pi fun e => poissonMeasure (lam e).toNNReal

/-- The tail bound `exp(-μ) (e μ / k)^k`, the Chernoff bound for a Poisson variable of mean `μ`. -/
noncomputable def tailBound (μ k : ℝ) : ℝ :=
  Real.exp (-μ) * (Real.exp 1 * μ / k) ^ k

/-- `P(T ≥ k) ≤ exp(-μ) (e μ / k)^k` for every real `k > μ`. -/
def TailControl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → ℕ) (μ : ℝ) : Prop :=
  ∀ k : ℝ, μ < k → P.real {ω | k ≤ (T ω : ℝ)} ≤ tailBound μ k

/-- The conclusions of the graph inequality for the random variable `T` under `P`. Let
`g = P(T = 0)` and `μ = -log g`. If `g > 0`, then `E T ≤ μ`, `E z^T ≥ g^(1-z)` for `0 < z < 1`,
`E z^T ≤ g^(1-z)` for `z > 1`, all these expectations are finite, and the tail bound holds. -/
def GraphBounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → ℕ) : Prop :=
  let g := P.real {ω | T ω = 0}
  let μ := -Real.log g
  0 < g →
    Integrable (fun ω => (T ω : ℝ)) P ∧
    ∫ ω, (T ω : ℝ) ∂P ≤ μ ∧
    (∀ z : ℝ, 0 < z → z < 1 →
      Integrable (fun ω => z ^ T ω) P ∧ g ^ (1 - z) ≤ ∫ ω, z ^ T ω ∂P) ∧
    (∀ z : ℝ, 1 < z →
      Integrable (fun ω => z ^ T ω) P ∧ ∫ ω, z ^ T ω ∂P ≤ g ^ (1 - z)) ∧
    TailControl P T μ

/-! ## The lattice `ℤ^d` -/

/-- Vertices of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Nearest neighbours: `ℓ¹` distance one. -/
def Adj {d : ℕ} (x y : Site d) : Prop := ∑ i, (x i - y i).natAbs = 1

/-- The nearest-neighbour edges of `ℤ^d`, as unordered pairs. -/
def Edge (d : ℕ) : Type := {e : Sym2 (Site d) // ∃ x y, e = s(x, y) ∧ Adj x y}

/-- A configuration: `ω e = true` means that `e` is open (weight 0), `false` closed (weight 1). -/
abbrev Config (d : ℕ) := Edge d → Bool

/-- Each edge is independently open with probability `p`. -/
noncomputable def perc (d : ℕ) (p : ℝ) : Measure (Config d) :=
  Measure.infinitePi fun _ : Edge d =>
    bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)

/-- `LatticeWalk ω x y c`: a finite nearest-neighbour path from `x` to `y` with `c` closed edges. -/
inductive LatticeWalk {d : ℕ} (ω : Config d) : Site d → Site d → ℕ → Prop
  | nil (x : Site d) : LatticeWalk ω x x 0
  | cons {x y z : Site d} {c : ℕ} (h : Adj x y) :
      LatticeWalk ω y z c → LatticeWalk ω x z ((if ω ⟨s(x, y), x, y, rfl, h⟩ then 0 else 1) + c)

/-- `T(0, A)`: the least number of closed edges on a path from the origin to `A`. -/
noncomputable def latticeTime {d : ℕ} (ω : Config d) (A : Set (Site d)) : ℕ :=
  sInf {c | ∃ y ∈ A, LatticeWalk ω 0 y c}

/-- The percolation probability `θ(p)`: the probability that infinitely many vertices are joined
to the origin by open paths. -/
noncomputable def theta (d : ℕ) (p : ℝ) : ℝ :=
  (perc d p).real {ω | {x : Site d | LatticeWalk ω 0 x 0}.Infinite}

/-- The critical probability `p_c = inf {p ∈ [0,1] : θ(p) > 0}`. -/
noncomputable def pc (d : ℕ) : ℝ := sInf {p ∈ Set.Icc (0 : ℝ) 1 | 0 < theta d p}

/-- `max_i |x_i|`. -/
def supNorm {d : ℕ} (x : Site d) : ℕ := Finset.univ.sup fun i => (x i).natAbs

/-- The box `B(n) = [-n, n]^d ∩ ℤ^d`. -/
def box (d n : ℕ) : Set (Site d) := {x | supNorm x ≤ n}

/-- The boundary `∂B(n) = {x ∈ ℤ^d : ‖x‖_∞ = n}`. -/
def boundary (d n : ℕ) : Set (Site d) := {x | supNorm x = n}

/-- `T_n = T(0, ∂B(n))`. -/
noncomputable def boxTime {d : ℕ} (n : ℕ) (ω : Config d) : ℕ := latticeTime ω (boundary d n)

/-- `T(0, x)`. -/
noncomputable def siteTime {d : ℕ} (x : Site d) (ω : Config d) : ℕ := latticeTime ω {x}

/-- The one-arm probability `π(n)` at criticality. -/
noncomputable def oneArm (d n : ℕ) : ℝ := (perc d (pc d)).real {ω | boxTime n ω = 0}

/-- The two-point function `τ(x)` at criticality. -/
noncomputable def twoPoint {d : ℕ} (x : Site d) : ℝ := (perc d (pc d)).real {ω | siteTime x ω = 0}

/-- `limsup_{n → ∞} (-log π(n)) / log n`. -/
noncomputable def limsupRatio (d : ℕ) : ℝ :=
  limsup (fun n : ℕ => -Real.log (oneArm d n) / Real.log n) atTop

end CriticalFPP
