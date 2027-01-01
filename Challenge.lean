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
# A logarithmic upper bound for critical first-passage percolation in every dimension

In critical Bernoulli first-passage percolation each nearest-neighbour edge of `ℤ^d` has,
independently, passage time `0` with probability `p_c`, the critical probability of bond
percolation, and `1` otherwise. The passage time `T(0, A)` is the least number of edges of
weight `1` on a path from the origin to the set `A`.

`critical_passage_time_le_log` proves that for every `d ≥ 2` these passage times grow at most
logarithmically. Writing `T_n = T(0, ∂B(n))` for the boundary of the box `B(n) = [-n, n]^d` and
`π(n) = P(T_n = 0)`, one has `E T_n ≤ -log π(n) ≤ ((d-1)/2) log n + C` for all `n ≥ 2`, with
Poisson-type tail bounds, almost sure bounds, and logarithmic bounds for `T(0, x)`.

`graph_passage_time_bounds` is the inequality behind this. On every finite multigraph with
independent Bernoulli or Poisson edge weights, if `T` is the passage time between two vertex
sets and `g = P(T = 0) > 0`, then `E T ≤ -log g`, and the generating function of `T` is
controlled by that of a Poisson variable with mean `-log g`.

## Origin

Auffinger, Damron and Hanson asked (Question 19, Section 3.7.1 of arXiv:1511.03262v2) whether
`E T(0, ∂B(n)) ≍ log n` for `d = 3`. Only the upper half is proved here. Chayes, Chayes and
Durrett had proved both halves for `d = 2`. For `d ≥ 3`, Chayes proved `T(0, n e₁) = o(n^ε)`
almost surely, Kesten remarked that this can be sharpened to `exp(C √(log n))`, and Kesten
asked for an improved bound (Open problem 6 of arXiv:math/0212398). The lower bound
`π(n) ≥ c n^(-(d-1)/2)` used in the proof is classical.

## Encoding

All logarithms are natural. Passage times are infima over finite walks; since weights are
nonnegative this agrees with the infimum over paths. If no walk joins `S` to `A` in a finite
multigraph, `sInf` returns `0` for every weighting, so `g = 1` and the bounds hold trivially
there. On the lattice every target considered is reachable.

## References

* A. Auffinger, M. Damron, J. Hanson, *50 years of first passage percolation*, University
  Lecture Series 68, AMS, 2017, doi:10.1090/ulect/068; arXiv:1511.03262v2.
* J. T. Chayes, L. Chayes, R. Durrett, *Critical behavior of the two-dimensional first passage
  time*, J. Statist. Phys. 45 (1986), 933–951.
* L. Chayes, *On the critical behavior of the first passage time in d ≥ 3*, Helv. Phys. Acta
  64 (1991), 1055–1071, doi:10.5169/seals-116330.
* H. Kesten, *On the speed of convergence in first-passage percolation*, Ann. Appl. Probab. 3
  (1993), 296–338, doi:10.1214/aoap/1177005426.
* H. Kesten, *Some highlights of percolation*, Proc. ICM 2002, vol. I, 345–362;
  arXiv:math/0212398.
* J. M. Hammersley, *Percolation processes: lower bounds for the critical probability*, Ann.
  Math. Statist. 28 (1957), 790–795.
* G. R. Grimmett, A. E. Holroyd, G. Kozma, *Percolation of finite clusters and infinite
  surfaces*, Math. Proc. Cambridge Philos. Soc. 156 (2014), 263–279.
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

/-! ## Main statements -/

/-- **Passage times on finite graphs.** Let `G` be a finite directed or undirected multigraph,
`S` and `A` sets of vertices, and `T` the passage time from `S` to `A`. Suppose the edge weights
are independent, either `0` with probability `p e ∈ (0, 1]` and `1` otherwise, or Poisson with
mean `lam e ≥ 0`. If `g = P(T = 0) > 0` and `μ = -log g`, then `E T ≤ μ`,
`E z^T ≥ g^(1-z)` for `0 < z < 1`, `E z^T ≤ g^(1-z)` for `z > 1`, and
`P(T ≥ k) ≤ exp(-μ) (e μ / k)^k` for every real `k > μ`. -/
theorem graph_passage_time_bounds :
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] (G : Multigraph V E) (S A : Set V),
    (∀ p : E → ℝ, (∀ e, 0 < p e ∧ p e ≤ 1) →
      GraphBounds (bernoulliWeights p) (fun w => passageTime G w S A)) ∧
    (∀ lam : E → ℝ, (∀ e, 0 ≤ lam e) →
      GraphBounds (poissonWeights lam) (fun w => passageTime G w S A)) := by
  sorry

/-- **Critical first-passage percolation on `ℤ^d`.** For every `d ≥ 2` one has `0 < p_c < 1`,
and at `p = p_c` there are constants `C`, `C'` such that, with `T_n = T(0, ∂B(n))`,
`π(n) = P(T_n = 0)` and `τ(x) = P(T(0, x) = 0)`:
(a) `π(n) > 0` and `E T_n ≤ -log π(n) ≤ ((d-1)/2) log n + C` for `n ≥ 2`;
(b) `P(T_n ≥ k) ≤ exp(-μ) (e μ / k)^k` for `n ≥ 2` and `k > μ = -log π(n)`;
(c) `limsup (-log π(n)) / log n ≤ (d-1)/2`, and for every `L` at least this limsup and every
`ε > 0`, almost surely `T_n ≤ (L + ε) log n` for all large `n`;
(d) for `x ∈ ∂B(n)`, `n ≥ 2`, `τ(x) > 0`, `E T(0, x) ≤ -log τ(x) ≤ C log n`, and the tail bound
of (b) holds for `T(0, x)` with `μ = -log τ(x)`;
(e) almost surely `T(0, x) ≤ C' log ‖x‖_∞` for all but finitely many `x`.
This gives the upper half of Question 19 of arXiv:1511.03262v2. -/
theorem critical_passage_time_le_log :
  ∀ d : ℕ, 2 ≤ d →
    0 < pc d ∧ pc d < 1 ∧
    ∃ C C' : ℝ,
      -- (a) the mean passage time to the boundary
      (∀ n : ℕ, 2 ≤ n →
        0 < oneArm d n ∧
        Integrable (fun ω => (boxTime n ω : ℝ)) (perc d (pc d)) ∧
        ∫ ω, (boxTime n ω : ℝ) ∂(perc d (pc d)) ≤ -Real.log (oneArm d n) ∧
        -Real.log (oneArm d n) ≤ ((d : ℝ) - 1) / 2 * Real.log n + C) ∧
      -- (b) its tail
      (∀ n : ℕ, 2 ≤ n → TailControl (perc d (pc d)) (boxTime n) (-Real.log (oneArm d n))) ∧
      -- (c) almost sure growth
      (IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => -Real.log (oneArm d n) / Real.log n) ∧
        IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => -Real.log (oneArm d n) / Real.log n) ∧
        limsupRatio d ≤ ((d : ℝ) - 1) / 2 ∧
        ∀ L : ℝ, limsupRatio d ≤ L → ∀ ε : ℝ, 0 < ε →
          ∀ᵐ ω ∂(perc d (pc d)), ∀ᶠ n : ℕ in atTop,
            (boxTime n ω : ℝ) ≤ (L + ε) * Real.log n) ∧
      -- (d) point-to-point passage times
      (∀ n : ℕ, 2 ≤ n → ∀ x ∈ boundary d n,
        0 < twoPoint x ∧
        Integrable (fun ω => (siteTime x ω : ℝ)) (perc d (pc d)) ∧
        ∫ ω, (siteTime x ω : ℝ) ∂(perc d (pc d)) ≤ -Real.log (twoPoint x) ∧
        -Real.log (twoPoint x) ≤ C * Real.log n ∧
        TailControl (perc d (pc d)) (siteTime x) (-Real.log (twoPoint x))) ∧
      -- (e) almost sure point-to-point growth
      (∀ᵐ ω ∂(perc d (pc d)),
        {x : Site d | ¬ (siteTime x ω : ℝ) ≤ C' * Real.log (supNorm x)}.Finite) := by
  sorry

end CriticalFPP
