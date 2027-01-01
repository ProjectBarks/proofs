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

public import GapLabelling.Join
public import GapLabelling.Sobolev.Green
public import GapLabelling.Shared.Patches
public import GapLabelling.Arith.DatTrace
public import GapLabelling.Oper.DatumIdx

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

@[expose] public section

namespace GapLabelling

open MeasureTheory

/-- **A counterexample to the gap labelling conjecture.** There is a free minimal action of
some `ℤⁿ`, `n ≥ 1`, by homeomorphisms on a Cantor set `X`, with an invariant Borel
probability measure `μ`, such that `τ_μ(K₀(C(X) ⋊ ℤⁿ))` properly contains `μ(C(X, ℤ))`.
This refutes Conjecture 1.1 of J. Kaminker and I. Putnam, *A proof of the gap labeling
conjecture*, Michigan Math. J. 51 (2003), arXiv:math/0205102. -/
theorem exists_counterexample :
    ∃ (n : ℕ) (_ : 1 ≤ n) (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction (Lattice n) X) (_ : ContinuousVAdd (Lattice n) X)
      (μ : Measure X),
      IsCantorSet X ∧ IsFreeAction n X ∧ IsMinimalAction n X ∧
      IsProbabilityMeasure μ ∧ (∀ g : Lattice n, MeasurePreserving (fun x : X => g +ᵥ x) μ μ) ∧
      frequencyModule μ < traceRange n μ :=
  Shared.counterexample_of
    (Shared.halfEuler_of (Sobolev.modelExists_of Shared.patchesGood)
      Arith.datumExists Oper.datumIndex)

end GapLabelling
