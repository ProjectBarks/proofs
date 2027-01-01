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

public import GapLabelling.Shared.Exists
public import GapLabelling.Shared.LocFam
public import GapLabelling.Arith.CobCycle

@[expose] public section

section
/-!
# Joining the parts
-/

namespace GapLabelling.Shared

open MeasureTheory GapLabelling.Oper

/-- Half the Euler characteristic of a surface family is a trace. -/
theorem halfEuler_of (hM : ModelExists) (hD : DatumExists) (hI : DatumIndex) : HalfEuler := by
  intro o S
  obtain ⟨M⟩ := hM
  obtain ⟨L⟩ := locFamExists M.sq M.valid
  obtain ⟨τ, _, X, hX, he⟩ := hD M L o S
  exact he ▸ hI o τ ℕ X hX

/-- Half of a number of odd value lies outside the area group. -/
theorem half_not_mem {r : ℝ} {z : ℤ} (h : GapLabelling.Arith.Holds r z) (hz : Odd z) :
    r / 2 ∉ areaGroup GapLabelling.Arith.off := fun hm => by
  obtain ⟨w, hw⟩ := GapLabelling.Arith.mem_Delta.1 (GapLabelling.Arith.areaGroup_le hm)
  have h2 := hw.add hw
  rw [add_halves] at h2
  exact Int.not_even_iff_odd.2 hz ⟨w, (h.unique h2)⟩

/-- The counterexample. -/
theorem counterexample_of (h : HalfEuler) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction (Lattice n) X) (_ : ContinuousVAdd (Lattice n) X)
      (μ : Measure X),
      IsCantorSet X ∧ IsFreeAction n X ∧ IsMinimalAction n X ∧
      IsProbabilityMeasure μ ∧ (∀ g : Lattice n, MeasurePreserving (fun x : X => g +ᵥ x) μ μ) ∧
      frequencyModule μ < traceRange n μ := by
  obtain ⟨C⟩ := cobExists
  obtain ⟨S, z, hz, ho⟩ := C.sound (GapLabelling.Arith.cobVanishes C)
  refine ⟨10, by norm_num, X GapLabelling.Arith.off, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, mu GapLabelling.Arith.off, isCantorSet, isFreeAction, isMinimalAction,
    inferInstance, Invariant.preserving, lt_of_le_not_ge frequencyModule_le_traceRange
      fun hle => half_not_mem hz ho (frequencyModule_le_areaGroup (hle (h _ S)))⟩

end GapLabelling.Shared
end
