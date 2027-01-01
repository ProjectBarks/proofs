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

public import CubicKernel.Base
public import CubicKernel.Classify.Indef
public import CubicKernel.Classify.Defn

@[expose] public section

/-! # Classification of integral unimodular ternary forms -/

namespace CubicKernel.Core.Cl

open CubicKernel.Core.BB

theorem classifyOf : ClassifyOf := fun hI A hA ↦ by
  by_cases h : ∃ v, qf A v ≤ 0 ∧ v ≠ 0
  · obtain ⟨v, h0, hv⟩ := hI A hA h
    obtain ⟨g, e⟩ := indef hA h0 hv
    exact ⟨true, g⁻¹, pb_inv e⟩
  · obtain ⟨g, e⟩ := defn hA fun v hv ↦ not_le.1 fun h' ↦ h ⟨v, h', hv⟩
    exact ⟨false, g⁻¹, pb_inv e⟩

end CubicKernel.Core.Cl
