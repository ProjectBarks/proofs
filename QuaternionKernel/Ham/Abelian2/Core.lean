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

public import QuaternionKernel.Ham.Abelian2.Decomp

/-!
# Open subgroups of a compact open subgroup
-/

@[expose] public section

namespace Ham.Abelian2

open Subgroup
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An open subgroup has finite index in a compact subgroup. -/
theorem relIndex_ne_zero_of_isOpen {K U : Subgroup G} (hK : IsCompact (K : Set G))
    (hU : IsOpen (U : Set G)) : U.relIndex K ≠ 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have := (U.subgroupOf K).quotient_finite_of_isOpen (subgroupOf_isOpen K U hU)
  exact index_ne_zero_of_finite

/-- An open subgroup contains an open subgroup normalized by a given compact open
subgroup. -/
theorem exists_core {K U : Subgroup G} (hK : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
    (hU : IsOpen (U : Set G)) :
    ∃ O : Subgroup G, O ≤ U ∧ O ≤ K ∧ IsOpen (O : Set G) ∧ Normalizes K O := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hW : IsOpen ((U.subgroupOf K : Subgroup K) : Set K) := subgroupOf_isOpen K U hU
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨isClosed_of_isOpen _ hW, hW⟩ (one_mem (U.subgroupOf K))
  refine ⟨N.toSubgroup.map K.subtype, ?_, map_subtype_le _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hN hx
  · rw [coe_map]
    exact hKo.isOpenMap_subtype_val _ N.isOpen
  · rintro k hk _ ⟨x, hx, rfl⟩
    exact ⟨_, N.isNormal'.conj_mem x hx ⟨k, hk⟩, rfl⟩

omit [IsTopologicalGroup G] in
/-- A set that is relatively open in `S` and contains `1` contains the trace on `S` of a
neighbourhood of `1`. -/
theorem exists_nhds_of_relOpen {S : Set G} (h1 : (1 : G) ∈ S) {p : G → Prop} (hp : p 1)
    (h : IsOpen {a : S | p a}) : ∃ W ∈ 𝓝 (1 : G), ∀ a ∈ W, a ∈ S → p a := by
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 h
  have hmem : ∀ a (ha : a ∈ S), a ∈ W ↔ p a := fun a ha => Set.ext_iff.1 hWe ⟨a, ha⟩
  exact ⟨W, hW.mem_nhds ((hmem 1 h1).2 hp), fun a ha hS => (hmem a hS).1 ha⟩

/-- A dense subset meets every coset of an open subgroup. -/
theorem exists_near {R : Set G} {U : Subgroup G} (hU : IsOpen (U : Set G)) {c : G}
    (hc : c ∈ _root_.closure R) : ∃ r ∈ R, c⁻¹ * r ∈ U := by
  have ho : IsOpen ((fun r => c⁻¹ * r) ⁻¹' (U : Set G)) :=
    hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨r, hr, hrR⟩ := mem_closure_iff.1 hc _ ho (by simp)
  exact ⟨r, hrR, hr⟩

end Ham.Abelian2
