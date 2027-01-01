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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Gr.Abs.Sys
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Facts about every completion

`Ext S A E` records the data of an S-arithmetic completion `E` of `G` over an adelic group
`A`. From it we derive the basic properties of completions and the equivalence between
triviality of the kernel and the congruence subgroup property.
-/

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace KernelCore.Gr.Abs

open Filter Topology

/-- The data of a completion of `G` over an adelic group `A`. -/
structure Ext {V L G : Type} {Gv : V → Type} [Group G] [∀ v, Group (Gv v)]
    (S : Sys V L G Gv) (A E : Type) [Group A] [TopologicalSpace A] [Group E]
    [TopologicalSpace E] where
  comp : ∀ v, A →* Gv v
  ext : ∀ x y : A, (∀ v, comp v x = comp v y) → x = y
  basisA : ∀ U : Set A, U ∈ 𝓝 (1 : A) ↔ ∃ m, (S.box comp m : Set A) ⊆ U
  θ : E →* A
  continuous_θ : Continuous θ
  isOpenMap_θ : IsOpenMap θ
  surjective_θ : Function.Surjective θ
  ι : G →* E
  θ_ι : ∀ g v, comp v (θ (ι g)) = S.loc v g
  dense_ι : DenseRange ι
  compact : IsCompact ((S.box comp S.one).comap θ : Set E)
  basisE : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U
  universal : ∀ H : Subgroup (S.gam S.one), H.FiniteIndex →
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ g : S.gam S.one, ι g ∈ U ↔ g ∈ H

namespace Ext

variable {V L G : Type} {Gv : V → Type} [Group G] [∀ v, Group (Gv v)] {S : Sys V L G Gv}
  {A E : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] (X : Ext S A E)

/-- The box of level `m` in `A`. -/
abbrev K (m : L) : Subgroup A := S.box X.comp m

/-- The preimage of the box of level `m` in `E`. -/
abbrev Khat (m : L) : Subgroup E := (X.K m).comap X.θ

/-- The congruence kernel. -/
abbrev C : Subgroup E := X.θ.ker

theorem isOpen_K (m : L) : IsOpen (X.K m : Set A) :=
  Subgroup.isOpen_of_mem_nhds _ ((X.basisA _).2 ⟨m, subset_rfl⟩)

theorem isOpen_Khat (m : L) : IsOpen (X.Khat m : Set E) :=
  (X.isOpen_K m).preimage X.continuous_θ

include X in
theorem t2A : T2Space A :=
  IsTopologicalGroup.t2Space_of_one_sep fun x hx => by
    by_contra h
    push Not at h
    exact hx (Sys.eq_one_of_forall_box X.ext fun m => h _ ((X.isOpen_K m).mem_nhds (one_mem _)))

theorem ι_mem_Khat {m : L} {g : G} : X.ι g ∈ X.Khat m ↔ g ∈ S.gam m := by
  rw [Subgroup.mem_comap, Sys.mem_box, S.mem_gam]
  simp only [X.θ_ι]

theorem isCompact_Khat (m : L) : IsCompact (X.Khat m : Set E) :=
  X.compact.of_isClosed_subset ((X.Khat m).isClosed_of_isOpen (X.isOpen_Khat m))
    (Subgroup.comap_mono (Sys.box_le_one m))

/-- `gam m` is dense in the preimage of the box of level `m`. -/
theorem dense_gam (m : L) : (X.Khat m : Set E) ⊆ closure (X.ι '' S.gam m) := by
  intro e he
  refine closure_mono ?_ (X.dense_ι.open_subset_closure_inter (X.isOpen_Khat m) he)
  rintro _ ⟨h, g, rfl⟩
  exact ⟨g, X.ι_mem_Khat.1 h, rfl⟩

theorem closed_θ : IsClosedMap X.θ := by
  have := X.t2A
  refine isClosedMap_of_compact_comap X.θ X.continuous_θ _ (X.isOpen_K S.one) X.compact
    fun a => ?_
  obtain ⟨e, rfl⟩ := X.surjective_θ a
  exact ⟨e, by simp⟩

theorem C_le_Khat (m : L) : X.C ≤ X.Khat m := fun e he => by
  change X.θ e ∈ X.K m
  rw [MonoidHom.mem_ker.1 he]; exact one_mem _

theorem compact_C : IsCompact (X.C : Set E) := by
  have := X.t2A
  exact X.compact.of_isClosed_subset (isClosed_singleton.preimage X.continuous_θ)
    (X.C_le_Khat S.one)

/-- Every neighbourhood of `1` in `A` contains the elements of `K one` that are trivial on
some finite set of places. -/
theorem tail (U : Set A) (hU : U ∈ 𝓝 (1 : A)) : ∃ T : Finset V,
    ∀ x : A, (∀ v ∈ T, X.comp v x = 1) → (∀ v, v ∉ T → X.comp v x ∈ S.K v S.one) → x ∈ U := by
  obtain ⟨m, hm⟩ := (X.basisA U).1 hU
  exact ⟨S.supp m, fun x h1 h2 => hm (Sys.mem_box_of_supp
    (fun v hv => by rw [h1 v hv]; exact one_mem _) h2)⟩

/-- Elements with disjoint supports commute. -/
theorem commute_of_disjoint {x y : A} (h : ∀ v, X.comp v x = 1 ∨ X.comp v y = 1) :
    Commute x y :=
  X.ext _ _ fun v => by
    rw [map_mul, map_mul]
    rcases h v with h | h <;> simp [h]

/-- The preimage in `gam one` of an open subgroup has finite index. -/
theorem finiteIndex_of_isOpen {U : Subgroup E} (hU : IsOpen (U : Set E)) :
    (U.comap (X.ι.comp (S.gam S.one).subtype)).FiniteIndex :=
  finiteIndex_comap_of_compact _ X.compact (fun g : S.gam S.one => X.ι_mem_Khat.2 g.2) hU

/-- Triviality of the kernel implies the congruence subgroup property. -/
theorem csp_of_C_eq_bot (h : X.C = ⊥) : S.CSP := by
  intro H hH
  obtain ⟨U, hU, hUH⟩ := X.universal H hH
  have hinj : Function.Injective X.θ := (MonoidHom.ker_eq_bot_iff _).1 h
  have himg : X.θ '' U ∈ 𝓝 (1 : A) :=
    (X.isOpenMap_θ _ hU).mem_nhds ⟨1, U.one_mem, map_one _⟩
  obtain ⟨m, hm⟩ := (X.basisA _).1 himg
  refine ⟨m, fun g hg => ?_⟩
  obtain ⟨e, he, heq⟩ := hm (X.ι_mem_Khat.2 hg)
  rw [hinj heq] at he
  exact (hUH g).1 he

/-- Under the congruence subgroup property every open subgroup of `E` contains the preimage
of a box. -/
theorem exists_Khat_le (h : S.CSP) {U : Subgroup E} (hU : IsOpen (U : Set E)) :
    ∃ m, X.Khat m ≤ U := by
  obtain ⟨m, hm⟩ := h _ (X.finiteIndex_of_isOpen hU)
  refine ⟨m, fun e he => closure_minimal ?_ (U.isClosed_of_isOpen hU) (X.dense_gam m he)⟩
  rintro _ ⟨g, hg, rfl⟩
  exact hm ⟨g, Sys.box_le_one m hg⟩ hg

/-- The congruence subgroup property implies triviality of the kernel. -/
theorem C_eq_bot_of_csp [T2Space E] (h : S.CSP) : X.C = ⊥ := by
  refine eq_bot_iff.2 fun c hc => by_contra fun hne => ?_
  obtain ⟨U, hU, hUc⟩ := X.basisE _ (isOpen_ne.mem_nhds (Ne.symm hne))
  obtain ⟨m, hm⟩ := X.exists_Khat_le h hU
  exact hUc (hm (X.C_le_Khat m hc)) rfl

theorem C_eq_bot_iff [T2Space E] : X.C = ⊥ ↔ S.CSP := ⟨X.csp_of_C_eq_bot, X.C_eq_bot_of_csp⟩

end Ext

end KernelCore.Gr.Abs
end
