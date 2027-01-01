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
public import DegreeSixKernel.KernelCore.Br.Cyc
public import DegreeSixKernel.KernelCore.Br.Cov
public import DegreeSixKernel.KernelCore.GroupApi
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The completions as abstract completions -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.Br

open Filter Topology

noncomputable section

open KernelCore.Gr.Abs DegreeSixKernel

section Gen

variable {G A : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {Γ : Subgroup G} {f : G →* A}

/-- The stabilizer of a set of cosets. -/
def fixS (s : Set (Cosets Γ)) : Subgroup (Gr.Compl Γ f) where
  carrier := {e | ∀ c ∈ s, e.1.2 c = c}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb c hc := by
    change a.1.2 (b.1.2 c) = c
    rw [hb c hc, ha c hc]
  inv_mem' {a} ha c hc := a.1.2.symm_apply_eq.2 (ha c hc).symm

theorem isOpen_fixS (s : Finset (Cosets Γ)) : IsOpen ((fixS (f := f) (s : Set (Cosets Γ)) : Subgroup _) : Set (Gr.Compl Γ f)) := by
  have : ((fixS (f := f) (s : Set (Cosets Γ)) : Subgroup _) : Set (Gr.Compl Γ f)) =
      ⋂ c ∈ s, (fun e : Gr.Compl Γ f ↦ e.1.2) ⁻¹' {σ | σ c = c} := by
    ext e; simp [fixS]
  rw [this]
  exact isOpen_biInter_finset fun c _ ↦ (Gr.isOpen_fix c).preimage
    (continuous_snd.comp continuous_subtype_val)

theorem t2_compl [T2Space A] : T2Space (Gr.Compl Γ f) := by
  have : T2Space (Cosets.Perm Γ) := (Gr.isEmbedding_fn (Γ := Γ)).t2Space
  infer_instance

/-- The diagonal. -/
def dgC (Γ : Subgroup G) (f : G →* A) : G →* Gr.Compl Γ f :=
  (Gr.dg' Γ f).codRestrict _ Gr.dg'_mem

/-- The projection. -/
def thC (Γ : Subgroup G) (f : G →* A) : Gr.Compl Γ f →* A :=
  (MonoidHom.fst _ _).comp (Gr.Compl Γ f).subtype

theorem basis_compl (hb : HasBasis A) : HasBasis (Gr.Compl Γ f) := fun U hU ↦ by
  rw [nhds_subtype] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨V, hV, W', hW', hVW⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨H, hH, hHV⟩ := hb V hV
  obtain ⟨s, hs⟩ := Gr.exists_finset_of_mem_nhds hW'
  exact ⟨H.comap (thC Γ f) ⊓ fixS s,
    (hH.preimage (continuous_fst.comp continuous_subtype_val)).inter (isOpen_fixS s),
    fun e he ↦ hWU (hVW ⟨hHV he.1, hs _ he.2⟩)⟩

/-- The completion of the challenge as an abstract completion. -/
def covC [T2Space A] (hG : Gr.Good Γ f) (K : Subgroup A) (hK : IsOpen (K : Set A))
    (hKc : IsCompact (K : Set A)) (hf : ∀ g, f g ∈ K ↔ g ∈ Γ) (hd : DenseRange f)
    (hb : HasBasis A) : Cov G A (Gr.Compl Γ f) :=
  have hcont : Continuous (thC Γ f) := continuous_fst.comp continuous_subtype_val
  have hden : DenseRange (dgC Γ f) := fun e ↦ by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    refine closure_mono ?_ e.2
    rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, rfl⟩
  have hcpt : IsCompact (K.comap (thC Γ f) : Set (Gr.Compl Γ f)) := by
    rw [Subtype.isCompact_iff]
    convert hG.isCompact_closure_image hKc hKc.isClosed fun g ↦ (hf g).2 using 1
    refine Set.Subset.antisymm ?_ (closure_minimal ?_ ?_)
    · rintro _ ⟨e, he, rfl⟩
      refine closure_mono ?_ (image_closure_subset_closure_image continuous_subtype_val
        ⟨e, hden.open_subset_closure_inter (hK.preimage hcont) he, rfl⟩)
      rintro _ ⟨_, ⟨h, g, rfl⟩, rfl⟩
      exact ⟨g, (hf g).1 h, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨dgC Γ f g, (hf g).2 hg, rfl⟩
    · exact (Subgroup.isClosed_topologicalClosure _).isClosedMap_subtype_val _
        (Subgroup.isClosed_of_isOpen (K.comap (thC Γ f)) (hK.preimage hcont))

  have hos := open_surjective_of_compact_comap _ hcont K hK hcpt
    (hd.mono (by rintro _ ⟨g, rfl⟩; exact ⟨dgC Γ f g, rfl⟩)) (basis_compl hb)
  { θ := thC Γ f
    cont := hcont
    isOpenMap := hos.1
    surj := hos.2
    ι := dgC Γ f
    dense := hden
    K := K
    isOpen_K := hK
    compact := hcpt
    basisA := hb
    basisE := basis_compl hb
    univ := Gr.transport_univ (show Γ = (K.comap (thC Γ f)).comap (dgC Γ f) from
      Subgroup.ext fun g ↦ (hf g).symm) (dgC Γ f) (fun U ↦ IsOpen (U : Set (Gr.Compl Γ f)))
      fun H hH ↦ ⟨fixS {Gr.coset H 1}, by simpa using isOpen_fixS {Gr.coset H 1}, fun g ↦ by
        change (∀ c ∈ ({Gr.coset H 1} : Set _), (g : G) • c = c) ↔ _
        rw [Set.forall_mem_singleton, Gr.smul_coset_one_eq_iff]⟩ }

end Gen

end

end KernelCore.Br
end
