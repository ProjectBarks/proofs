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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # General facts on topological groups -/

set_option autoImplicit false

namespace KernelCore.Gr.Abs

open Filter Topology

section

variable {E A : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- The left coset `x H`. -/
def coset {G : Type*} [Group G] (H : Subgroup G) (x : G) : Set G := {y | x⁻¹ * y ∈ H}

theorem self_mem_coset {G : Type*} [Group G] (H : Subgroup G) (x : G) : x ∈ coset H x := by
  simp [coset]

theorem isOpen_coset {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} (hH : IsOpen (H : Set G)) (x : G) : IsOpen (coset H x) :=
  hH.preimage (continuous_const.mul continuous_id)

theorem coset_mem_nhds {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} (hH : IsOpen (H : Set G)) (x : G) : coset H x ∈ 𝓝 x :=
  (isOpen_coset hH x).mem_nhds (self_mem_coset H x)

theorem isCompact_coset {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} (hH : IsCompact (H : Set G)) (x : G) : IsCompact (coset H x) := by
  have : coset H x = (x * ·) '' H := by
    ext y
    constructor
    · intro h; exact ⟨_, h, by simp⟩
    · rintro ⟨h, hh, rfl⟩; simpa [coset] using hh
  rw [this]; exact hH.image (continuous_const.mul continuous_id)

/-- A continuous homomorphism is a closed map when the preimage of some open subgroup is
compact and its image meets every coset of that subgroup. -/
theorem isClosedMap_of_compact_comap [T2Space A] (θ : E →* A) (hθ : Continuous θ)
    (K : Subgroup A) (hK : IsOpen (K : Set A)) (hc : IsCompact (K.comap θ : Set E))
    (hmeet : ∀ a : A, ∃ e : E, a⁻¹ * θ e ∈ K) : IsClosedMap θ := by
  intro F hF
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨e, he⟩ := hmeet a
  let C : Set A := θ '' (F ∩ coset (K.comap θ) e)
  have hC : IsClosed C := ((isCompact_coset hc e).inter_left hF).image hθ |>.isClosed
  have haC : a ∉ C := fun h => ha (Set.image_mono Set.inter_subset_left h)
  refine mem_of_superset (inter_mem (hC.isOpen_compl.mem_nhds haC) (coset_mem_nhds hK a)) ?_
  rintro _ ⟨h1, h2⟩ ⟨f, hf, rfl⟩
  refine h1 ⟨f, ⟨hf, ?_⟩, rfl⟩
  have : (θ e)⁻¹ * θ f ∈ K := by
    have := K.mul_mem (K.inv_mem he) h2
    simpa [mul_assoc] using this
  simpa [coset] using this

/-- If a closed subgroup `V` of `A` is such that finitely many of its cosets cover a dense
subset of the open subgroup `K`, then `V` is open. -/
theorem isOpen_of_finite_cover (K V : Subgroup A) (hK : IsOpen (K : Set A))
    (hV : IsClosed (V : Set A)) (S : Set A) (hS : (K : Set A) ⊆ closure S) (T : Finset A)
    (hT : ∀ s ∈ S, ∃ t ∈ T, t⁻¹ * s ∈ V) : IsOpen (V : Set A) := by
  classical
  have hcl : ∀ t : A, IsClosed (coset V t) := fun t =>
    hV.preimage (continuous_const.mul continuous_id)
  have hcov : (K : Set A) ⊆ ⋃ t ∈ T, coset V t := by
    refine hS.trans (closure_minimal ?_ (isClosed_biUnion_finset fun t _ => hcl t))
    intro s hs
    obtain ⟨t, ht, h⟩ := hT s hs
    exact Set.mem_biUnion ht h
  let C : Set A := ⋃ t ∈ T.filter (fun t => t ∉ V), coset V t
  have hC : IsClosed C := isClosed_biUnion_finset fun t _ => hcl t
  have h1 : (1 : A) ∉ C := by
    simp only [C, Set.mem_iUnion, Finset.mem_filter, not_exists]
    rintro t ⟨_, ht⟩ h
    exact ht (by simpa [coset] using h)
  refine V.isOpen_of_mem_nhds (g := 1)
    (mem_of_superset (inter_mem (hK.mem_nhds K.one_mem) (hC.isOpen_compl.mem_nhds h1)) ?_)
  rintro x ⟨hx, hxC⟩
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (hcov hx)
  by_cases htV : t ∈ V
  · simpa using V.mul_mem htV hxt
  · exact absurd (Set.mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, htV⟩, hxt⟩) hxC

/-- A compact set is covered by finitely many cosets of an open subgroup. -/
theorem exists_finite_cover {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S : Set G} (hS : IsCompact S) {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ T : Finset G, ∀ s ∈ S, ∃ t ∈ T, t⁻¹ * s ∈ U := by
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (coset U) (isOpen_coset hU)
    fun s _ => Set.mem_iUnion.2 ⟨s, self_mem_coset U s⟩
  refine ⟨T, fun s hs => ?_⟩
  obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.1 (hT hs)
  exact ⟨t, ht, h⟩

/-- A homomorphism with dense image, whose source has a basis of open subgroups and in which
the preimage of an open subgroup `K` is compact, is open and surjective. -/
theorem open_surjective_of_compact_comap [T2Space A] (θ : E →* A) (hθ : Continuous θ)
    (K : Subgroup A) (hK : IsOpen (K : Set A)) (hc : IsCompact (K.comap θ : Set E))
    (hd : DenseRange θ)
    (hb : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U) :
    IsOpenMap θ ∧ Function.Surjective θ := by
  classical
  have hKc : IsOpen (K.comap θ : Set E) := hK.preimage hθ
  let S : Set A := (K : Set A) ∩ Set.range θ
  have hS : (K : Set A) ⊆ closure S := fun a ha => hd.open_subset_closure_inter hK ha
  have hsurjK : (K : Set A) ⊆ θ '' (K.comap θ : Set E) :=
    hS.trans (closure_minimal (fun a ⟨ha, e, he⟩ => ⟨e, by simpa [he] using ha, he⟩)
      (hc.image hθ).isClosed)
  refine ⟨IsTopologicalGroup.isOpenMap_iff_nhds_one.2 ?_, fun a => ?_⟩
  · rw [le_map_iff]
    intro U hU
    obtain ⟨H, hH, hHU⟩ := hb U hU
    let V := H ⊓ K.comap θ
    have hV : IsOpen (V : Set E) := hH.inter hKc
    have hVc : IsCompact (V : Set E) := hc.of_isClosed_subset (V.isClosed_of_isOpen hV)
      Set.inter_subset_right
    obtain ⟨T, hT⟩ := exists_finite_cover hc hV
    have hopen : IsOpen (V.map θ : Set A) := by
      refine isOpen_of_finite_cover K (V.map θ) hK (hVc.image hθ).isClosed S hS (T.image θ) ?_
      rintro _ ⟨he, e, rfl⟩
      obtain ⟨t, ht, h⟩ := hT e he
      exact ⟨θ t, Finset.mem_image_of_mem _ ht, _, h, by simp⟩
    exact mem_of_superset (hopen.mem_nhds (one_mem _))
      (Set.image_mono (Set.Subset.trans Set.inter_subset_left hHU))
  · obtain ⟨_, h1, e, rfl⟩ := hd.inter_open_nonempty _ (isOpen_coset hK a) ⟨a, self_mem_coset K a⟩
    obtain ⟨f, _, hf⟩ := hsurjK (K.inv_mem h1)
    exact ⟨e * f, by rw [map_mul, hf]; simp⟩

end

/-! ### Topologies from a basis of subgroups -/

/-- The group filter basis given by a family of subgroups. -/
@[instance_reducible]
def subgroupBasis {G ι : Type*} [Group G] [Nonempty ι] (B : ι → Subgroup G)
    (hinter : ∀ i j, ∃ k, B k ≤ B i ⊓ B j)
    (hconj : ∀ (g : G) i, ∃ j, ∀ h ∈ B j, g * h * g⁻¹ ∈ B i) : GroupFilterBasis G where
  sets := Set.range fun i => (B i : Set G)
  nonempty := Set.range_nonempty _
  inter_sets := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hinter i j
    exact ⟨_, ⟨k, rfl⟩, fun x hx => ⟨(hk hx).1, (hk hx).2⟩⟩
  one' := by rintro _ ⟨i, rfl⟩; exact (B i).one_mem
  mul' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by rintro _ ⟨a, ha, b, hb, rfl⟩; exact (B i).mul_mem ha hb⟩
  inv' := by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, fun x hx => (B i).inv_mem hx⟩
  conj' g := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hconj g i
    exact ⟨_, ⟨j, rfl⟩, hj⟩

theorem mem_nhds_subgroupBasis {G ι : Type*} [Group G] [Nonempty ι] (B : ι → Subgroup G)
    (hinter : ∀ i j, ∃ k, B k ≤ B i ⊓ B j)
    (hconj : ∀ (g : G) i, ∃ j, ∀ h ∈ B j, g * h * g⁻¹ ∈ B i) (U : Set G) :
    U ∈ @nhds G (subgroupBasis B hinter hconj).topology 1 ↔ ∃ i, (B i : Set G) ⊆ U := by
  rw [(subgroupBasis B hinter hconj).nhds_one_hasBasis.mem_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩

/-- Compactness transferred along a map that is inducing on `S` and whose image of `S` is
relatively compact with all limit points coming from `S`. -/
theorem isCompact_of_lift {G W : Type*} [TopologicalSpace G] [TopologicalSpace W]
    (f : G → W) {S : Set G} {C : Set W} (hC : IsCompact C)
    (hSC : ∀ g ∈ S, f g ∈ C) (hlift : ∀ w ∈ closure (f '' S), ∃ g ∈ S, f g = w)
    (hind : ∀ g ∈ S, ∀ U ∈ 𝓝 g, ∃ V ∈ 𝓝 (f g), ∀ h ∈ S, f h ∈ V → h ∈ U) : IsCompact S := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro u hu
  have hfu : f ⁻¹' (f '' S) ∈ (u : Filter G) := mem_of_superset hu fun g hg => Set.mem_image_of_mem f hg
  have hcu : f ⁻¹' C ∈ (u : Filter G) := mem_of_superset hu fun g hg => hSC g hg
  obtain ⟨w, _, hw⟩ := hC.ultrafilter_le_nhds' (u.map f) hcu
  obtain ⟨g, hg, rfl⟩ := hlift w (mem_closure_of_tendsto hw hfu)
  refine ⟨g, hg, fun U hU => ?_⟩
  obtain ⟨V, hV, hVU⟩ := hind g hg U hU
  exact mem_of_superset (inter_mem hu (hw hV)) fun h hh => hVU h hh.1 hh.2

/-- A neighbourhood of `x` in a topological group with a basis of subgroups contains a coset. -/
theorem exists_coset_subset {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B : ι → Subgroup G) (hB : ∀ U ∈ 𝓝 (1 : G), ∃ i, (B i : Set G) ⊆ U) {x : G} {U : Set G}
    (hU : U ∈ 𝓝 x) : ∃ i, coset (B i) x ⊆ U := by
  rw [← map_mul_left_nhds_one x, mem_map] at hU
  obtain ⟨i, hi⟩ := hB _ hU
  exact ⟨i, fun y hy => by simpa using hi hy⟩

/-- A subgroup whose preimage has finitely many cosets meeting the image has finite index. -/
theorem finiteIndex_of_cover {G A : Type*} [Group G] [Group A] (f : G →* A) (Z : Subgroup A)
    (T : Finset A) (hT : ∀ g, ∃ t ∈ T, t⁻¹ * f g ∈ Z) : (Z.comap f).FiniteIndex := by
  classical
  let φ : G ⧸ Z.comap f → T := fun q => ⟨(hT q.out).choose, (hT q.out).choose_spec.1⟩
  have hφ : Function.Injective φ := by
    intro q r h
    have h1 := (hT q.out).choose_spec.2
    have h2 := (hT r.out).choose_spec.2
    have e : (hT q.out).choose = (hT r.out).choose := congrArg Subtype.val h
    rw [e] at h1
    rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv]
    simpa using mul_mem (inv_mem h1) h2
  have := Finite.of_injective φ hφ
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The preimage of an open subgroup under a map into a compact set has finite index. -/
theorem finiteIndex_comap_of_compact {G A : Type*} [Group G] [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (f : G →* A) {S : Set A} (hS : IsCompact S) (hf : ∀ g, f g ∈ S)
    {U : Subgroup A} (hU : IsOpen (U : Set A)) : (U.comap f).FiniteIndex :=
  let ⟨T, hT⟩ := exists_finite_cover hS hU
  finiteIndex_of_cover f U T fun g => hT _ (hf g)

/-- Finitely many cosets of a finite-index subgroup cover the group. -/
theorem exists_cover_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃ T : Finset G, ∀ g, ∃ t ∈ T, t⁻¹ * g ∈ H := by
  classical
  have := Fintype.ofFinite (G ⧸ H)
  exact ⟨Finset.univ.image fun q : G ⧸ H => q.out, fun g =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (g : G ⧸ H)),
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩⟩

end KernelCore.Gr.Abs
end
