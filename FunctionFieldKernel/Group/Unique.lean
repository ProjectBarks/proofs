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

public import FunctionFieldKernel.Group.Ext

/-!
# Uniqueness of the completion

Any two completions of the same system are isomorphic as topological groups, compatibly with
the embeddings of `G` and with the components of the projections.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

namespace Unique

open Filter Topology

variable {V L G : Type} {Gv : V → Type} [Group G] [∀ v, Group (Gv v)] {S : Sys V L G Gv}
  {A₁ E₁ A₂ E₂ : Type} [Group A₁] [TopologicalSpace A₁] [IsTopologicalGroup A₁] [Group E₁]
  [TopologicalSpace E₁] [IsTopologicalGroup E₁] [T2Space E₁]
  [Group A₂] [TopologicalSpace A₂] [IsTopologicalGroup A₂] [Group E₂]
  [TopologicalSpace E₂] [IsTopologicalGroup E₂] [T2Space E₂]

/-- The topology induced on `G` by one completion is finer than that induced by another. -/
theorem exists_finer (X : Ext S A₁ E₁) (Y : Ext S A₂ E₂) {W : Subgroup E₂}
    (hW : IsOpen (W : Set E₂)) :
    ∃ U : Subgroup E₁, IsOpen (U : Set E₁) ∧ ∀ g, X.ι g ∈ U → Y.ι g ∈ W := by
  obtain ⟨U, hU, hUH⟩ := X.universal _ (Y.finiteIndex_of_isOpen hW)
  exact ⟨U ⊓ X.Khat S.one, hU.inter (X.isOpen_Khat S.one), fun g hg =>
    (hUH ⟨g, X.ι_mem_Khat.1 hg.2⟩).1 hg.1⟩

/-- The closure of the diagonal image of `G`. -/
def graph (X : Ext S A₁ E₁) (Y : Ext S A₂ E₂) : Subgroup (E₁ × E₂) := (X.ι.prod Y.ι).range.topologicalClosure

variable {X : Ext S A₁ E₁} {Y : Ext S A₂ E₂}

theorem mem_graph (g : G) : (X.ι g, Y.ι g) ∈ graph X Y :=
  Subgroup.le_topologicalClosure _ ⟨g, rfl⟩

theorem isClosed_graph : IsClosed (graph X Y : Set (E₁ × E₂)) :=
  Subgroup.isClosed_topologicalClosure _

theorem exists_near {p : E₁ × E₂} (hp : p ∈ graph X Y) {S : Set (E₁ × E₂)}
    (hS : S ∈ 𝓝 p) : ∃ g, (X.ι g, Y.ι g) ∈ S := by
  obtain ⟨_, h, g, rfl⟩ := mem_closure_iff_nhds.1 (show p ∈ closure _ from hp) S hS
  exact ⟨g, h⟩

theorem comp_eq {p : E₁ × E₂} (hp : p ∈ graph X Y) (v : V) :
    X.comp v (X.θ p.1) = Y.comp v (Y.θ p.2) := by
  refine inv_mul_eq_one.1 (S.sep v _ fun m => ?_)
  have h1 : (fun e => X.θ e) ⁻¹' coset (X.K m) (X.θ p.1) ∈ 𝓝 p.1 :=
    X.continuous_θ.continuousAt (coset_mem_nhds (X.isOpen_K m) _)
  have h2 : (fun e => Y.θ e) ⁻¹' coset (Y.K m) (Y.θ p.2) ∈ 𝓝 p.2 :=
    Y.continuous_θ.continuousAt (coset_mem_nhds (Y.isOpen_K m) _)
  obtain ⟨g, g1, g2⟩ := exists_near hp (prod_mem_nhds h1 h2)
  have a1 := Sys.mem_box.1 g1 v
  have a2 := Sys.mem_box.1 g2 v
  simp only [map_mul, map_inv, X.θ_ι, Y.θ_ι] at a1 a2
  have := mul_mem a1 (inv_mem a2)
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  exact this

theorem swap_mem {p : E₁ × E₂} (hp : p ∈ graph X Y) : p.swap ∈ graph Y X := by
  change p.swap ∈ closure _
  refine map_mem_closure (f := Prod.swap) continuous_swap hp ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨g, rfl⟩

/-- A neighbourhood of the second coordinate pulls back along the graph. -/
theorem pullback {p : E₁ × E₂} (hp : p ∈ graph X Y) {S : Set E₂} (hS : S ∈ 𝓝 p.2) :
    ∃ T ∈ 𝓝 p.1, ∀ r ∈ graph X Y, r.1 ∈ T → r.2 ∈ S := by
  rw [← map_mul_left_nhds_one p.2, mem_map] at hS
  obtain ⟨V, hV, hVS⟩ := Y.basisE _ hS
  obtain ⟨U, hU, hUV⟩ := exists_finer X Y hV
  refine ⟨_, coset_mem_nhds hU p.1, fun r hr hrU => ?_⟩
  have hd : p⁻¹ * r ∈ graph X Y := mul_mem (inv_mem hp) hr
  have h1 : (U : Set E₁) ∈ 𝓝 (p⁻¹ * r).1 := hU.mem_nhds hrU
  have h2 : (fun e => e * (p⁻¹ * r).2⁻¹) ⁻¹' (V : Set E₂) ∈ 𝓝 (p⁻¹ * r).2 :=
    (hV.preimage (continuous_id.mul continuous_const)).mem_nhds (by simp)
  obtain ⟨g, g1, g2⟩ := exists_near hd (prod_mem_nhds h1 h2)
  have g3 : (p⁻¹ * r).2 ∈ V := by simpa using mul_mem (inv_mem g2) (hUV g g1)
  simpa using hVS g3

theorem eq_of_fst_eq {p r : E₁ × E₂} (hp : p ∈ graph X Y) (hr : r ∈ graph X Y)
    (h : p.1 = r.1) : p = r := by
  refine Prod.ext h (by_contra fun hne => ?_)
  obtain ⟨T, hT, hTS⟩ := pullback hp (isOpen_ne.mem_nhds hne)
  exact hTS r hr (h ▸ mem_of_mem_nhds hT) rfl

theorem fst_mem_Khat_iff {p : E₁ × E₂} (hp : p ∈ graph X Y) : p.1 ∈ X.Khat S.one ↔ p.2 ∈ Y.Khat S.one := by
  change X.θ p.1 ∈ X.K S.one ↔ Y.θ p.2 ∈ Y.K S.one
  simp only [Sys.mem_box, comp_eq hp]

variable (X Y)

/-- The first projection from the graph. -/
def fst : graph X Y →* E₁ := (MonoidHom.fst _ _).comp (graph X Y).subtype

theorem isCompact_fst : IsCompact ((X.Khat S.one).comap (fst X Y) : Set (graph X Y)) := by
  rw [Subtype.isCompact_iff]
  have : Subtype.val '' ((X.Khat S.one).comap (fst X Y) : Set (graph X Y)) =
      ((X.Khat S.one : Set E₁) ×ˢ (Y.Khat S.one : Set E₂)) ∩ graph X Y := by
    ext p
    constructor
    · rintro ⟨⟨p, hp⟩, h, rfl⟩
      exact ⟨⟨h, (fst_mem_Khat_iff hp).1 h⟩, hp⟩
    · rintro ⟨⟨h, -⟩, hp⟩
      exact ⟨⟨p, hp⟩, h, rfl⟩
  rw [this]
  exact (X.compact.prod Y.compact).inter_right isClosed_graph

theorem isClosedMap_fst : IsClosedMap (fst X Y) :=
  isClosedMap_of_compact_comap _ (continuous_fst.comp continuous_subtype_val) _ (X.isOpen_Khat S.one)
    (isCompact_fst X Y) fun e => by
      obtain ⟨_, h, g, rfl⟩ := X.dense_ι.inter_open_nonempty _ (isOpen_coset (X.isOpen_Khat S.one) e)
        ⟨e, self_mem_coset _ e⟩
      exact ⟨⟨_, mem_graph g⟩, h⟩

theorem surjective_fst : Function.Surjective (fst X Y) := by
  rw [← Set.range_eq_univ, ← (isClosedMap_fst X Y).isClosed_range.closure_eq]
  refine Set.eq_univ_of_univ_subset (X.dense_ι.closure_range ▸ closure_mono ?_)
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨_, mem_graph g⟩, rfl⟩

/-- The bijection from the graph onto the first completion. -/
noncomputable def fstEquiv : graph X Y ≃* E₁ :=
  MulEquiv.ofBijective (fst X Y) ⟨fun p r h => Subtype.ext (eq_of_fst_eq p.2 r.2 h),
    surjective_fst X Y⟩

/-- The isomorphism between two completions. -/
noncomputable def iso : E₁ ≃* E₂ :=
  (fstEquiv X Y).symm.trans
  (MulEquiv.ofBijective ((MonoidHom.snd _ _).comp (graph X Y).subtype)
    ⟨fun p r h => Subtype.ext (Prod.swap_injective (eq_of_fst_eq (swap_mem p.2) (swap_mem r.2) h)),
      fun y => by
        obtain ⟨p, hp⟩ := surjective_fst Y X y
        exact ⟨⟨_, swap_mem p.2⟩, hp⟩⟩)

theorem iso_mem (e : E₁) : (e, iso X Y e) ∈ graph X Y := by
  have h : ((fstEquiv X Y).symm e).1.1 = e := (fstEquiv X Y).apply_symm_apply e
  have h' : (((fstEquiv X Y).symm e).1.1, iso X Y e) ∈ graph X Y := ((fstEquiv X Y).symm e).2
  rwa [h] at h'

theorem continuous_iso : Continuous (iso X Y) := continuous_iff_continuousAt.2 fun e => by
  intro S hS
  obtain ⟨T, hT, hTS⟩ := pullback (iso_mem X Y e) hS
  exact mem_map.2 (mem_of_superset hT fun x hx => hTS (x, iso X Y x) (iso_mem X Y x) hx)

theorem iso_iso (e : E₁) : iso Y X (iso X Y e) = e :=
  congrArg Prod.snd (eq_of_fst_eq (iso_mem Y X _) (swap_mem (iso_mem X Y e)) rfl)

theorem iso_ι (g : G) : iso X Y (X.ι g) = Y.ι g :=
  congrArg Prod.snd (eq_of_fst_eq (iso_mem X Y _) (mem_graph g) rfl)

/-- Any two completions are isomorphic over `G` and over `G(A_S)`. -/
theorem unique : ∃ f : E₁ ≃ₜ* E₂, (∀ g, f (X.ι g) = Y.ι g) ∧
    ∀ e v, Y.comp v (Y.θ (f e)) = X.comp v (X.θ e) := by
  refine ⟨⟨iso X Y, continuous_iso X Y, ?_⟩, iso_ι X Y, fun e v => (comp_eq (iso_mem X Y e) v).symm⟩
  have : ((iso X Y).symm : E₂ → E₁) = iso Y X :=
    funext fun y => (iso X Y).symm_apply_eq.2 (iso_iso Y X y).symm
  change Continuous ((iso X Y).symm : E₂ → E₁)
  rw [this]; exact continuous_iso Y X

end Unique

end KernelCore.Group
