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
public import DegreeSixKernel.KernelCore.Pre
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The abstract completion

For a subgroup `Γ` of a group `G₀` and a homomorphism `f : G₀ →* A` to a topological group,
the completion is the closure of the image of `G₀` in `A × Perm(cosets)`. This file proves
the facts about it that the statement asks for, under hypotheses on `f` and `Γ`.
-/

set_option autoImplicit false

namespace KernelCore.Gr

open DegreeSixKernel DegreeSixKernel.Cosets Filter Topology Set

section Cosets

variable {G₀ : Type} [Group G₀] {Γ : Subgroup G₀}

theorem cosets_smul_mk (g : G₀) (H : {H : Subgroup Γ // H.FiniteIndex})
    (c : G₀ ⧸ H.1.map Γ.subtype) : g • (⟨H, c⟩ : Cosets Γ) = ⟨H, g • c⟩ := rfl

/-- The coset `g H`. -/
def coset (H : Subgroup Γ) [hH : H.FiniteIndex] (g : G₀) : Cosets Γ :=
  ⟨⟨H, hH⟩, (g : G₀ ⧸ H.map Γ.subtype)⟩

theorem smul_coset (H : Subgroup Γ) [H.FiniteIndex] (x g : G₀) :
    x • coset H g = coset H (x * g) := rfl

theorem coset_eq_iff (H : Subgroup Γ) [H.FiniteIndex] {x y : G₀} :
    coset H x = coset H y ↔ ∃ h ∈ H, (h : G₀) = x⁻¹ * y := by
  simp [coset, QuotientGroup.eq]

theorem exists_coset (c : Cosets Γ) :
    ∃ (H : Subgroup Γ) (_ : H.FiniteIndex) (g : G₀), c = coset H g := by
  obtain ⟨⟨H, hH⟩, c⟩ := c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨H, hH, g, rfl⟩

theorem smul_coset_eq_iff (H : Subgroup Γ) [H.FiniteIndex] {x g : G₀} :
    x • coset H g = coset H g ↔ ∃ h ∈ H, (h : G₀) = g⁻¹ * x * g := by
  rw [eq_comm, smul_coset, coset_eq_iff, mul_assoc]

theorem smul_coset_one_eq_iff (H : Subgroup Γ) [H.FiniteIndex] (x : Γ) :
    (x : G₀) • coset H 1 = coset H 1 ↔ x ∈ H := by
  rw [smul_coset_eq_iff]; simp

theorem mem_of_smul_coset_one (H : Subgroup Γ) [H.FiniteIndex] {x : G₀}
    (h : x • coset H 1 = coset H 1) : ∃ y ∈ H, (y : G₀) = x := by
  simpa using (smul_coset_eq_iff H).1 h

@[simp] theorem act_apply (g : G₀) (c : Cosets Γ) : act Γ g c = g • c := rfl

theorem isOpen_fix (c : Cosets Γ) : IsOpen {σ : Perm Γ | σ c = c} :=
  (isOpen_discrete ({c} : Set (Cosets Γ))).preimage (Perm.continuous_iff.1 continuous_id c)

theorem isOpen_perm_eq (c d : Cosets Γ) : IsOpen {σ : Perm Γ | σ c = d} :=
  (isOpen_discrete ({d} : Set (Cosets Γ))).preimage (Perm.continuous_iff.1 continuous_id c)

theorem isClosed_perm_eq (c d : Cosets Γ) : IsClosed {σ : Perm Γ | σ c = d} :=
  (isClosed_discrete ({d} : Set (Cosets Γ))).preimage (Perm.continuous_iff.1 continuous_id c)

/-- A basis of neighbourhoods of `1` in the permutation group. -/
theorem exists_finset_of_mem_nhds {V : Set (Perm Γ)} (hV : V ∈ 𝓝 (1 : Perm Γ)) :
    ∃ s : Finset (Cosets Γ), ∀ σ : Perm Γ, (∀ c ∈ s, σ c = c) → σ ∈ V := by
  classical
  rw [(⟨rfl⟩ : IsInducing (Perm.fn (Γ := Γ))).nhds_eq_comap] at hV
  obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
  rw [nhds_prod_eq] at hW
  obtain ⟨W₁, h₁, W₂, h₂, hW⟩ := mem_prod_iff.1 hW
  rw [nhds_pi, Filter.mem_pi'] at h₁ h₂
  obtain ⟨s₁, t₁, ht₁, hs₁⟩ := h₁
  obtain ⟨s₂, t₂, ht₂, hs₂⟩ := h₂
  refine ⟨s₁ ∪ s₂, fun σ hσ => hWV (hW ⟨hs₁ fun c hc => ?_, hs₂ fun c hc => ?_⟩)⟩
  · change σ c ∈ t₁ c
    rw [hσ c (Finset.mem_union_left _ hc)]; exact mem_of_mem_nhds (ht₁ c)
  · change σ⁻¹ c ∈ t₂ c
    have : σ⁻¹ c = c := σ.symm_apply_eq.2 (hσ c (Finset.mem_union_right _ hc)).symm
    rw [this]; exact mem_of_mem_nhds (ht₂ c)

/-- The stabilizer in `Γ` of a coset. -/
def stab (c : Cosets Γ) : Subgroup Γ := MulAction.stabilizer Γ c

theorem mem_stab {c : Cosets Γ} {x : Γ} : x ∈ stab c ↔ (x : G₀) • c = c := Iff.rfl

/-- `Γ` is commensurated by `G₀`. -/
def Commensurated (Γ : Subgroup G₀) : Prop :=
  ∀ g : G₀, (stab (coset (⊤ : Subgroup Γ) g)).FiniteIndex

/-- The stabilizer of every coset has finite index in `Γ`. -/
theorem Commensurated.finiteIndex (hc : Commensurated Γ) (c : Cosets Γ) :
    (stab c).FiniteIndex := by
  obtain ⟨H, hH, g, rfl⟩ := exists_coset c
  have := hc g
  set T := stab (coset (⊤ : Subgroup Γ) g)
  have hT : ∀ x : T, g⁻¹ * ((x : Γ) : G₀) * g ∈ Γ := fun x => by
    obtain ⟨h, -, e⟩ := (smul_coset_eq_iff ⊤).1 (mem_stab.1 x.2)
    exact e ▸ h.2
  let φ : T →* Γ :=
    { toFun := fun x => ⟨_, hT x⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  have e : (stab (coset H g)).subgroupOf T = H.comap φ := by
    ext x
    rw [Subgroup.mem_subgroupOf, mem_stab, smul_coset_eq_iff, Subgroup.mem_comap]
    exact ⟨fun ⟨h, hh, e⟩ => (Subtype.ext e : h = φ x) ▸ hh, fun h => ⟨φ x, h, rfl⟩⟩
  have h1 : (stab (coset H g)).relIndex T ≠ 0 := by
    rw [Subgroup.relIndex, e]; exact Subgroup.FiniteIndex.index_ne_zero
  have h2 := Subgroup.relIndex_inf_mul_relIndex (stab (coset H g)) T ⊤
  rw [inf_top_eq, Subgroup.relIndex_top_right, Subgroup.relIndex_top_right] at h2
  have h3 : (stab (coset H g) ⊓ T).FiniteIndex :=
    ⟨h2 ▸ mul_ne_zero h1 Subgroup.FiniteIndex.index_ne_zero⟩
  exact Subgroup.finiteIndex_of_le (inf_le_left : stab (coset H g) ⊓ T ≤ _)

theorem Commensurated.finite_orbit (hc : Commensurated Γ) (c : Cosets Γ) :
    (MulAction.orbit Γ c).Finite := by
  have := hc.finiteIndex c
  have : Finite (Γ ⧸ MulAction.stabilizer Γ c) :=
    inferInstanceAs (Finite (Γ ⧸ stab c))
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Γ c).symm)

theorem Commensurated.exists_fix (hc : Commensurated Γ) (s : Finset (Cosets Γ)) :
    ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ x ∈ H, ∀ c ∈ s, (x : G₀) • c = c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, inferInstance, by simp⟩
  | insert c s _ ih =>
    obtain ⟨H, hH, h⟩ := ih
    have := hc.finiteIndex c
    refine ⟨stab c ⊓ H, inferInstance, fun x hx d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    exacts [hx.1, h x hx.2 d hd]

theorem isEmbedding_fn : IsEmbedding (Perm.fn (Γ := Γ)) :=
  ⟨⟨rfl⟩, fun _ _ h => Equiv.ext (congrFun (congrArg Prod.fst h))⟩

theorem isClosed_range_fn : IsClosed (range (Perm.fn (Γ := Γ))) := by
  have : range (Perm.fn (Γ := Γ)) =
      ⋂ c, {p : (Cosets Γ → Cosets Γ) × (Cosets Γ → Cosets Γ) | p.2 (p.1 c) = c} ∩
        {p | p.1 (p.2 c) = c} := by
    ext ⟨p, q⟩
    simp only [mem_range, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    refine ⟨?_, fun h => ⟨⟨p, q, fun c => (h c).1, fun c => (h c).2⟩, rfl⟩⟩
    rintro ⟨σ, hσ⟩ c
    cases hσ
    exact ⟨σ.symm_apply_apply c, σ.apply_symm_apply c⟩
  rw [this]
  have he : Continuous fun p : (Cosets Γ → Cosets Γ) × Cosets Γ => p.1 p.2 :=
    continuous_prod_of_discrete_right.2 fun b => continuous_apply b
  have h1 : ∀ c, Continuous fun p : (Cosets Γ → Cosets Γ) × (Cosets Γ → Cosets Γ) =>
      p.2 (p.1 c) := fun c =>
    he.comp (continuous_snd.prodMk ((continuous_apply c).comp continuous_fst) :
      Continuous fun p : (Cosets Γ → Cosets Γ) × (Cosets Γ → Cosets Γ) => (p.2, p.1 c))
  have h2 : ∀ c, Continuous fun p : (Cosets Γ → Cosets Γ) × (Cosets Γ → Cosets Γ) =>
      p.1 (p.2 c) := fun c =>
    he.comp (continuous_fst.prodMk ((continuous_apply c).comp continuous_snd) :
      Continuous fun p : (Cosets Γ → Cosets Γ) × (Cosets Γ → Cosets Γ) => (p.1, p.2 c))
  exact isClosed_iInter fun c =>
    (isClosed_eq (h1 c) continuous_const).inter (isClosed_eq (h2 c) continuous_const)

/-- The closure of the image of `Γ` in the permutation group is compact. -/
theorem Commensurated.isCompact_closure (hc : Commensurated Γ) :
    IsCompact (closure (act Γ '' (Γ : Set G₀))) := by
  set B : Set ((Cosets Γ → Cosets Γ) × (Cosets Γ → Cosets Γ)) :=
    (univ.pi fun c => MulAction.orbit Γ c) ×ˢ (univ.pi fun c => MulAction.orbit Γ c)
  have hB : IsCompact B :=
    (isCompact_univ_pi fun c => (hc.finite_orbit c).isCompact).prod
      (isCompact_univ_pi fun c => (hc.finite_orbit c).isCompact)
  have hce : IsClosedEmbedding (Perm.fn (Γ := Γ)) := ⟨isEmbedding_fn, isClosed_range_fn⟩
  refine (hce.isCompact_preimage hB).closure_of_subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨fun c _ => ⟨⟨g, hg⟩, rfl⟩, fun c _ => ⟨⟨g⁻¹, inv_mem hg⟩, rfl⟩⟩

end Cosets

section Completion

variable {G₀ A : Type} [Group G₀] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- The diagonal map. -/
def dg' (Γ : Subgroup G₀) (f : G₀ →* A) : G₀ →* A × Perm Γ := f.prod (act Γ)

/-- The completion. -/
abbrev Compl (Γ : Subgroup G₀) (f : G₀ →* A) : Subgroup (A × Perm Γ) :=
  (dg' Γ f).range.topologicalClosure

/-- The hypotheses under which the completion behaves as expected. -/
structure Good (Γ : Subgroup G₀) (f : G₀ →* A) : Prop where
  comm : Commensurated Γ
  coarse : ∀ V ∈ 𝓝 (1 : A), ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ x ∈ H, f x ∈ V

variable {Γ : Subgroup G₀} {f : G₀ →* A}

theorem mem_compl_iff {p : A × Perm Γ} :
    p ∈ Compl Γ f ↔ p ∈ closure (range (dg' Γ f)) := Iff.rfl

theorem dg'_mem (g : G₀) : dg' Γ f g ∈ Compl Γ f := Subgroup.le_topologicalClosure _ ⟨g, rfl⟩

/-- Elements of the completion are approximated on any single coset. -/
theorem exists_approx {p : A × Perm Γ} (hp : p ∈ Compl Γ f) {V : Set A} (hV : V ∈ 𝓝 p.1)
    (c : Cosets Γ) : ∃ g, f g ∈ V ∧ g • c = p.2 c := by
  have : V ×ˢ {σ : Perm Γ | σ c = p.2 c} ∈ 𝓝 p :=
    prod_mem_nhds hV ((isOpen_perm_eq c _).mem_nhds rfl)
  obtain ⟨_, ⟨h1, h2⟩, g, rfl⟩ := mem_closure_iff_nhds.1 (mem_compl_iff.1 hp) _ this
  exact ⟨g, h1, h2⟩

/-- The topology induced on `G₀`. -/
theorem Good.mem_comap_iff (hG : Good Γ f) (U : Set G₀) :
    U ∈ comap (dg' Γ f) (𝓝 1) ↔
      ∃ H : Subgroup Γ, H.FiniteIndex ∧ ((↑) '' (H : Set Γ) : Set G₀) ⊆ U := by
  constructor
  · rintro ⟨W, hW, hWU⟩
    rw [nhds_prod_eq] at hW
    obtain ⟨V, hV, W', hW', hVW⟩ := mem_prod_iff.1 hW
    obtain ⟨H₁, _, h₁⟩ := hG.coarse V hV
    obtain ⟨s, hs⟩ := exists_finset_of_mem_nhds hW'
    obtain ⟨H₂, _, h₂⟩ := hG.comm.exists_fix s
    refine ⟨H₁ ⊓ H₂, inferInstance, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hWU (hVW ⟨h₁ x hx.1, hs _ (h₂ x hx.2)⟩)
  · rintro ⟨H, _, hU⟩
    refine ⟨univ ×ˢ {σ : Perm Γ | σ (coset H 1) = coset H 1},
      prod_mem_nhds univ_mem ((isOpen_fix _).mem_nhds rfl), fun g hg => hU ?_⟩
    exact mem_of_smul_coset_one H hg.2

/-- Every finite-index subgroup of `Γ` is open for the topology induced by `f`. -/
def OpenIn (Γ : Subgroup G₀) (f : G₀ →* A) : Prop :=
  ∀ H : Subgroup Γ, H.FiniteIndex → ∃ V ∈ 𝓝 (1 : A), ∀ x : G₀, f x ∈ V →
    ∃ y ∈ H, (y : G₀) = x

/-- If finite-index subgroups are open for `f`, the kernel is trivial. -/
theorem Good.eq_one_of_openIn (hG : Good Γ f) (ho : OpenIn Γ f) {p : A × Perm Γ}
    (hp : p ∈ Compl Γ f) (h1 : p.1 = 1) : p = 1 := by
  refine Prod.ext h1 (Equiv.ext fun c => ?_)
  have := hG.comm.finiteIndex c
  obtain ⟨V, hV, hVc⟩ := ho (stab c) this
  obtain ⟨g, hg, e⟩ := exists_approx hp (h1 ▸ hV) c
  obtain ⟨y, hy, rfl⟩ := hVc g hg
  exact e.symm.trans hy

/-- The closure of the image of `Γ` in `A × Perm`. -/
theorem Good.isCompact_closure_image (hG : Good Γ f) {K : Set A} (hK : IsCompact K)
    (hKc : IsClosed K) (hf : ∀ g ∈ Γ, f g ∈ K) :
    IsCompact (closure (dg' Γ f '' (Γ : Set G₀))) := by
  refine (hK.prod hG.comm.isCompact_closure).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hKc.prod isClosed_closure))
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨hf g hg, subset_closure ⟨g, hg, rfl⟩⟩

/-- If the kernel is trivial, finite-index subgroups are open for `f`. -/
theorem Good.openIn_of_eq_one [T2Space A] (hG : Good Γ f) {K : Set A} (hK : IsCompact K)
    (hKn : K ∈ 𝓝 (1 : A)) (hf : ∀ g, f g ∈ K ↔ g ∈ Γ)
    (hker : ∀ p ∈ Compl Γ f, p.1 = 1 → p = 1) : OpenIn Γ f := by
  intro H hH
  by_contra! H'
  set C := closure (dg' Γ f '' {g | g ∈ Γ ∧ g • coset H 1 ≠ coset H 1})
  have hC : IsCompact C :=
    (hG.isCompact_closure_image hK hK.isClosed fun g => (hf g).2).of_isClosed_subset
      isClosed_closure (closure_mono (image_mono fun g hg => hg.1))
  have hne : (comap Prod.fst (𝓝 (1 : A)) ⊓ 𝓟 C).NeBot := by
    rw [inf_principal_neBot_iff]
    rintro _ ⟨V, hV, hsub⟩
    obtain ⟨g, hg, hno⟩ := H' (V ∩ K) (inter_mem hV hKn)
    refine ⟨dg' Γ f g, hsub hg.1, subset_closure ⟨g, ⟨(hf g).1 hg.2, fun e => ?_⟩, rfl⟩⟩
    obtain ⟨y, hy, rfl⟩ := mem_of_smul_coset_one H e
    exact hno y hy rfl
  obtain ⟨p, hp, hcl⟩ := hC (f := comap Prod.fst (𝓝 (1 : A)) ⊓ 𝓟 C) inf_le_right
  have hp1 : p.1 = 1 := by
    have : ClusterPt p.1 (𝓝 (1 : A)) :=
      (hcl.mono (inf_le_left.trans le_rfl)).map continuous_fst.continuousAt tendsto_comap
    exact eq_of_nhds_neBot this
  have hpc : p ∈ Compl Γ f := closure_mono (image_subset_range _ _) hp
  have hcl2 : IsClosed {q : A × Perm Γ | q.2 (coset H 1) ≠ coset H 1} :=
    ((isOpen_fix (coset H 1)).preimage continuous_snd).isClosed_compl
  have := closure_minimal (t := {q : A × Perm Γ | q.2 (coset H 1) ≠ coset H 1})
    (by rintro _ ⟨g, hg, rfl⟩; exact hg.2) hcl2 hp
  rw [hker p hpc hp1] at this
  exact this rfl

/-- Surjectivity of the projection. -/
theorem Good.exists_compl [T2Space A] (hG : Good Γ f) {K : Set A} (hK : IsCompact K)
    (hKn : K ∈ 𝓝 (1 : A)) (hf : ∀ g, f g ∈ K ↔ g ∈ Γ) (hd : DenseRange f) (a : A) :
    ∃ p ∈ Compl Γ f, p.1 = a := by
  have key : ∀ b ∈ interior K, ∃ p ∈ Compl Γ f, p.1 = b := by
    intro b hb
    have hcl := ((hG.isCompact_closure_image hK hK.isClosed fun g => (hf g).2).image
      continuous_fst).isClosed
    have : b ∈ Prod.fst '' closure (dg' Γ f '' (Γ : Set G₀)) := by
      rw [← hcl.closure_eq, mem_closure_iff_nhds]
      intro V hV
      obtain ⟨_, ⟨h1, h2⟩, g, rfl⟩ := mem_closure_iff_nhds.1 (hd b) _
        (inter_mem hV (isOpen_interior.mem_nhds hb))
      exact ⟨f g, h1, _, subset_closure ⟨g, (hf g).1 (interior_subset h2), rfl⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := this
    exact ⟨p, closure_mono (image_subset_range _ _) hp, rfl⟩
  have h0 : (1 : A) ∈ interior K := mem_interior_iff_mem_nhds.2 hKn
  have hn : (fun b => b⁻¹ * a) ⁻¹' interior K ∈ 𝓝 a :=
    (isOpen_interior.preimage (continuous_inv.mul continuous_const)).mem_nhds (by simpa using h0)
  obtain ⟨_, hg, g, rfl⟩ := mem_closure_iff_nhds.1 (hd a) _ hn
  obtain ⟨p, hp, e⟩ := key _ hg
  exact ⟨dg' Γ f g * p, mul_mem (dg'_mem g) hp, by rw [Prod.fst_mul, e]; exact mul_inv_cancel_left _ _⟩

end Completion

end KernelCore.Gr
end
