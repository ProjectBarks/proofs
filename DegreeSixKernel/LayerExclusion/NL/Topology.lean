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
public import DegreeSixKernel.LayerExclusion.NL.Central
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Topological properties of a nonabelian layer

A nontrivial compact, topologically perfect group with a basis of open subgroups has a continuous quotient that is finite, simple and nonabelian. When the base factor of a layer has open kernel, every factor has open kernel, the group of elements acting trivially on a factor is open, and the kernel `N₂` of the layer is closed.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.NL

open MulAut
open scoped Topology commutatorElement

/-! ### Existence of a simple quotient -/

/-- In a nontrivial finite group some quotient is simple. -/
theorem exists_simple_quotient (Q : Type) [Group Q] [Finite Q] [Nontrivial Q] :
    ∃ (M : Subgroup Q) (_ : M.Normal), IsSimpleGroup (Q ⧸ M) := by
  obtain ⟨M, ⟨hM, hne⟩, hmax⟩ := Set.exists_max_image {M : Subgroup Q | M.Normal ∧ M ≠ ⊤}
    (fun M => Nat.card M) (Set.toFinite _) ⟨⊥, inferInstance, bot_ne_top⟩
  refine ⟨M, hM, ?_⟩
  have : Nontrivial (Q ⧸ M) := QuotientGroup.nontrivial_iff.2 hne
  refine ⟨fun H _ => ?_⟩
  let H' := H.comap (QuotientGroup.mk' M)
  have hmap : H'.map (QuotientGroup.mk' M) = H :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) H
  by_cases htop : H' = ⊤
  · right
    rw [← hmap, htop, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
  · left
    have hle : M ≤ H' := fun x hx => by
      change (x : Q ⧸ M) ∈ H
      rw [(QuotientGroup.eq_one_iff x).2 hx]
      exact one_mem H
    have heq : M = H' := Subgroup.eq_of_le_of_card_ge hle (hmax H' ⟨inferInstance, htop⟩)
    rw [← hmap, ← heq]
    exact (QuotientGroup.map_mk'_self M)

/-- A nontrivial compact topologically perfect group with a proper open subgroup has a
continuous quotient that is finite, simple and nonabelian. -/
theorem exists_open_simple_quotient {C : Type} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] (H : Subgroup C) (hH : IsOpen (H : Set C))
    (hne : H ≠ ⊤) (hperf : (commutator C).topologicalClosure = ⊤) :
    ∃ (Φ : Type) (_ : Group Φ) (_ : Fintype Φ) (_ : IsSimpleGroup Φ) (f : C →* Φ),
      Function.Surjective f ∧ (∃ a b : Φ, a * b ≠ b * a) ∧ IsOpen (f.ker : Set C) := by
  have := H.quotient_finite_of_isOpen hH
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  let N := H.normalCore
  have hN : IsOpen (N : Set C) := N.isOpen_of_isClosed_of_finiteIndex
    (H.normalCore_isClosed (H.isClosed_of_isOpen hH))
  have := N.quotient_finite_of_isOpen hN
  have : Nontrivial (C ⧸ N) := QuotientGroup.nontrivial_iff.2 fun h =>
    hne (top_le_iff.1 (h ▸ H.normalCore_le))
  obtain ⟨M, _, hM⟩ := exists_simple_quotient (C ⧸ N)
  let f : C →* (C ⧸ N) ⧸ M := (QuotientGroup.mk' M).comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective N)
  have hopen : IsOpen (f.ker : Set C) := Subgroup.isOpen_mono (H₁ := N) (fun x hx => by
    change QuotientGroup.mk' M (x : C ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff x).2 hx, map_one]) hN
  refine ⟨(C ⧸ N) ⧸ M, inferInstance, Fintype.ofFinite _, hM, f, hf, ?_, hopen⟩
  by_contra hcon
  push Not at hcon
  have hle : commutator C ≤ f.ker := Subgroup.commutator_le.2 fun a _ b _ => by
    rw [MonoidHom.mem_ker, commutatorElement_def]
    simp only [map_mul, map_inv]
    rw [hcon (f a) (f b)]
    group
  have htop := top_le_iff.1 (hperf ▸ Subgroup.topologicalClosure_minimal _ hle
    (f.ker.isClosed_of_isOpen hopen))
  obtain ⟨a, ha⟩ := exists_ne (1 : (C ⧸ N) ⧸ M)
  obtain ⟨c, rfl⟩ := hf a
  exact ha (show c ∈ f.ker from htop ▸ Subgroup.mem_top c)

/-! ### Openness of the trivializer -/

variable {E A Φ : Type} [Group E] [Group A] [Group Φ] {θ : E →* A}
  [TopologicalSpace E] [IsTopologicalGroup E]

theorem continuous_conjNormal (g : E) : Continuous fun c : θ.ker => conjNormal g c :=
  Continuous.subtype_mk (f := fun c : θ.ker => g * (c : E) * g⁻¹) (by fun_prop) _

theorem continuous_conjNormal₂ :
    Continuous fun p : E × θ.ker => conjNormal p.1 p.2 :=
  Continuous.subtype_mk (f := fun p : E × θ.ker => p.1 * (p.2 : E) * p.1⁻¹) (by fun_prop) _

theorem isOpen_ker_shift (g : E) {f : θ.ker →* Φ} (hf : IsOpen (f.ker : Set θ.ker)) :
    IsOpen ((shift g f).ker : Set θ.ker) :=
  hf.preimage (continuous_conjNormal g⁻¹)

/-- The elements acting trivially on a continuous factor form an open subgroup. -/
theorem isOpen_trivialSub [CompactSpace θ.ker] {f : θ.ker →* Φ}
    (hf : IsOpen (f.ker : Set θ.ker)) : IsOpen (trivialSub f : Set E) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E))
    (P := fun g (c : θ.ker) => conjNormal g c * c⁻¹ ∈ f.ker) fun c _ => by
      have hc : Continuous fun p : E × θ.ker => conjNormal p.1 p.2 * p.2⁻¹ :=
        continuous_conjNormal₂.mul continuous_snd.inv
      refine (hf.preimage hc).mem_nhds ?_
      change conjNormal (1 : E) c * c⁻¹ ∈ f.ker
      simp
  refine Filter.mem_of_superset this fun g hg c => ?_
  have := hg c (Set.mem_univ c)
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  exact this

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem trivialSub_le_stabSub [IsSimpleGroup Φ] (f : θ.ker →* Φ)
    (hf : Function.Surjective f) : trivialSub f ≤ stabSub f hf := fun _ hg => ⟨1, hg⟩

theorem isCompact_fiber (hθ : Function.Surjective θ)
    (hC : IsCompact (θ.ker : Set E)) (x : A) : IsCompact (θ ⁻¹' {x}) := by
  obtain ⟨g, rfl⟩ := hθ x
  convert hC.image (continuous_const_mul g) using 1
  ext h
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe,
    MonoidHom.mem_ker]
  constructor
  · intro hh
    exact ⟨g⁻¹ * h, by simp [hh], by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simp [hc]

namespace Socle

variable [IsSimpleGroup Φ] (L : Socle θ Φ) (hL : IsOpen (L.base.ker : Set θ.ker))
include hL

theorem isOpen_ker_fac (i : L.Idx) : IsOpen ((L.fac i).ker : Set θ.ker) :=
  isOpen_ker_shift _ hL

theorem isClosed_core [T2Space E] (hC : IsCompact (θ.ker : Set E)) :
    IsClosed (L.core : Set E) := by
  have : CompactSpace θ.ker := isCompact_iff_compactSpace.1 hC
  have hcl : IsClosed ((⨅ i : L.Idx, (L.fac i).ker : Subgroup θ.ker) : Set θ.ker) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (L.isOpen_ker_fac hL i)
  exact (hcl.isCompact.image continuous_subtype_val).isClosed

theorem isOpen_stab [CompactSpace θ.ker] [TopologicalSpace A] (hθ : IsOpenMap θ) :
    IsOpen (L.stab : Set A) :=
  hθ _ (Subgroup.isOpen_mono (trivialSub_le_stabSub _ _) (isOpen_trivialSub hL))

theorem eventually_inner [CompactSpace θ.ker] :
    ∀ᶠ g in 𝓝 (1 : E), θ g • L.i₀ = L.i₀ ∧ L.aut g L.i₀ ∈ (conj : Φ →* MulAut Φ).range := by
  have hopen := isOpen_trivialSub (L.isOpen_ker_fac hL L.i₀)
  refine Filter.mem_of_superset (hopen.mem_nhds (one_mem _)) fun g hg => ?_
  have ha : Carries g (L.fac L.i₀) (L.fac L.i₀) (conj (1 : Φ)) := by rw [map_one]; exact hg
  have hs := L.smul_eq_of_actsInner ⟨1, ha⟩
  exact ⟨hs, 1, (L.aut_eq hs ha).symm⟩

end Socle

end LayerExclusion.NL
end
