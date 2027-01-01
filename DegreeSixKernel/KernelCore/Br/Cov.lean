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
public import DegreeSixKernel.KernelCore.Gr.Abs.Topo
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Abstract completions and maps between them -/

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

open KernelCore.Gr.Abs

/-- A completion `E` of `G` over `A`, with compact open subgroup `K` of `A`. -/
structure Cov (G A E : Type) [Group G] [Group A] [TopologicalSpace A] [Group E]
    [TopologicalSpace E] where
  θ : E →* A
  cont : Continuous θ
  isOpenMap : IsOpenMap θ
  surj : Function.Surjective θ
  ι : G →* E
  dense : DenseRange ι
  K : Subgroup A
  isOpen_K : IsOpen (K : Set A)
  compact : IsCompact (K.comap θ : Set E)
  basisA : ∀ U ∈ 𝓝 (1 : A), ∃ H : Subgroup A, IsOpen (H : Set A) ∧ (H : Set A) ⊆ U
  basisE : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U
  univ : ∀ H : Subgroup ((K.comap θ).comap ι), H.FiniteIndex →
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ g : (K.comap θ).comap ι, ι g ∈ U ↔ g ∈ H

/-- Open subgroups form a basis of neighbourhoods of `1`. -/
def HasBasis (E : Type) [Group E] [TopologicalSpace E] : Prop :=
  ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U

section Gen

variable {G E F : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

/-- The closure of a set inside a closed set. -/
theorem mem_of_dense {ι : G →* E} (hd : DenseRange ι) {U : Set E} (hU : IsOpen U) {C : Set E}
    (hC : IsClosed C) (h : ∀ g, ι g ∈ U → ι g ∈ C) {e : E} (he : e ∈ U) : e ∈ C := by
  refine closure_minimal ?_ hC (hd.open_subset_closure_inter hU he)
  rintro _ ⟨h1, g, rfl⟩; exact h g h1

theorem exists_near {ι : G →* E} (hd : DenseRange ι) {U : Subgroup E} (hU : IsOpen (U : Set E))
    (e : E) : ∃ g, (ι g)⁻¹ * e ∈ U := by
  obtain ⟨_, h, g, rfl⟩ := hd.inter_open_nonempty _ (isOpen_coset hU e) ⟨e, self_mem_coset U e⟩
  exact ⟨g, by simpa using inv_mem h⟩

theorem t2_of_basis (hb : HasBasis E) (h : ∀ e : E, (∀ U : Subgroup E, IsOpen (U : Set E) →
    e ∈ U) → e = 1) : T2Space E :=
  IsTopologicalGroup.t2Space_of_one_sep fun x hx ↦ by
    by_contra hne
    push Not at hne
    exact hx (h x fun U hU ↦ hne _ (hU.mem_nhds U.one_mem))

/-- A closed set is the intersection of its thickenings by open subgroups. -/
theorem mem_of_forall_coset (hb : HasBasis E) {C : Set E} (hC : IsClosed C) {e : E}
    (h : ∀ U : Subgroup E, IsOpen (U : Set E) → ∃ c ∈ C, c⁻¹ * e ∈ U) : e ∈ C := by
  by_contra he
  obtain ⟨U, hU, hsub⟩ := hb ((fun u ↦ e * u⁻¹) ⁻¹' Cᶜ)
    ((continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds
      (hC.isOpen_compl.mem_nhds (by simpa using he)))
  obtain ⟨c, hc, hce⟩ := h U hU
  exact hsub hce (by simpa using hc)

/-- Extending a homomorphism from a dense image. -/
theorem exists_ext [T2Space F] (ι : G →* E) (hd : DenseRange ι) (hb : HasBasis E)
    {U₀ : Subgroup E} (hU₀ : IsOpen (U₀ : Set E)) (l : G →* F)
    (hl : ∀ V ∈ 𝓝 (1 : F), ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ g, ι g ∈ U → l g ∈ V)
    {C : Set F} (hC : IsCompact C) (hlC : ∀ g, ι g ∈ U₀ → l g ∈ C) :
    ∃ Φ : E →* F, Continuous Φ ∧ ∀ g, Φ (ι g) = l g := by
  let R := (ι.prod l).range.topologicalClosure
  have hR : ∀ g, (ι g, l g) ∈ R := fun g ↦ Subgroup.le_topologicalClosure _ ⟨g, rfl⟩
  have key : ∀ V : Set F, IsClosed V → ∀ U : Subgroup E, IsOpen (U : Set E) →
      (∀ g, ι g ∈ U → l g ∈ V) → ∀ p ∈ R, p.1 ∈ U → p.2 ∈ V := by
    intro V hV U hU h p hp hpU
    by_contra hn
    obtain ⟨_, ⟨h1, h2⟩, g, rfl⟩ := mem_closure_iff.1 (show p ∈ closure _ from hp) _
      ((hU.preimage continuous_fst).inter (hV.isOpen_compl.preimage continuous_snd)) ⟨hpU, hn⟩
    exact h2 (h g h1)
  have huniq : ∀ y, ((1 : E), y) ∈ R → y = 1 := fun y hy ↦ by
    by_contra hne
    obtain ⟨V, ⟨hV, hVc⟩, hsub⟩ := (closed_nhds_basis (1 : F)).mem_iff.1
      (isOpen_ne.mem_nhds (Ne.symm hne))
    obtain ⟨U, hU, h⟩ := hl V hV
    exact hsub (key V hVc U hU h _ hy U.one_mem) rfl
  have hex : ∀ e : E, ∃ y, (e, y) ∈ R := fun e ↦ by
    obtain ⟨g₀, hg₀⟩ := exists_near hd hU₀ e
    have := isCompact_iff_compactSpace.1 hC
    have hcl : IsClosed (Prod.fst '' ((R : Set (E × F)) ∩ (Set.univ ×ˢ C))) :=
      isClosedMap_fst_of_compactSpace (X := E) (Y := C) _
        ((Subgroup.isClosed_topologicalClosure (ι.prod l).range).preimage
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) |>
        fun h ↦ by
          convert h using 1
          ext x
          constructor
          · rintro ⟨⟨x, y⟩, ⟨h1, -, h2⟩, rfl⟩; exact ⟨(x, ⟨y, h2⟩), h1, rfl⟩
          · rintro ⟨⟨x, y⟩, h1, rfl⟩; exact ⟨(x, y), ⟨h1, trivial, y.2⟩, rfl⟩
    obtain ⟨⟨x, y⟩, ⟨h1, -⟩, h2⟩ := mem_of_dense hd hU₀ hcl
      (fun g hg ↦ ⟨_, ⟨hR g, trivial, hlC g hg⟩, rfl⟩) hg₀
    change x = _ at h2
    subst h2
    exact ⟨l g₀ * y, by simpa using mul_mem (hR g₀) h1⟩
  choose f hf using hex
  have hfe : ∀ e y, (e, y) ∈ R → f e = y := fun e y h ↦ by
    have := huniq _ (by simpa using mul_mem (inv_mem (hf e)) h)
    exact inv_mul_eq_one.1 this
  let Φ : E →* F :=
    { toFun := f
      map_one' := hfe 1 1 R.one_mem
      map_mul' := fun a b ↦ hfe _ _ (mul_mem (hf a) (hf b)) }
  refine ⟨Φ, continuous_of_continuousAt_one Φ fun W hW ↦ ?_, fun g ↦ hfe _ _ (hR g)⟩
  rw [map_one] at hW
  obtain ⟨V, ⟨hV, hVc⟩, hsub⟩ := (closed_nhds_basis (1 : F)).mem_iff.1 hW
  obtain ⟨U, hU, h⟩ := hl V hV
  exact mem_map.2 (mem_of_superset (hU.mem_nhds U.one_mem) fun e he ↦
    hsub (key V hVc U hU h _ (hf e) he))

end Gen

namespace Cov

variable {G A E : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (X : Cov G A E)

/-- The preimage of `K`. -/
abbrev Kh : Subgroup E := X.K.comap X.θ

/-- The arithmetic group. -/
abbrev Γ : Subgroup G := X.Kh.comap X.ι

/-- The kernel. -/
abbrev C : Subgroup E := X.θ.ker

/-- The diagonal map. -/
abbrev d : G →* A := X.θ.comp X.ι

theorem isOpen_Kh : IsOpen (X.Kh : Set E) := X.isOpen_K.preimage X.cont

theorem C_le_Kh : X.C ≤ X.Kh := fun e he ↦ by
  change X.θ e ∈ X.K
  rw [MonoidHom.mem_ker.1 he]; exact one_mem _

theorem isCompact_K : IsCompact (X.K : Set A) := by
  have : (X.K : Set A) = X.θ '' X.Kh := by
    rw [← Subgroup.coe_map, Subgroup.map_comap_eq_self_of_surjective X.surj]
  rw [this]; exact X.compact.image X.cont

theorem isClosedMap [T2Space A] : IsClosedMap X.θ :=
  isClosedMap_of_compact_comap X.θ X.cont _ X.isOpen_K X.compact fun a ↦
    let ⟨e, he⟩ := X.surj a; ⟨e, by simp [he]⟩

theorem isClosed_C [T2Space A] : IsClosed (X.C : Set E) :=
  isClosed_singleton.preimage X.cont

theorem isCompact_C [T2Space A] : IsCompact (X.C : Set E) :=
  X.compact.of_isClosed_subset X.isClosed_C X.C_le_Kh

theorem fin {U : Subgroup E} (hU : IsOpen (U : Set E)) :
    (U.comap (X.ι.comp X.Γ.subtype)).FiniteIndex :=
  finiteIndex_comap_of_compact _ X.compact (fun g : X.Γ ↦ g.2) hU

theorem exists_open_le (X : Cov G A E) {U : Set E} (hU : U ∈ 𝓝 (1 : E)) {V : Subgroup E}
    (hV : IsOpen (V : Set E)) : ∃ H : Subgroup E, IsOpen (H : Set E) ∧ H ≤ V ∧ (H : Set E) ⊆ U :=
  by
  obtain ⟨H, hH, h⟩ := X.basisE U hU
  exact ⟨H ⊓ V, hH.inter hV, inf_le_right, fun _ hx ↦ h hx.1⟩

/-- A finite-index subgroup of `Γ` in the form of a subgroup of `G`. -/
theorem exists_open_of_fin (H : Subgroup G) (hH : (H.subgroupOf X.Γ).FiniteIndex) :
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ U ≤ X.Kh ∧ ∀ g, X.ι g ∈ U ↔ g ∈ X.Γ ∧ g ∈ H := by
  obtain ⟨U, hU, h⟩ := X.univ _ hH
  exact ⟨U ⊓ X.Kh, hU.inter X.isOpen_Kh, inf_le_right, fun g ↦
    ⟨fun hg ↦ ⟨hg.2, (h ⟨g, hg.2⟩).1 hg.1⟩, fun hg ↦ ⟨(h ⟨g, hg.1⟩).2 hg.2, hg.1⟩⟩⟩

/-- The closure of the derived group of the kernel. -/
abbrev D : Subgroup E := ⁅X.C, X.C⁆.topologicalClosure

theorem D_le_C [T2Space A] : X.D ≤ X.C :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _) X.isClosed_C

end Cov

/-! ## Maps between completions -/

section Map

variable {G A E A' E' : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group A'] [TopologicalSpace A']
  [IsTopologicalGroup A'] [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  {X : Cov G A E} {Y : Cov G A' E'} {π : A →* A'}

/-- The map between completions. -/
theorem exists_map [T2Space A'] [T2Space E'] (hc : Continuous π) (hK : ∀ a ∈ X.K, π a ∈ Y.K)
    (hπ : ∀ g, π (X.d g) = Y.d g) :
    ∃ Φ : E →* E', Continuous Φ ∧ (∀ g, Φ (X.ι g) = Y.ι g) ∧ ∀ e, Y.θ (Φ e) = π (X.θ e) := by
  have hΓ : X.Γ ≤ Y.Γ := fun g hg ↦ by
    change Y.d g ∈ Y.K; rw [← hπ]; exact hK _ hg
  obtain ⟨Φ, hΦ, h⟩ := exists_ext X.ι X.dense X.basisE X.isOpen_Kh Y.ι (fun V hV ↦ by
    obtain ⟨W, hW, hsub⟩ := Y.basisE V hV
    have := Y.fin hW
    have hfin : ((W.comap Y.ι).subgroupOf X.Γ).FiniteIndex :=
      inferInstanceAs ((W.comap (Y.ι.comp Y.Γ.subtype)).comap (Subgroup.inclusion hΓ)).FiniteIndex
    obtain ⟨U, hU, -, h⟩ := X.exists_open_of_fin _ hfin
    exact ⟨U, hU, fun g hg ↦ hsub ((h g).1 hg).2⟩) Y.compact fun g hg ↦ hΓ hg
  exact ⟨Φ, hΦ, h, fun e ↦ congrFun (X.dense.equalizer (Y.cont.comp hΦ) (hc.comp X.cont)
    (funext fun g ↦ by simp only [Function.comp, h]; exact (hπ g).symm)) e⟩

/-- A map between completions over `π`. -/
structure Link (X : Cov G A E) (Y : Cov G A' E') (π : A →* A') where
  Φ : E →* E'
  cont : Continuous Φ
  ι_eq : ∀ g, Φ (X.ι g) = Y.ι g
  θ_eq : ∀ e, Y.θ (Φ e) = π (X.θ e)

theorem nonempty_link [T2Space A'] [T2Space E'] (hc : Continuous π)
    (hK : ∀ a ∈ X.K, π a ∈ Y.K) (hπ : ∀ g, π (X.d g) = Y.d g) : Nonempty (Link X Y π) :=
  let ⟨Φ, a, b, c⟩ := exists_map hc hK hπ; ⟨⟨Φ, a, b, c⟩⟩

namespace Link

variable (L : Link X Y π)

theorem C_le : X.C ≤ Y.C.comap L.Φ := fun c hc ↦ by
  rw [Subgroup.mem_comap, MonoidHom.mem_ker, L.θ_eq, MonoidHom.mem_ker.1 hc, map_one]

theorem D_le : X.D ≤ Y.D.comap L.Φ := by
  refine Subgroup.topologicalClosure_minimal _ ?_
    ((Subgroup.isClosed_topologicalClosure _).preimage L.cont)
  rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator]
  have := Subgroup.map_le_iff_le_comap.2 L.C_le
  exact (Subgroup.commutator_mono this this).trans (Subgroup.le_topologicalClosure _)

variable (hW : ∀ H : Subgroup A, (H.subgroupOf π.ker).FiniteIndex → π.ker ≤ H)
  (hK : ∀ a, π a ∈ Y.K → ∃ k ∈ X.K, π k = π a)

include hW in
/-- Modulo an open subgroup, an element over `Y.K` can be moved over any `k₀` with the same
image. -/
theorem exists_approx {V : Subgroup E'} (hV : IsOpen (V : Set E')) {e : E}
    (he : L.Φ e ∈ Y.Kh) {k₀ : A} (hk₀ : π k₀ = π (X.θ e)) :
    ∃ k, X.θ k = k₀ ∧ (L.Φ k)⁻¹ * L.Φ e ∈ V := by
  let W : Subgroup E := π.ker.comap X.θ
  have hWC : ∀ w : W, L.Φ w ∈ Y.Kh := fun w ↦ Y.C_le_Kh (by
    rw [MonoidHom.mem_ker, L.θ_eq]; exact w.2)
  have hfin : (((V.comap L.Φ).map X.θ).subgroupOf π.ker).FiniteIndex := by
    have h1 := finiteIndex_comap_of_compact (L.Φ.comp W.subtype) Y.compact hWC hV
    let p : W →* π.ker := (X.θ.comp W.subtype).codRestrict _ fun w ↦ w.2
    have hp : Function.Surjective p := fun a ↦
      let ⟨e, he⟩ := X.surj a; ⟨⟨e, show X.θ e ∈ π.ker from he ▸ a.2⟩, Subtype.ext he⟩
    have := Subgroup.FiniteIndex.map_of_surjective (V.comap (L.Φ.comp W.subtype)) hp
    refine Subgroup.finiteIndex_of_le (H := (V.comap (L.Φ.comp W.subtype)).map p) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  obtain ⟨u, hu, hue⟩ := hW _ hfin (show k₀⁻¹ * X.θ e ∈ π.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hk₀, inv_mul_cancel])
  exact ⟨e * u⁻¹, by rw [map_mul, map_inv, hue]; group, by simpa using hu⟩

include hW hK in
theorem exists_Kh [T2Space E'] {y : E'} (hy : y ∈ Y.Kh) : ∃ k ∈ X.Kh, L.Φ k = y := by
  refine mem_of_forall_coset Y.basisE (C := L.Φ '' X.Kh) (X.compact.image L.cont).isClosed
    fun V hV ↦ ?_
  obtain ⟨g, hg⟩ := exists_near Y.dense (U := V ⊓ Y.Kh) (hV.inter Y.isOpen_Kh) y
  have hgK : L.Φ (X.ι g) ∈ Y.Kh := by
    rw [L.ι_eq]; simpa using mul_mem hy (inv_mem hg.2)
  obtain ⟨k₀, hk₀, he⟩ := hK (X.θ (X.ι g)) (by rw [← L.θ_eq]; exact hgK)
  obtain ⟨k, hk1, hk⟩ := L.exists_approx hW hV hgK he
  rw [L.ι_eq] at hk
  exact ⟨_, ⟨k, show X.θ k ∈ X.K from hk1 ▸ hk₀, rfl⟩, by simpa using mul_mem hk hg.1⟩

include hW hK in
theorem surj_Φ [T2Space E'] : Function.Surjective L.Φ := fun y ↦ by
  obtain ⟨g, hg⟩ := exists_near Y.dense Y.isOpen_Kh y
  obtain ⟨k, -, hk⟩ := L.exists_Kh hW hK hg
  exact ⟨X.ι g * k, by rw [map_mul, hk, L.ι_eq, mul_inv_cancel_left]⟩

include hW hK in
theorem C_le_map [T2Space A] [T2Space E'] : Y.C ≤ X.C.map L.Φ := fun y hy ↦ by
  obtain ⟨e, he, rfl⟩ := L.exists_Kh hW hK (Y.C_le_Kh hy)
  refine mem_of_forall_coset Y.basisE (C := (X.C.map L.Φ : Set E'))
    (X.isCompact_C.image L.cont).isClosed fun V hV ↦ ?_
  obtain ⟨k, hk1, hk⟩ := L.exists_approx hW hV (Y.C_le_Kh hy) (k₀ := 1) (by rw [map_one, ← L.θ_eq]; exact hy.symm)
  exact ⟨_, ⟨k, hk1, rfl⟩, hk⟩

include hW hK in
theorem D_le_map [T2Space A] [T2Space E'] : Y.D ≤ X.D.map L.Φ := by
  refine Subgroup.topologicalClosure_minimal _ ?_ ((X.isCompact_C.of_isClosed_subset
    (Subgroup.isClosed_topologicalClosure _) X.D_le_C).image L.cont).isClosed
  refine (Subgroup.commutator_mono (L.C_le_map hW hK) (L.C_le_map hW hK)).trans ?_
  rw [← Subgroup.map_commutator]
  exact Subgroup.map_mono (Subgroup.le_topologicalClosure _)

include hW hK in
/-- Centrality modulo `D` passes to `Y`. -/
theorem central (L : Link X Y π) [T2Space A] [T2Space E'] (h : ∀ e, ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ ∈ X.D) :
    ∀ y, ∀ c ∈ Y.C, y * c * y⁻¹ * c⁻¹ ∈ Y.D := fun y c hc ↦ by
  obtain ⟨e, rfl⟩ := L.surj_Φ hW hK y
  obtain ⟨c, hc', rfl⟩ := L.C_le_map hW hK hc
  simpa using L.D_le (h e c hc')

/-- When `π` is injective on the preimage of `Y.K`, `Φ` is injective. -/
theorem inj [T2Space E] [T2Space E'] (hπ : Function.Injective π)
    (hK' : ∀ a, π a ∈ Y.K → a ∈ X.K) : Function.Injective L.Φ := by
  have hΓ : Y.Γ ≤ X.Γ := fun g hg ↦ hK' (X.d g) (by
    change π (X.θ (X.ι g)) ∈ _; rw [← L.θ_eq, L.ι_eq]; exact hg)
  rw [injective_iff_map_eq_one]
  intro e he
  have heK : e ∈ X.Kh := hK' _ (by rw [← L.θ_eq, he, map_one]; exact one_mem _)
  refine mem_of_forall_coset X.basisE (isClosed_singleton (x := (1 : E))) fun U hU ↦ ?_

  have := X.fin hU
  have hfin : ((U.comap X.ι).subgroupOf Y.Γ).FiniteIndex :=
    inferInstanceAs ((U.comap (X.ι.comp X.Γ.subtype)).comap (Subgroup.inclusion hΓ)).FiniteIndex
  obtain ⟨V, hV, -, h⟩ := Y.exists_open_of_fin _ hfin
  refine ⟨1, rfl, ?_⟩
  rw [inv_one, one_mul]
  refine mem_of_dense X.dense (U := (X.Kh ⊓ V.comap L.Φ : Subgroup E))
    (X.isOpen_Kh.inter (hV.preimage L.cont)) (U.isClosed_of_isOpen hU) (fun g hg ↦ ?_)
    ⟨heK, show L.Φ e ∈ V from he ▸ one_mem _⟩
  exact ((h g).1 (L.ι_eq g ▸ hg.2)).2

end Link

end Map

end

end KernelCore.Br
end
