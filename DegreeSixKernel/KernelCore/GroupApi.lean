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
public import DegreeSixKernel.KernelCore.Gr.Local
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Existence and basic properties of the completion
-/

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace KernelCore.Gr

open DegreeSixKernel KernelCore Filter Topology
open Abs

noncomputable section

/-! ### Transport along an equality of subgroups -/

section Transport

variable {G : Type} [Group G] {A B : Subgroup G}

theorem transport_csp {L : Type} (h : A = B) (C : L → G → Prop)
    (H' : ∀ H : Subgroup A, H.FiniteIndex → ∃ m, ∀ g : A, C m g → g ∈ H) :
    ∀ H : Subgroup B, H.FiniteIndex → ∃ m, ∀ g : B, C m g → g ∈ H := by
  subst h; exact H'

theorem transport_univ {E : Type} [Group E] (h : A = B) (ι : G → E) (P : Subgroup E → Prop)
    (H' : ∀ H : Subgroup A, H.FiniteIndex →
      ∃ U : Subgroup E, P U ∧ ∀ g : A, ι g ∈ U ↔ g ∈ H) :
    ∀ H : Subgroup B, H.FiniteIndex → ∃ U : Subgroup E, P U ∧ ∀ g : B, ι g ∈ U ↔ g ∈ H := by
  subst h; exact H'

end Transport

variable {Z : Setup} {hO : OrderApi Z}

theorem csp_iff : (sys Z hO).CSP ↔ Z.CSP := by
  constructor
  · intro h H hH
    obtain ⟨l, hl⟩ := transport_csp (gamma_eq hO).symm (fun l g => g ∈ (sys Z hO).gam l) h H hH
    exact ⟨l.1, Nat.one_le_iff_ne_zero.2 l.2, fun g hg => hl g ((mem_gam_iff (hO := hO) l g).2 hg)⟩
  · intro h
    refine transport_csp (gamma_eq hO) (fun l g => g ∈ (sys Z hO).gam l) fun H hH => ?_
    obtain ⟨n, hn, hl⟩ := h H hH
    exact ⟨⟨n, Nat.one_le_iff_ne_zero.1 hn⟩, fun g hg => hl g ((mem_gam_iff (hO := hO) ⟨n, Nat.one_le_iff_ne_zero.1 hn⟩ g).1 hg)⟩

theorem approx_sys (hs : StrongApprox Z) : (sys Z hO).Approx := fun T g n =>
  let ⟨x, h1, h2⟩ := hs T g n.1 n.2
  ⟨x, fun v hv => mem_sysK.2 (h1 v hv), fun v hv => mem_sysK1.2 (h2 v hv)⟩

theorem coe_box {A : Type} [Group A] (c : ∀ v, A →* Z.Gv v) (n : Lev) :
    ((sys Z hO).box c n : Set A) = {x | ∀ v, Z.InKn v n.1 (c v x)} :=
  Set.ext fun _ => Sys.mem_box.trans (forall_congr' fun _ => mem_sysK)

theorem mem_box_iff {A : Type} [Group A] {c : ∀ v, A →* Z.Gv v} {n : Lev} {x : A} :
    x ∈ (sys Z hO).box c n ↔ ∀ v, Z.InKn v n.1 (c v x) :=
  Sys.mem_box.trans (forall_congr' fun _ => mem_sysK)

theorem basis_iff {A : Type} [Group A] (c : ∀ v, A →* Z.Gv v) (U : Set A) :
    (∃ n, ((sys Z hO).box c n : Set A) ⊆ U) ↔
      ∃ n : ℕ, n ≠ 0 ∧ {x : A | ∀ v, Z.InKn v n (c v x)} ⊆ U :=
  ⟨fun ⟨n, h⟩ => ⟨n.1, n.2, coe_box c n ▸ h⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, (coe_box c _) ▸ h⟩⟩

theorem coe_comap_box {A E : Type} [Group A] [Group E] (c : ∀ v, A →* Z.Gv v) (θ : E →* A) :
    (((sys Z hO).box c (sys Z hO).one).comap θ : Set E) =
      {e | ∀ v, Z.InK v 0 (c v (θ e))} :=
  Set.ext fun _ => Sys.mem_box.trans (forall_congr' fun _ => mem_sysK1)

theorem set_bad (f : ∀ v, Z.Gv v) :
    {v | f v ∉ (sys Z hO).K v (sys Z hO).one} = {v : Place | ¬ Z.InK v 0 (f v)} :=
  Set.ext fun _ => not_congr mem_sysK1

variable (hO) in
/-- The completion built from strong approximation. -/
def build (hs : StrongApprox Z) : Completion Z where
  A := (sys Z hO).GA
  comp := (sys Z hO).comp
  incl := (sys Z hO).incl
  comp_incl := (sys Z hO).comp_incl
  comp_incl_ne _ _ h := (sys Z hO).comp_incl_ne h
  ext _ _ := Sys.extGA
  range f := by rw [← set_bad (hO := hO)]; exact (sys Z hO).rangeGA f
  basisA U := ((sys Z hO).mem_nhds_GA U).trans (basis_iff _ U)
  E := (sys Z hO).cdata.E
  t2E := Sys.t2E (cpt Z hO) (approx_sys hs)
  θ := ((sys Z hO).build (cpt Z hO) (approx_sys hs)).θ
  continuous_θ := ((sys Z hO).build (cpt Z hO) (approx_sys hs)).continuous_θ
  isOpenMap_θ := ((sys Z hO).build (cpt Z hO) (approx_sys hs)).isOpenMap_θ
  surjective_θ := ((sys Z hO).build (cpt Z hO) (approx_sys hs)).surjective_θ
  ι := ((sys Z hO).build (cpt Z hO) (approx_sys hs)).ι
  θ_ι _ _ := rfl
  dense_ι := ((sys Z hO).build (cpt Z hO) (approx_sys hs)).dense_ι
  compact := by
    rw [← coe_comap_box (hO := hO)]
    exact ((sys Z hO).build (cpt Z hO) (approx_sys hs)).compact
  basisE := ((sys Z hO).build (cpt Z hO) (approx_sys hs)).basisE
  universal := transport_univ (gamma_eq hO).symm (sys Z hO).cdata.ι'
    (fun U : Subgroup (sys Z hO).cdata.E => IsOpen (U : Set (sys Z hO).cdata.E))
    ((sys Z hO).build (cpt Z hO) (approx_sys hs)).universal

variable (hO) in
/-- Any completion, viewed over the abstract system. -/
def toExt (X : Completion Z) : Ext (sys Z hO) X.A X.E where
  comp := X.comp
  ext := X.ext
  basisA U := (X.basisA U).trans (basis_iff _ U).symm
  θ := X.θ
  continuous_θ := X.continuous_θ
  isOpenMap_θ := X.isOpenMap_θ
  surjective_θ := X.surjective_θ
  ι := X.ι
  θ_ι := X.θ_ι
  dense_ι := X.dense_ι
  compact := by rw [coe_comap_box]; exact X.compact
  basisE := X.basisE
  universal := transport_univ (gamma_eq hO) X.ι
    (fun U : Subgroup X.E => IsOpen (U : Set X.E)) X.universal

theorem mem_Kn_iff (hO : OrderApi Z) {X : Completion Z} {n : Lev} {x : X.A} :
    x ∈ X.Kn n.1 ↔ x ∈ (toExt hO X).K n := (mem_box_iff (c := X.comp)).symm

theorem api (hO : OrderApi Z) (X : Completion Z) : X.Api where
  mem_gamma g := by
    change _ ↔ X.θ (X.ι g) ∈ X.Kn lev1.1
    rw [mem_Kn_iff hO, gamma_eq hO]
    exact ((toExt hO X).ι_mem_Khat).symm
  mem_cong n hn g := by
    change _ ↔ X.θ (X.ι g) ∈ X.Kn (⟨n, hn⟩ : Lev).1
    rw [mem_Kn_iff hO]
    exact (mem_gam_iff (hO := hO) ⟨n, hn⟩ g).symm.trans ((toExt hO X).ι_mem_Khat).symm
  subgroup n hn := ⟨(toExt hO X).K ⟨n, hn⟩, coe_box _ _, (toExt hO X).isOpen_K _,
    fun c hc h hh => Sys.conj_mem_box ((mem_Kn_iff hO (n := lev1)).1 hc) hh⟩
  dense e he := by
    have he' : e ∈ (toExt hO X).Khat (sys Z hO).one := (mem_Kn_iff hO (n := lev1)).1 he
    refine closure_mono ?_ ((toExt hO X).dense_gam _ he')
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨g, (gamma_eq hO).ge hg⟩, rfl⟩
  compact_C := (toExt hO X).compact_C
  closed_θ := (toExt hO X).closed_θ
  tail U hU := by
    obtain ⟨T, hT⟩ := (toExt hO X).tail U hU
    exact ⟨T, fun x hx => hT x (fun v hv => (hx v).2 hv) fun v _ => mem_sysK1.2 (hx v).1⟩
  commute v g x hx := (toExt hO X).commute_of_disjoint fun w => by
    by_cases h : w = v
    · subst h; exact Or.inr hx
    · exact Or.inl (X.comp_incl_ne v w h g)

end

end KernelCore.Gr

namespace KernelCore

open Gr

/-- The completion exists and its kernel detects the congruence subgroup property. -/
theorem groupApi : KernelCore.Contract.GroupApi := fun _ hO hs =>
  ⟨⟨build hO hs⟩, fun X => ⟨(toExt hO X).C_eq_bot_iff.trans csp_iff, api hO X⟩⟩

end KernelCore
end
