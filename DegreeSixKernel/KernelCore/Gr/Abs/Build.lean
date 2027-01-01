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
public import DegreeSixKernel.KernelCore.Gr.Abs.Compl
public import DegreeSixKernel.KernelCore.Gr.Abs.Ext
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Construction of the completion of an adelic system -/

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace KernelCore.Gr.Abs.Sys

open Filter Topology

variable {V L G : Type} {Gv : V → Type} [Group G] [∀ v, Group (Gv v)] (S : Sys V L G Gv)

/-- The finite-index subgroups of `gam one`, viewed in `G`. -/
def Idx : Type := {H : Subgroup G // H ≤ S.gam S.one ∧ H.relIndex (S.gam S.one) ≠ 0}

/-- The disjoint union of the coset spaces. -/
def Pts : Type := Σ H : S.Idx, G ⧸ H.1

instance : MulAction G S.Pts where
  smul g p := (⟨p.1, g • p.2⟩ : Σ H : S.Idx, G ⧸ H.1)
  one_smul p := congrArg (Sigma.mk p.1) (one_smul G p.2)
  mul_smul g h p := congrArg (Sigma.mk p.1) (mul_smul g h p.2)

variable {S}

def pt (H : S.Idx) (q : G ⧸ H.1) : S.Pts := (⟨H, q⟩ : Σ H : S.Idx, G ⧸ H.1)

theorem smul_pt (g : G) (H : S.Idx) (x : G) : g • pt H x = pt H (g * x : G) := rfl

theorem relIndex_gam (P : S.Cpt) (m : L) : (S.gam m).relIndex (S.gam S.one) ≠ 0 := by
  have h : ((S.B m).comap (S.toGA.comp (S.gam S.one).subtype)).FiniteIndex :=
    finiteIndex_comap_of_compact _ (S.isCompact_B P)
      (fun g : S.gam S.one => S.toGA_mem_B.2 g.2) (S.isOpen_B m)
  have e : (S.B m).comap (S.toGA.comp (S.gam S.one).subtype) =
      (S.gam m).subgroupOf (S.gam S.one) := by
    ext g; exact S.toGA_mem_B
  rw [e] at h
  exact h.index_ne_zero

theorem finite_orbit (P : S.Cpt) (p : S.Pts) :
    ((fun g : G => g • p) '' {g | S.toGA g ∈ S.B S.one}).Finite := by
  obtain ⟨H, q⟩ := (p : Σ H : S.Idx, G ⧸ H.1)
  induction q using QuotientGroup.induction_on with | H x => ?_
  obtain ⟨m, hm⟩ := S.B_conj (S.toGA x⁻¹) S.one
  let c : G →* G := (MulAut.conj x⁻¹).toMonoidHom
  have hc : ∀ g, c g = x⁻¹ * g * x := fun g => by simp [c]
  have hle : (S.gam m).map c ≤ S.gam S.one := by
    rintro _ ⟨g, hg, rfl⟩
    have := hm _ (S.toGA_mem_B.2 hg)
    rw [map_inv, inv_inv] at this
    rw [← S.toGA_mem_B, hc, map_mul, map_mul, map_inv]
    exact this
  let M : Subgroup G := H.1.comap c
  have hM : M.relIndex (S.gam S.one) ≠ 0 :=
    Subgroup.relIndex_ne_zero_trans (by
      rw [Subgroup.relIndex_comap]
      exact mt (Subgroup.relIndex_eq_zero_of_le_right hle) H.2.2) (relIndex_gam P m)
  have : Finite (S.gam S.one ⧸ M.subgroupOf (S.gam S.one)) :=
    Subgroup.index_ne_zero_iff_finite.1 hM
  refine (Set.finite_range fun r : S.gam S.one ⧸ M.subgroupOf (S.gam S.one) =>
    pt H ((r.out : G) * x : G)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  let g' : S.gam S.one := ⟨g, S.toGA_mem_B.1 hg⟩
  let r : S.gam S.one ⧸ M.subgroupOf (S.gam S.one) := g'
  refine ⟨r, ?_⟩
  have hr : (r.out)⁻¹ * g' ∈ M.subgroupOf (S.gam S.one) := QuotientGroup.eq.1 r.out_eq
  have hr' : c ((r.out : G)⁻¹ * g) ∈ H.1 := hr
  rw [hc] at hr'
  change pt H _ = g • pt H x
  rw [smul_pt]
  congr 1
  refine QuotientGroup.eq.2 ?_
  simpa [mul_assoc] using hr'

variable (S)

def cdata : CData G S.GA L S.Pts where
  d := S.toGA
  ρ := MulAction.toPermHom G S.Pts
  B := S.B
  inter _ _ := box_inter _ _
  conj := S.B_conj
  i₀ := S.one

variable {S}

theorem good (P : S.Cpt) (hs : S.Approx) : S.cdata.Good where
  basis U hU := (S.mem_nhds_GA U).1 hU
  isOpen := S.isOpen_B
  sep _ h := eq_one_of_forall_box (fun _ _ => extGA) h
  compact := S.isCompact_B P
  dense := S.denseRange_toGA hs
  fin := finite_orbit P

theorem universal (H : Subgroup (S.gam S.one)) (hH : H.FiniteIndex) :
    ∃ U : Subgroup S.cdata.E, IsOpen (U : Set S.cdata.E) ∧
      ∀ g : S.gam S.one, S.cdata.ι' g ∈ U ↔ g ∈ H := by
  let I : S.Idx := ⟨H.map (S.gam S.one).subtype, Subgroup.map_subtype_le _, by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
    exact hH.index_ne_zero⟩
  obtain ⟨U, hU, h⟩ := S.cdata.exists_open_stab (pt I ((1 : G) : G ⧸ I.1))
  refine ⟨U, hU, fun g => (h g).trans ?_⟩
  have : (g : G) ∈ MulAction.stabilizer G ((1 : G) : G ⧸ I.1) ↔ g ∈ H := by
    rw [MulAction.stabilizer_quotient]
    exact Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)
  rw [← this]
  exact ⟨fun e => eq_of_heq (Sigma.mk.inj e).2, fun e => congrArg (pt I) e⟩

theorem t2E (P : S.Cpt) (hs : S.Approx) : T2Space S.cdata.E :=
  have := (good P hs).t2; inferInstance

/-- The completion of the system. -/
def build (P : S.Cpt) (hs : S.Approx) : Ext S S.GA S.cdata.E where
  comp := S.comp
  ext _ _ := extGA
  basisA := S.mem_nhds_GA
  θ := S.cdata.θ
  continuous_θ := (good P hs).continuous_fst.comp continuous_subtype_val
  isOpenMap_θ := (good P hs).open_surj.1
  surjective_θ := (good P hs).open_surj.2
  ι := S.cdata.ι'
  θ_ι _ _ := rfl
  dense_ι := S.cdata.dense_ι'
  compact := (good P hs).isCompact
  basisE := S.cdata.basisE
  universal := universal

end KernelCore.Gr.Abs.Sys
end
