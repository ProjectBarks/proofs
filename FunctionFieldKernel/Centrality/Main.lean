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

public import FunctionFieldKernel.Centrality.Crit
public import FunctionFieldKernel.Centrality.Approx
public import FunctionFieldKernel.Metaplectic.Main

/-!
# Centrality from almost all of a Frobenius class in `Z(C/N)`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

noncomputable section

namespace Centrality

open KernelCore KernelCore.Detect Centrality.P25 KernelCore.Group Inputs Filter Topology
open Classical
open scoped Concrete

variable {Z : Setup} (X : Completion Z)

/-- The data of Proposition 2.5 for a set `W` of split places. -/
def data (hO : OrderApi Z) (hX : X.Api) (W : Set (Place Z.k)) (hW : ∀ v ∈ W, ¬ Z.Ram v) :
    P25 X.E X.A {v : Z.Out // v.1 ∈ W} fun v => Z.Gv v.1.1 where
  θ := X.θ
  surjective_θ := X.surjective_θ
  compact_C := hX.compact_C
  basisE := X.basisE
  pr := projW X W
  pr_pr a := X.ext _ _ fun v => by
    simp only [projW_apply]
    by_cases hv : v.1 ∈ W
    · rw [comp_part_of_mem hv]
    · rw [comp_part_of_notMem hv, comp_part_of_notMem hv]
  commute a b := X.ext _ _ fun v => by
    simp only [projW_apply, map_mul, map_inv]
    by_cases hv : v.1 ∈ W
    · simp only [comp_part_of_mem hv, inv_mul_cancel, mul_one, one_mul]
    · simp only [comp_part_of_notMem hv, mul_one, one_mul]
  incl v := X.incl v.1
  retr v := X.comp v.1
  retr_incl v := X.comp_incl v.1
  pr_incl v g := X.ext _ _ fun w => by
    rw [projW_apply]
    by_cases hw : w.1 ∈ W
    · rw [comp_part_of_mem hw]
    · rw [comp_part_of_notMem hw, X.comp_incl_ne v.1 w fun e => hw (e ▸ v.2)]
  gen _ hH h a := part_mem X W hX hH (fun v hv => h ⟨v, hv⟩) a
  nofin v := noFiniteIndex_of_split (hO.model _ (hW _ v.2)).some

theorem mem_C_of_forall (x : X.E)
    (h : ∀ U : Subgroup X.E, IsOpen (U : Set X.E) → x ∈ X.C ⊔ U) : x ∈ X.C := by
  refine MonoidHom.mem_ker.2 (X.ext _ _ fun w => ?_)
  rw [map_one]
  refine eq_one_of_inK fun n => ?_
  obtain ⟨l, hl⟩ := exists_lev ({w} : Finset Z.Out) fun _ => n
  have hle : X.C ⊔ (Kl X l).comap X.θ ≤ (Kl X l).comap X.θ :=
    sup_le (fun c hc => by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hc]; exact one_mem _) le_rfl
  exact inK_mono (hl w (Finset.mem_singleton_self w))
    (mem_Kl.1 (hle (h _ (isOpen_Khat l))) w)

theorem eq_top_of_normal {w : Place Z.k} (M : MatModel Z w) (H : Subgroup (Z.Gv w))
    [H.Normal] {α : Z.Gv w} (hα : α ∈ H) (hα2 : α * α ≠ 1) : H = ⊤ := by
  have : (H.comap M.e.symm.toMonoidHom).Normal := Subgroup.normal_comap _
  rcases LocalGroup.normal_eq_top_or (H.comap M.e.symm.toMonoidHom) with h | h
  · refine eq_top_iff.2 fun g _ => ?_
    have : M.e g ∈ H.comap M.e.symm.toMonoidHom := h ▸ Subgroup.mem_top _
    simpa using this
  · exfalso
    apply hα2
    apply M.e.injective
    rw [map_mul, map_one]
    rcases h (M.e α) (by simpa using hα) with e | e <;> rw [e] <;> simp

/-- Every split place outside `W` lies in `Z(C/N)`. -/
theorem inZ_of_torus (hB : Bg Z) {N : Subgroup X.E} [N.Normal] (hcl : IsClosed (N : Set X.E))
    {F : Frob Z.k} {P0 V0 : Finset (Place Z.k)} {m : ℕ} (hm : m ≠ 0)
    (hV0 : ∀ v ∈ V0, v ∉ Z.S ∧ ¬ Z.Ram v) (hT : TorusAt Z F P0 V0 m)
    (W : Set (Place Z.k)) (hWr : ∀ v ∈ W, ¬ Z.Ram v) (hZ : ∀ v ∈ W, X.InZ N v)
    (hW : ∀ w, w ∉ W → w ∉ V0 → w ∉ F.places \ (P0 : Set (Place Z.k)))
    (v : Z.Out) (hv : ¬ Z.Ram v.1) (hvW : v.1 ∉ W) : X.InZ N v.1 := by
  let Y := data X hB.ord (hB.grp.2.2.2.2 X) W hWr
  let q := QuotientGroup.mk' N
  have hk : q.ker = N := QuotientGroup.ker_mk' N
  have hcl' : IsClosed (q.ker : Set X.E)  := by rw [hk]; exact hcl
  have hL : Y.Lifts q := fun i g => by
    obtain ⟨_, _, h⟩ := hZ i.1.1 i.2
    rw [hk]; exact h g
  have := normal_H2 hcl' hL
  let q' := QuotientGroup.mk' (Y.H2 q)
  have hk' : q'.ker = Y.H2 q := QuotientGroup.ker_mk' _
  have hcl2 : IsClosed (q'.ker : Set X.E)  := by rw [hk']; exact isClosed_H2 hcl'
  obtain ⟨α, hαK, hα2, hpair⟩ := exists_pair X hB.ord hm hV0 hT W hW v hv hvW
  have M := (hB.ord.model _ hv).some
  have hgood : X.incl v α ∈ good Y q' := by
    intro c hc
    refine exists_lift_of_approx (X := Y) (q := q') hcl2 (mem_C_of_forall X) X.compact
      (X.incl v α) c fun U hU => ?_
    have hU' : IsOpen ((q'.ker ⊔ U : Subgroup X.E) : Set X.E) :=
      Subgroup.isOpen_mono le_sup_right hU
    obtain ⟨R, hR, hRc⟩ := exists_nhds_comm Y X.compact hU' c
    obtain ⟨lev, hlev⟩ := (X.basisA _).1
      ((X.isOpenMap_θ _ hU).mem_nhds ⟨1, U.one_mem, map_one _⟩)
    obtain ⟨t, g, htR, htg, hg⟩ := hpair c hc R hR lev
    obtain ⟨h, hh, he⟩ := pr_mem_map hcl' hL (X.θ (X.ι g))
    have hcomp : ∀ w : Z.Out, X.comp w ((X.incl v α)⁻¹ * X.θ (h⁻¹ * X.ι g)) =
        if w.1 ∈ W then 1 else (X.comp w (X.incl v α))⁻¹ * Z.toLoc w.1 g := fun w => by
      change X.θ h = part X W (X.θ (X.ι g)) at he
      simp only [map_mul, map_inv, he]
      by_cases hw : w.1 ∈ W
      · rw [ite_eq_left hw, comp_part_of_mem hw, inv_mul_cancel,
          X.comp_incl_ne v w fun e => hvW (e ▸ hw), inv_one, one_mul]
      · rw [ite_eq_right hw, comp_part_of_notMem hw, inv_one, one_mul, X.θ_ι]
    have hKl : (X.incl v α)⁻¹ * X.θ (h⁻¹ * X.ι g) ∈ Kl X lev := mem_Kl.2 fun w => by
      rw [hcomp]
      split_ifs with hw
      · exact Group.inK_one _ _
      · exact hg w hw
    have hαK0 : X.incl v α ∈ Group.K0 X := mem_K0.2 fun w => by
      by_cases hw : w = v
      · subst hw; rwa [X.comp_incl]
      · rw [X.comp_incl_ne v w hw]; exact Group.inK_one _ _
    have he' : h⁻¹ * X.ι g ∈ {e : X.E | ∀ v : Z.Out, Z.InK v.1 0 (X.comp v (X.θ e))} :=
      mem_K0.1 (by simpa using mul_mem hαK0 (Kl_le_K0 lev hKl))
    refine ⟨_, he', hlev (mem_Kl.1 hKl), hRc _ htR _ he' (Subgroup.mem_sup_left ?_)⟩
    have hq : q' h = 1 := MonoidHom.mem_ker.1 (by rw [hk']; exact hh)
    rw [comm_mem_ker, map_mul, map_inv, hq, inv_one, one_mul]
    exact (htg.map X.ι).map q'
  have := normal_good Y q'
  have htop := eq_top_of_normal M ((good Y q').comap (X.incl v)) hgood hα2
  have hall : ∀ g, X.incl v g ∈ good Y q' := fun g =>
    (show g ∈ (good Y q').comap (X.incl v) from htop ▸ Subgroup.mem_top g)
  have hpr : ∀ g, Y.pr (X.incl v g) = 1 := fun g => X.ext _ _ fun w => by
    change X.comp w (part X W _) = _
    rw [map_one]
    by_cases hw : w.1 ∈ W
    · rw [comp_part_of_mem hw, X.comp_incl_ne v w fun e => hvW (e ▸ hw)]
    · rw [comp_part_of_notMem hw]
  have hnofin := noFiniteIndex_of_split M
  refine ⟨v.2, hv, fun g => ?_⟩
  rw [← hk]
  exact exists_lift_of_H2 (X := Y) (q := q) hk' hcl' (X.incl v) (X.comp v) (X.comp_incl v) hpr hnofin
    (exists_lift_of_good (X := Y) (q := q') hcl2 (X.incl v) (X.comp v) (X.comp_incl v) hnofin hall) g

/-- **Centrality from almost all of a Frobenius class in `Z(C/N)`.** -/
theorem main (Z : Setup) (hB : Bg Z) (hS : SemiFull Z) (hT : TorusApprox Z) : CentralOfZ Z := by
  intro X N ⟨_, hNn, hcl⟩ F W ⟨hWF, hfin, hWS⟩ hZ
  obtain ⟨V0, m, hm, hV0, hTor⟩ := hT F hfin.toFinset
  have hW : ∀ w, w ∉ W \ (V0 : Set (Place Z.k)) → w ∉ V0 →
      w ∉ F.places \ (hfin.toFinset : Set (Place Z.k)) := by
    rintro w hw hw0 ⟨hwF, hwP⟩
    rw [Set.Finite.coe_toFinset] at hwP
    exact hwP ⟨hwF, fun h => hw ⟨h, hw0⟩⟩
  refine prop25 X {v | ¬ Z.Ram v} hB.ord hB.grp.2.2.2.1 (hB.grp.2.2.2.2 X) hcl
    (fun v hv => hv) (fun v hv => ?_) hS
  by_cases hvW : v.1 ∈ W
  · obtain ⟨_, _, h⟩ := hZ v.1 hvW
    exact h
  · obtain ⟨_, _, h⟩ := inZ_of_torus X hB hcl hm.ne' (fun w hw => ⟨(hV0 w hw).2.1,
      (hV0 w hw).2.2.1⟩) hTor (W \ V0) (fun w hw => (hWS w hw.1).2) (fun w hw => hZ w hw.1)
      hW v hv fun h => hvW h.1
    exact h

end Centrality

end

theorem Centrality.central : Inputs.Contract.Central := fun Z hB hS hL hR hT =>
  ⟨Metaplectic.noCentral Z hB hS.1 hL hR, Centrality.main Z hB hS.2 hT⟩
