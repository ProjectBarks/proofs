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

public import OddDegreeKernel.Moving.Pair
public import OddDegreeKernel.Orders.Model
import all OddDegreeKernel.Moving.Pair
import all OddDegreeKernel.Orders.Model

/-! # A noncentral quotient of the kernel is moved by infinitely many places -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Mv

noncomputable section

open OddDegreeKernel Filter Topology Inputs LayerPart.Ord P25
open Classical

variable {Z : Setup}

theorem eq_top_of_normal {w : Place} (hw : ¬ Anisotropic Z.D w) (H : Subgroup (Z.Gv w))
    [H.Normal] {α b : Z.Gv w} (hα : α ∈ H) (hb : α * b ≠ b * α) : H = ⊤ := by
  obtain ⟨_, _, _, _, h3, ⟨φ⟩⟩ := LayerPart.Loc.exists_elE hw
  rcases LayerPart.Loc.simple_of_equiv φ (fun N _ ↦ LayerPart.Loc.el_simple h3 N) H ‹_› with h | h
  · exact absurd (Subgroup.mem_center_iff.1 (h hα) b).symm hb
  · exact h

variable (X : Completion Z)

/-- If every place outside a finite set `V` lies in `Z(C/N)`, then every element of `G_v`
at an isotropic place `v` has a lift centralizing `C/N`. -/
theorem inZ_of_finite (hX : X.Api) (hA : StrongApprox Z) (hI : Isotropic Z)
    {N : Subgroup X.E} [N.Normal] (hcl : IsClosed (N : Set X.E))
    (V : Finset Place) (hZ : ∀ v ∉ V, X.InZ N v) {v : Place} (hv : ¬ Anisotropic Z.D v)
    (hvV : v ∈ V) :
    ∀ g : Z.Gv v, ∃ e : X.E, X.θ e = X.incl v g ∧ ∀ c ∈ X.C, commElt e c ∈ N := by
  let W : Set Place := {w | w ∉ V}
  have hvW : v ∉ W := not_not.2 hvV
  let Y := p25 X W hX hI fun w hw h ↦ (hZ w hw).1 (ram_of_an' h)
  let q := QuotientGroup.mk' N
  have hk : q.ker = N := QuotientGroup.ker_mk' N
  have hcl' : IsClosed (q.ker : Set X.E) := by rw [hk]; exact hcl
  have hL : Y.Lifts q := fun i g ↦ by rw [hk]; exact (hZ i.1 i.2).2 g
  have := normal_H2 hcl' hL
  let q' := QuotientGroup.mk' (Y.H2 q)
  have hk' : q'.ker = Y.H2 q := QuotientGroup.ker_mk' _
  have hcl2 : IsClosed (q'.ker : Set X.E) := by rw [hk']; exact isClosed_H2 hcl'
  obtain ⟨α, hαK, ⟨b, hb⟩, hpair⟩ := exists_pair X hX hA V hv hvV
  have hgood : X.incl v α ∈ good Y q' := by
    intro c hc
    refine exists_lift_of_approx (X := Y) (q := q') hcl2 mem_C_of_forall X.compact
      (X.incl v α) c fun U hU ↦ ?_
    have hU' : IsOpen ((q'.ker ⊔ U : Subgroup X.E) : Set X.E) :=
      Subgroup.isOpen_mono le_sup_right hU
    obtain ⟨R, hR, hRc⟩ := exists_nhds_comm Y X.compact hU' c
    obtain ⟨lev, -, hlev⟩ := (X.basisA _).1
      ((X.isOpenMap_θ _ hU).mem_nhds ⟨1, U.one_mem, map_one _⟩)
    obtain ⟨t, g, htR, htg, hg⟩ := hpair c hc R hR (V.sup fun w ↦ lev.factorization w.prime)
    obtain ⟨h, hh, he⟩ := pr_mem_map hcl' hL (X.θ (X.ι g))
    have hK : ∀ w, X.comp w ((X.incl v α)⁻¹ * X.θ (h⁻¹ * X.ι g)) ∈
        Ksub Z w (lev.factorization w.prime) := fun w ↦ by
      change X.θ h = part X W (X.θ (X.ι g)) at he
      simp only [map_mul, map_inv, he]
      by_cases hw : w ∈ W
      · rw [comp_part_of_mem hw, inv_mul_cancel,
          X.comp_incl_ne v w fun e ↦ hvW (e ▸ hw), inv_one, one_mul]
        exact one_mem _
      · rw [comp_part_of_notMem hw, inv_one, one_mul, X.θ_ι]
        exact Ksub_anti (Finset.le_sup (f := fun w : Place ↦ lev.factorization w.prime)
          (not_not.1 hw)) (hg w (not_not.1 hw))
    have hαK0 : ∀ w, X.comp w (X.incl v α) ∈ Ksub Z w 0 := fun w ↦ by
      by_cases hw : w = v
      · subst hw; rwa [X.comp_incl]
      · rw [X.comp_incl_ne v w hw]; exact one_mem _
    have he' : h⁻¹ * X.ι g ∈ {e : X.E | ∀ v, Z.InK v 0 (X.comp v (X.θ e))} := fun w ↦ by
      have := mul_mem (hαK0 w) (Ksub_anti (Nat.zero_le _) (hK w))
      rw [← map_mul, mul_inv_cancel_left] at this
      exact mem_Ksub.1 this
    refine ⟨_, he', hlev fun w ↦ mem_Ksub.1 (hK w), hRc _ htR _ he' (Subgroup.mem_sup_left ?_)⟩
    have hq : q' h = 1 := MonoidHom.mem_ker.1 (by rw [hk']; exact hh)
    rw [comm_mem_ker, map_mul, map_inv, hq, inv_one, one_mul]
    exact (htg.map X.ι).map q'
  have := normal_good Y q'
  have htop := eq_top_of_normal hv ((good Y q').comap (X.incl v)) hgood hb
  have hall : ∀ g, X.incl v g ∈ good Y q' := fun g ↦
    (show g ∈ (good Y q').comap (X.incl v) from htop ▸ Subgroup.mem_top g)
  have hpr : ∀ g, Y.pr (X.incl v g) = 1 := fun g ↦ X.ext _ _ fun w ↦ by
    change X.comp w (part X W _) = _
    rw [map_one]
    by_cases hw : w ∈ W
    · rw [comp_part_of_mem hw, X.comp_incl_ne v w fun e ↦ hvW (e ▸ hw)]
    · rw [comp_part_of_notMem hw]
  have hnofin := hI v hv
  intro g
  rw [← hk]
  exact exists_lift_of_H2 (X := Y) (q := q) hk' hcl' (X.incl v) (X.comp v) (X.comp_incl v) hpr
    hnofin (exists_lift_of_good (X := Y) (q := q') hcl2 (X.incl v) (X.comp v) (X.comp_incl v)
      hnofin hall) g

/-- **Prasad–Rapinchuk, Theorem 4.3**, for algebras of odd degree over `ℚ`. -/
theorem moving' : Contract.Moving := by
  intro Z hB _ hI hMP _ _ X N ⟨_, hNn, hcl⟩ hC hfin
  have hX := (hB.2.2.2 X).2
  let V : Finset Place := (hfin.union hB.1.finite_ram).toFinset
  have hZ : ∀ v ∉ V, X.InZ N v := fun v hv ↦ by
    simp only [V, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_and, not_not] at hv
    exact hv.1 hv.2
  refine hC (central_of_inZ X hX hI hMP (V.filter fun v ↦ Anisotropic Z.D v)
    (fun v ↦ ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2
      ⟨Set.Finite.mem_toFinset _ |>.2 (Or.inr (ram_of_an' h)), h⟩⟩) hcl fun v hv ↦ ?_)
  by_cases hvV : v ∈ V
  · exact inZ_of_finite X hX hB.2.1 hI hcl V hZ hv hvV
  · exact (hZ v hvV).2

end

end CountPart.Mv
