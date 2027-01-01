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

public import CubicKernel.Base
public import CubicKernel.Moving.Pair

@[expose] public section

/-! # A noncentral quotient of the kernel is moved by infinitely many places -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Mv

noncomputable section

open CubicKernel.Defs Filter Topology CubicKernel.Arith P25
open Classical

set_option linter.style.openClassical false

variable {Z : Setup}

theorem eq_top_of_normal {w : Place} (hw : ¬ Z.Ram w) (H : Subgroup (Z.Gv w)) [H.Normal]
    {α b : Z.Gv w} (hα : α ∈ H) (hb : α * b ≠ b * α) : H = ⊤ := by
  obtain ⟨ψ⟩ := not_isEmpty_iff.1 hw
  let f : SL3 (Kv w) →* Z.Gv w := (modelEquiv ψ).symm.toMonoidHom
  have hf : ∀ g, f (modelEquiv ψ g) = g := fun g ↦ (modelEquiv ψ).symm_apply_apply g
  rcases CubicKernel.Layers.normal_le_center_or_eq_top (H.comap f) with h | h
  · have h1 : modelEquiv ψ α ∈ H.comap f := by rw [Subgroup.mem_comap, hf]; exact hα
    have h2 := congrArg f (Subgroup.mem_center_iff.1 (h h1) (modelEquiv ψ b))
    rw [map_mul, map_mul, hf, hf] at h2
    exact absurd h2.symm hb
  · refine eq_top_iff.2 fun g _ ↦ ?_
    have : f (modelEquiv ψ g) ∈ H := (h ▸ Subgroup.mem_top _ : modelEquiv ψ g ∈ H.comap f)
    rwa [hf] at this

variable (X : Completion Z)

/-- If every place outside a finite set `V` lies in `Z(C/N)`, so does every split place. -/
theorem inZ_of_finite (hX : X.Api) {N : Subgroup X.E} [N.Normal] (hcl : IsClosed (N : Set X.E))
    (V : Finset Place) (hZ : ∀ v ∉ V, X.InZ N v) {v : Place} (hv : ¬ Z.Ram v) (hvV : v ∈ V) :
    X.InZ N v := by
  let W : Set Place := {w | w ∉ V}
  have hvW : v ∉ W := not_not.2 hvV
  let Y := p25 X W hX fun w hw ↦ (hZ w hw).1
  let q := QuotientGroup.mk' N
  have hk : q.ker = N := QuotientGroup.ker_mk' N
  have hcl' : IsClosed (q.ker : Set X.E) := by rw [hk]; exact hcl
  have hL : Y.Lifts q := fun i g ↦ by rw [hk]; exact (hZ i.1 i.2).2 g
  have := normal_H2 hcl' hL
  let q' := QuotientGroup.mk' (Y.H2 q)
  have hk' : q'.ker = Y.H2 q := QuotientGroup.ker_mk' _
  have hcl2 : IsClosed (q'.ker : Set X.E) := by rw [hk']; exact isClosed_H2 hcl'
  obtain ⟨α, hαK, ⟨b, hb⟩, hpair⟩ := exists_pair X hX V hv hvV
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
      exact inK_iff.2 this
    refine ⟨_, he', hlev fun w ↦ inK_iff.2 (hK w), hRc _ htR _ he' (Subgroup.mem_sup_left ?_)⟩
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
  have hnofin := eq_top_of_not_ram hv
  refine ⟨hv, fun g ↦ ?_⟩
  rw [← hk]
  exact exists_lift_of_H2 (X := Y) (q := q) hk' hcl' (X.incl v) (X.comp v) (X.comp_incl v) hpr
    hnofin (exists_lift_of_good (X := Y) (q := q') hcl2 (X.incl v) (X.comp v) (X.comp_incl v)
      hnofin hall) g

/-- **Prasad–Rapinchuk, Theorem 4.3**, for cubic algebras over `ℚ`. -/
theorem moving : Contract.Moving := by
  intro Z hB _ hMP _ X N ⟨_, hNn, hcl⟩ hC hfin
  have hX := (hB.2.2.2 X).2
  let V : Finset Place := (hfin.union (finite_ram' (Z := Z))).toFinset
  have hZ : ∀ v ∉ V, X.InZ N v := fun v hv ↦ by
    simp only [V, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_and, not_not] at hv
    exact hv.1 hv.2
  refine hC (central_of_inZ X hX hMP hcl fun v hv ↦ ?_)
  by_cases hvV : v ∈ V
  · exact inZ_of_finite X hX hcl V hZ hv hvV
  · exact hZ v hvV

end

end CubicKernel.Core.Mv
