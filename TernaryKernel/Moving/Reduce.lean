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

public import TernaryKernel.Moving.Comp

/-! # Reduction of `Moving` to the existence of commuting pairs -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Mv

noncomputable section

open TernaryKernel Filter Topology CoreLib OrbitLib P25
open Classical

variable {Z : Setup} (X : Completion Z)

/-- Near every element of the kernel there is `t ∈ G(ℚ)` with a commuting `g ∈ G(ℚ)` that is
near a fixed noncentral integral `α` at `v` and near `1` at every other place outside `W`. -/
def Pairs (W : Set Place) (v : Place) : Prop :=
  ∃ α : Z.Gv v, α ∈ Ksub v Z 0 ∧ α ∉ Subgroup.center (Z.Gv v) ∧
    ∀ c ∈ X.C, ∀ R : Subgroup X.E, IsOpen (R : Set X.E) → ∀ n : ℕ, n ≠ 0 →
      ∃ t g : Z.G, c⁻¹ * X.ι t ∈ R ∧ Commute t g ∧
        ∀ w ∉ W, (X.comp w (X.incl v α))⁻¹ * Z.toLoc w g ∈ Ksub w Z (n.factorization w.prime)

/-- If the places of `W` lift and pairs exist at `v ∉ W`, then `v` lifts. -/
theorem lifts_of_pairs (hX : X.Api) (hL : LocSimple Z) (hN : LocNormal Z) {N : Subgroup X.E}
    [N.Normal] (hcl : IsClosed (N : Set X.E)) (W : Set Place) (hZ : ∀ v ∈ W, Lifts N v)
    {v : Place} (hvW : v ∉ W) (hP : Pairs X W v) : Lifts N v := by
  let Y := p25 X W hX hL
  let q := QuotientGroup.mk' N
  have hk : q.ker = N := QuotientGroup.ker_mk' N
  have hcl' : IsClosed (q.ker : Set X.E) := by rw [hk]; exact hcl
  have hLf : Y.Lifts q := fun i g ↦ by rw [hk]; exact hZ i.1 i.2 g
  have := normal_H2 hcl' hLf
  let q' := QuotientGroup.mk' (Y.H2 q)
  have hk' : q'.ker = Y.H2 q := QuotientGroup.ker_mk' _
  have hcl2 : IsClosed (q'.ker : Set X.E) := by rw [hk']; exact isClosed_H2 hcl'
  obtain ⟨α, hαK, hα, hpair⟩ := hP
  have hgood : X.incl v α ∈ good Y q' := by
    intro c hc
    refine exists_lift_of_approx (X := Y) (q := q') hcl2 mem_C_of_forall X.compact
      (X.incl v α) c fun U hU ↦ ?_
    have hU' : IsOpen ((q'.ker ⊔ U : Subgroup X.E) : Set X.E) :=
      Subgroup.isOpen_mono le_sup_right hU
    obtain ⟨R, hR, hRc⟩ := exists_nhds_comm Y X.compact hU' c
    obtain ⟨lev, hlev0, hlev⟩ := (X.basisA _).1
      ((X.isOpenMap_θ _ hU).mem_nhds ⟨1, U.one_mem, map_one _⟩)
    obtain ⟨t, g, htR, htg, hg⟩ := hpair c hc R hR lev hlev0
    obtain ⟨h, hh, he⟩ := pr_mem_map hcl' hLf (X.θ (X.ι g))
    have hK : ∀ w, X.comp w ((X.incl v α)⁻¹ * X.θ (h⁻¹ * X.ι g)) ∈
        Ksub w Z (lev.factorization w.prime) := fun w ↦ by
      change X.θ h = part X W (X.θ (X.ι g)) at he
      simp only [map_mul, map_inv, he]
      by_cases hw : w ∈ W
      · rw [comp_part_of_mem hw, inv_mul_cancel,
          X.comp_incl_ne v w fun e ↦ hvW (e ▸ hw), inv_one, one_mul]
        exact one_mem _
      · rw [comp_part_of_notMem hw, inv_one, one_mul, X.θ_ι]
        exact hg w hw
    have hαK0 : ∀ w, X.comp w (X.incl v α) ∈ Ksub w Z 0 := fun w ↦ by
      by_cases hw : w = v
      · subst hw; rwa [X.comp_incl]
      · rw [X.comp_incl_ne v w hw]; exact one_mem _
    have he' : h⁻¹ * X.ι g ∈ {e : X.E | ∀ v, Z.InK v 0 (X.comp v (X.θ e))} := fun w ↦ by
      have := mul_mem (hαK0 w) (Ksub_anti (Nat.zero_le _) (hK w))
      rw [← map_mul, mul_inv_cancel_left] at this
      exact this
    refine ⟨_, he', hlev fun w ↦ hK w, hRc _ htR _ he' (Subgroup.mem_sup_left ?_)⟩
    have hq : q' h = 1 := MonoidHom.mem_ker.1 (by rw [hk']; exact hh)
    rw [comm_mem_ker, map_mul, map_inv, hq, inv_one, one_mul]
    exact (htg.map X.ι).map q'
  have := normal_good Y q'
  have htop := hN v ((good Y q').comap (X.incl v)) inferInstance α hgood hα
  have hall : ∀ g, X.incl v g ∈ good Y q' := fun g ↦
    (show g ∈ (good Y q').comap (X.incl v) from htop ▸ Subgroup.mem_top g)
  have hpr : ∀ g, Y.pr (X.incl v g) = 1 := fun g ↦ X.ext _ _ fun w ↦ by
    change X.comp w (part X W _) = _
    rw [map_one]
    by_cases hw : w ∈ W
    · rw [comp_part_of_mem hw, X.comp_incl_ne v w fun e ↦ hvW (e ▸ hw)]
    · rw [comp_part_of_notMem hw]
  intro g
  rw [← hk]
  exact exists_lift_of_H2 (X := Y) (q := q) hk' hcl' (X.incl v) (X.comp v) (X.comp_incl v) hpr
    (hL v) (exists_lift_of_good (X := Y) (q := q') hcl2 (X.incl v) (X.comp v) (X.comp_incl v)
      (hL v) hall) g

theorem lifts_p (N : Subgroup X.E) : Lifts N Z.p := fun g ↦ by
  have hg : g = 1 := Subtype.ext (Subgroup.mem_bot.1 (Z.GvS_p.le g.2))
  refine ⟨1, by rw [hg, map_one, map_one], fun c _ ↦ ?_⟩
  simpa [commElt] using N.one_mem

/-- `Moving` follows from the existence of pairs. -/
theorem moving_of_pairs (hP : ∀ (X : Completion Z), X.Api → ∀ (W : Set Place) (B : Finset Place),
    (∀ w ∉ B, Z.Adm w → w ∈ W) → ∀ v, v ≠ Z.p → v ∉ W → Pairs X W v) (hB : Contract.Base Z)
    (hL : LocSimple Z) (hN : LocNormal Z) (hMP : MP Z) : Moving Z := by
  intro X N ⟨_, hNn, hcl⟩ hC hfin
  have hX := (hB.2.2.2 X).2
  let W : Set Place := {w | X.InZ N w}
  refine hC (central_of_lifts X hX hL hMP hcl fun v ↦ ?_)
  by_cases hvW : v ∈ W
  · exact hvW.2
  by_cases hv : v = Z.p
  · subst hv; exact lifts_p X N
  refine lifts_of_pairs X hX hL hN hcl W (fun w hw ↦ hw.2) hvW
    (hP X hX W hfin.toFinset (fun w hw ha ↦ ?_) v hv hvW)
  by_contra h
  exact hw (hfin.mem_toFinset.2 ⟨ha, h⟩)

end

end TorusLib.Mv
