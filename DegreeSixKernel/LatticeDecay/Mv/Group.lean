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
public import DegreeSixKernel.LatticeDecay.Mv.Comp
public import DegreeSixKernel.KernelCore.Ord.Model
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # A group-theoretic criterion for centrality of a layer

If the places of `W` fix `C/N` and some noncentral element of `G_v` is approximated outside
`W` by elements commuting with points of `Γ` near every point of `C`, then `v` fixes `C/N`.
If this holds at every isotropic place outside `W`, then `C/N` is central. -/

set_option autoImplicit false
set_option linter.all false

namespace LatticeDecay.Mv

noncomputable section

open DegreeSixKernel Filter Topology KernelCore KernelCore.Ord P25
open Classical

variable {Z : Setup}

variable (X : Completion Z)

/-- `α ∈ G_v` is approximated outside `W` by elements commuting with elements of `Γ` near
any point of `C`. -/
def ApproxBy (W : Set Place) (v : Place) (α : Z.Gv v) : Prop :=
  ∀ c ∈ X.C, ∀ R : Subgroup X.E, IsOpen (R : Set X.E) → ∀ m : ℕ, m ≠ 0 →
    ∃ (t : Z.Gamma) (u : Z.G), c⁻¹ * X.ofG t ∈ R ∧ Commute (t : Z.G) u ∧
      ∀ w, w ∉ W → Z.InKn w m ((X.comp w (X.incl v α))⁻¹ * Z.toLoc w u)

/-- At `v` some noncentral integral element is approximated outside `W`. -/
def Reached (W : Set Place) (v : Place) : Prop :=
  ∃ α : Z.Gv v, Z.InK v 0 α ∧ α ∉ Subgroup.center (Z.Gv v) ∧ ApproxBy X W v α

variable {X}

theorem kn_one {x : X.A} : x ∈ X.Kn 1 ↔ ∀ v, Z.InK v 0 (X.comp v x) := by
  simp [Completion.Kn, Setup.InKn]

/-- An adele with prescribed components on a finite set. -/
theorem exists_adele (T : Finset Place) (g : ∀ v, Z.Gv v) :
    ∃ x : X.A, ∀ v, X.comp v x = if v ∈ T then g v else 1 :=
  (X.range _).2 (T.finite_toSet.subset fun v hv => by
    by_contra h
    have h' : v ∉ T := h
    exact hv (by simp only [h', ite_false]; exact inK_one _ _))

/-- Near `c` in `Γ`, with prescribed deep local components. -/
theorem exists_gamma_approx (hX : X.Api) {c : X.E} (hc : c ∈ X.C) {R : Subgroup X.E}
    (hR : IsOpen (R : Set X.E)) : ∃ m₀ : ℕ, m₀ ≠ 0 ∧ ∀ (T : Finset Place) (g : ∀ v, Z.Gv v),
      (∀ v ∈ T, Z.InKn v m₀ (g v)) → ∀ m : ℕ, m ≠ 0 → ∃ t : Z.Gamma, c⁻¹ * X.ofG t ∈ R ∧
        ∀ v ∈ T, Z.InKn v m ((g v)⁻¹ * Z.toLoc v t) := by
  obtain ⟨m₀, hm₀, hsub⟩ := (X.basisA _).1 ((X.isOpenMap_θ _ hR).mem_nhds ⟨1, one_mem R, map_one _⟩)
  refine ⟨m₀, hm₀, fun T g hg m hm => ?_⟩
  obtain ⟨y, hy⟩ := exists_adele (X := X) T g
  obtain ⟨h, hh, rfl⟩ := hsub (show ∀ v, Z.InKn v m₀ (X.comp v y) from fun v => by
    rw [hy]; split_ifs with hv; exacts [hg v hv, inK_one _ _])
  obtain ⟨K, hK, hKo, -⟩ := hX.subgroup m hm
  have hc1 : X.θ c = 1 := hc
  have hpre : c * h ∈ X.preK := by
    change X.θ (c * h) ∈ X.Kn 1
    rw [map_mul, hc1, one_mul, kn_one]
    intro v; rw [hy]; split_ifs with hv
    · exact Ksub_anti (Nat.zero_le _) (hg v hv)
    · exact inK_one _ _
  have hopen : IsOpen {e : X.E | c⁻¹ * e ∈ R ∧ X.θ (h⁻¹ * (c⁻¹ * e)) ∈ K} :=
    (hR.preimage (continuous_const_mul c⁻¹)).inter
      ((hKo.preimage X.continuous_θ).preimage
        (by fun_prop : Continuous fun e : X.E => h⁻¹ * (c⁻¹ * e)))
  obtain ⟨_, ⟨h1, h2⟩, t, rfl⟩ := mem_closure_iff.1 (hX.dense hpre) _ hopen
    ⟨by simpa using hh, by simp⟩
  refine ⟨t, h1, fun v hv => ?_⟩
  have h3 : X.θ (h⁻¹ * (c⁻¹ * X.ofG t)) ∈ X.Kn m := hK ▸ h2
  have := h3 v
  simp only [map_mul, map_inv, hc1, inv_one, one_mul] at this
  rwa [hy, ite_eq_left hv, X.θ_ι] at this

variable (X)

/-- If the places of `W` fix `C/N` and `v` is reached outside `W`, then `v` fixes `C/N`. -/
theorem fixes_of_reached (hX : X.Api) (hL : LocalApi Z)
    {N : Subgroup X.E} [N.Normal] (hcl : IsClosed (N : Set X.E))
    {W : Set Place} (hW : ∀ w ∈ W, ¬ Anisotropic Z.D w ∧ X.Fixes N w) {v : Place}
    (hv : ¬ Anisotropic Z.D v) (hvW : v ∉ W) (hr : Reached X W v) : X.Fixes N v := by
  let Y := p25 X W hX hL.no_finite_index fun w hw ↦ (hW w hw).1
  let q := QuotientGroup.mk' N
  have hk : q.ker = N := QuotientGroup.ker_mk' N
  have hcl' : IsClosed (q.ker : Set X.E) := by rw [hk]; exact hcl
  have hLf : Y.Lifts q := fun i g ↦ by rw [hk]; exact (hW i.1 i.2).2 g
  have := normal_H2 hcl' hLf
  let q' := QuotientGroup.mk' (Y.H2 q)
  have hk' : q'.ker = Y.H2 q := QuotientGroup.ker_mk' _
  have hcl2 : IsClosed (q'.ker : Set X.E) := by rw [hk']; exact isClosed_H2 hcl'
  obtain ⟨α, hαK, hα, hpair⟩ := hr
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
        Ksub Z w (lev.factorization w.prime) := fun w ↦ by
      change X.θ h = part X W (X.θ (X.ι g)) at he
      simp only [map_mul, map_inv, he]
      by_cases hw : w ∈ W
      · rw [comp_part_of_mem hw, inv_mul_cancel,
          X.comp_incl_ne v w fun e ↦ hvW (e ▸ hw), inv_one, one_mul]
        exact one_mem _
      · rw [comp_part_of_notMem hw, inv_one, one_mul, X.θ_ι]
        exact hg w hw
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
  have htop : (good Y q').comap (X.incl v) = ⊤ :=
    (hL.simple v hv _ inferInstance).resolve_left fun h ↦ hα (h hgood)
  have hall : ∀ g, X.incl v g ∈ good Y q' := fun g ↦
    (show g ∈ (good Y q').comap (X.incl v) from htop ▸ Subgroup.mem_top g)
  have hpr : ∀ g, Y.pr (X.incl v g) = 1 := fun g ↦ X.ext _ _ fun w ↦ by
    change X.comp w (part X W _) = _
    rw [map_one]
    by_cases hw : w ∈ W
    · rw [comp_part_of_mem hw, X.comp_incl_ne v w fun e ↦ hvW (e ▸ hw)]
    · rw [comp_part_of_notMem hw]
  have hnofin := hL.no_finite_index v hv
  intro g
  rw [← hk]
  exact exists_lift_of_H2 (X := Y) (q := q) hk' hcl' (X.incl v) (X.comp v) (X.comp_incl v) hpr
    hnofin (exists_lift_of_good (X := Y) (q := q') hcl2 (X.incl v) (X.comp v) (X.comp_incl v)
      hnofin hall) g

/-- **Criterion for centrality.** If the places of `W` are isotropic and fix `C/N`, and every
other isotropic place is reached outside `W`, then `C/N` is central. -/
theorem central_of_reached (hO : OrderApi Z) (hX : X.Api) (hL : LocalApi Z) (hMP : MP Z)
    {N : Subgroup X.E} (hN : X.IsLayer N) {W : Set Place}
    (hW : ∀ w ∈ W, ¬ Anisotropic Z.D w ∧ X.Fixes N w)
    (hr : ∀ v, ¬ Anisotropic Z.D v → v ∉ W → Reached X W v) : X.Central N := by
  obtain ⟨-, hNn, hcl⟩ := hN
  refine central_of_inZ X hX hL.no_finite_index hMP
    (hO.finite_ram.toFinset.filter fun v ↦ Anisotropic Z.D v)
    (fun v ↦ ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2
      ⟨hO.finite_ram.mem_toFinset.2 (ram_of_an' h), h⟩⟩) hcl fun v hv ↦ ?_
  by_cases hvW : v ∈ W
  · exact (hW v hvW).2
  · exact fixes_of_reached X hX hL hcl hW hv hvW (hr v hv hvW)

end

end LatticeDecay.Mv
end
