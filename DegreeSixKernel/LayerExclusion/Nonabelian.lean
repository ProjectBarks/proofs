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
public import DegreeSixKernel.LayerExclusion.NL.Bound
public import DegreeSixKernel.LayerExclusion.L.Unif
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Exclusion of nonabelian layers. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open LayerExclusion.L
open scoped commutatorElement

variable {Z : Setup}

namespace L

/-- A nontrivial `C₀` has a proper open subgroup. -/
theorem Ctx.exists_open_ne_top (W : Ctx Z) (hC : W.X.C0 ≠ ⊥) :
    ∃ H : Subgroup W.X.C0, IsOpen (H : Set W.X.C0) ∧ H ≠ ⊤ := by
  obtain ⟨c, hc⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hC
  have hc' : (1 : W.X.E) ∈ ({(c : W.X.E)}ᶜ : Set W.X.E) := fun h => hc (Subtype.ext h.symm)
  obtain ⟨H, hH, hsub⟩ := W.X.basisE _ (isOpen_compl_singleton.mem_nhds hc')
  refine ⟨H.subgroupOf W.X.C0, Subgroup.subgroupOf_isOpen _ _ hH, fun h => ?_⟩
  exact hsub (show c ∈ H.subgroupOf W.X.C0 from h ▸ Subgroup.mem_top c) rfl

theorem Ctx.topPerfect (W : Ctx Z) (h : W.X.C0Perfect) :
    (commutator W.X.C0).topologicalClosure = ⊤ := by
  refine top_unique fun c _ => ?_
  set M := (commutator W.X.C0).topologicalClosure
  have hcl : IsClosed ((M.map W.X.C0.subtype : Subgroup W.X.E) : Set W.X.E) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image continuous_subtype_val).isClosed
  have hle : ⁅W.X.C0, W.X.C0⁆ ≤ M.map W.X.C0.subtype := Subgroup.commutator_le.2 fun a ha b hb =>
    ⟨⁅(⟨a, ha⟩ : W.X.C0), ⟨b, hb⟩⁆, Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)), rfl⟩
  have hc : (c : W.X.E) ∈ ⁅W.X.C0, W.X.C0⁆.topologicalClosure := by rw [h]; exact c.2
  obtain ⟨d, hd, e⟩ := Subgroup.topologicalClosure_minimal _ hle hcl hc
  rwa [← Subtype.ext e]

end L

namespace NL

variable {W : Ctx Z} {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ]

theorem Socle.exists_mov (L : Socle W.θT Φ) (hL : IsOpen (L.base.ker : Set W.θT.ker))
    {v : Place} (hv : ¬ Z.An v) (hZ : ¬ W.X.Fixes (W.ofT L.core) v) :
    ∃ g, ∀ b : W.Ec, Tw.inl b ∈ L.stab → W.π b ≠ W.X.incl v g := by
  by_contra h
  push Not at h
  have hle : W.Dv' v ≤ L.stab.comap Tw.inl :=
    (W.Dv'_le_commutator h).trans (Subgroup.commutator_le_self _)
  refine hZ (W.fixes_ofT hv fun b hb => L.exists_centralizing_lift (W.DT v) ?_
    (W.noFiniteIndex_DT hv) (isCompact_fiber W.θT_surj W.isCompact_ker_θT)
    (fun i => Subgroup.isClosed_of_isOpen _ (isOpen_trivialSub (L.isOpen_ker_fac hL i)))
    ⟨b, hb, rfl⟩)
  rintro _ ⟨b, hb, rfl⟩
  exact hle hb

theorem Socle.not_central' (L : Socle W.θT Φ) : ¬ W.X.Central (W.ofT L.core) := fun h => by
  obtain ⟨a, b, hab⟩ := L.nonabelian
  obtain ⟨c, rfl⟩ := L.fac_surj L.i₀ a
  obtain ⟨d, rfl⟩ := L.fac_surj L.i₀ b
  have h1 : cm (c : W.TE) d ∈ L.core := by
    obtain ⟨c, rfl⟩ := W.kT.surjective c
    obtain ⟨d, rfl⟩ := W.kT.surjective d
    rw [W.coe_kT, W.coe_kT, cm_inl]
    exact h d (W.C0_le d.2) c
  have := (L.coe_mem_core (c * d * c⁻¹ * d⁻¹)).1 h1 L.i₀
  simp only [map_mul, map_inv] at this
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  exact hab this

theorem Socle.false (L : Socle W.θT Φ) (hL : IsOpen (L.base.ker : Set W.θT.ker)) : False := by
  obtain ⟨m, hm⟩ := W.exists_lev_sg (U := inn0 L)
    (Tw.continuous_inl.continuousAt.preimage_mem_nhds (L.innerAt_mem_nhds hL W.isOpenMap_θT))
  have hN := W.isLayer_ofT L.core_le (L.isClosed_core hL W.isCompact_ker_θT)
  refine W.false_of_sites' hN L.not_central' m ∅ (Fintype.card Φ ^ 2) (rho_pos Φ) (rho_lt_one Φ)
    fun v hv c₀ hcov n hn => ?_
  have N : NSite (W.site hN L.not_central' m ∅ hv) L :=
    ⟨hL, fun x hx => (hm x hx).1,
      L.exists_mov hL (not_an W.hO hv.2.2.2.2.2) (W.exists_moving hv.1).2⟩
  obtain ⟨T, hT, hT'⟩ := hcov (1 + 3 * (2 * n))
  exact N.window hn hT hT'

end NL

/-- **Exclusion of nonabelian layers.** -/
theorem nonabelian : Contract.Nonabelian := fun _ h X hperf => by
  by_cases hC : X.C0 = ⊥
  · exact hC ▸ (Ctx.mk' h X).central_C0
  let W := Ctx.mk' h X
  obtain ⟨H, hH, hne⟩ := W.exists_open_ne_top hC
  obtain ⟨Φ, _, _, _, f, hf, hΦ, hopen⟩ := NL.exists_open_simple_quotient H hH hne (W.topPerfect hperf)
  exact (NL.Socle.false (W := W) ⟨W.θT_surj, f.comp W.kT.symm.toMonoidHom,
    hf.comp W.kT.symm.surjective, hΦ⟩ (hopen.preimage W.continuous_kT_symm)).elim

end

end LayerExclusion
end
