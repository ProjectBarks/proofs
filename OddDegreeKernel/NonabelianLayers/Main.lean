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

public import OddDegreeKernel.NonabelianLayers.Site
import all OddDegreeKernel.NonabelianLayers.Site

/-! # Exclusion of nonabelian layers -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

noncomputable section

open OddDegreeKernel Inputs Filter Topology

variable {Z : Setup}

/-- A nontrivial kernel has a proper open subgroup. -/
theorem Ctx.exists_open_ne_top (W : Ctx Z) (hC : W.X.C ≠ ⊥) :
    ∃ H : Subgroup W.X.C, IsOpen (H : Set W.X.C) ∧ H ≠ ⊤ := by
  obtain ⟨c, hc⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hC
  have hc' : (1 : W.X.E) ∈ ({(c : W.X.E)}ᶜ : Set W.X.E) := fun h => hc (Subtype.ext h.symm)
  obtain ⟨H, hH, hsub⟩ := W.X.basisE _ (isOpen_compl_singleton.mem_nhds hc')
  refine ⟨H.subgroupOf W.X.C, Subgroup.subgroupOf_isOpen _ _ hH, fun h => ?_⟩
  exact hsub (show c ∈ H.subgroupOf W.X.C from h ▸ Subgroup.mem_top c) rfl

theorem Ctx.noFiniteIndex_range (W : Ctx Z) {v : Place} (hv : ¬ Z.Ram v)
    (H : Subgroup (W.X.incl v).range) (hH : H.FiniteIndex) : H = ⊤ := by
  have : Nontrivial (Fin Z.n) := Fin.nontrivial_iff_two_le.2 (by have := Z.five_le; omega)
  obtain ⟨M⟩ := W.hO.model v hv
  let f := (W.X.incl v).rangeRestrict.comp M.e.symm.toMonoidHom
  have hf : Function.Surjective f :=
    (W.X.incl v).rangeRestrict_surjective.comp M.e.symm.surjective
  rw [← Subgroup.map_comap_eq_self_of_surjective hf H, eq_top_of_finiteIndex (H.comap f),
    Subgroup.map_top_of_surjective f hf]

namespace NL

variable {W : Ctx Z} {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ]

theorem Socle.exists_mov (L : Socle W.X.θ Φ) (hL : IsOpen (L.base.ker : Set W.X.C)) {v : Place}
    (hv : ¬ Z.Ram v) (hZ : ¬ W.X.InZ L.core v) : ∃ g, W.X.incl v g ∉ L.stab := by
  by_contra h
  push Not at h
  have := W.normal_range v
  refine hZ ⟨hv, fun g => L.exists_centralizing_lift (W.X.incl v).range ?_
    (W.noFiniteIndex_range hv) (isCompact_fiber W.X.surjective_θ W.api.compact_C)
    (fun i => Subgroup.isClosed_of_isOpen _ (isOpen_trivialSub (L.isOpen_ker_fac hL i)))
    ⟨g, rfl⟩⟩
  rintro _ ⟨g, rfl⟩
  exact h g

theorem Socle.false (L : Socle W.X.θ Φ) (hL : IsOpen (L.base.ker : Set W.X.C)) : False := by
  have : Finite (MulAut Φ) := MulEquiv.finite_left
  obtain ⟨n, hn⟩ := W.exists_K_sub (L.innerAt_mem_nhds hL W.X.isOpenMap_θ)
  have hN : Nat.card (MulAut Φ) ≠ 0 := Nat.card_pos.ne'
  obtain ⟨d, hcov, hd, -, hQ⟩ := W.exists_datum' (N := L.core)
    ⟨L.core_le, inferInstance, L.isClosed_core hL W.api.compact_C⟩
    (fun h => L.not_central fun e c hc => h c hc e) ∅ (mul_ne_zero n.2 hN) 1
  refine false_of_windows hcov fun v hv => ?_
  set S := W.site d hv
  have hcop : ¬ v.prime ∣ n.1 * Nat.card (MulAut Φ) := hd ▸ d.coprime v hv
  have hram : ¬ Z.Ram v := (d.adm v hv).2
  obtain ⟨g, hg⟩ := L.exists_mov (v := S.v) hL hram (hQ v hv).1
  have hK : ∀ g ∈ Cg Z S.v 0, S.inc g ∈ L.innerAt L.i₀ := fun g hg =>
    hn (W.incl_mem_K.2 ((inKn_of_not_dvd fun h => hcop (h.mul_right _)).2 (S.inK_symm.2 hg)))
  exact NSite.windows (S := S) (L := L)
    { hL := hL
      hK := fun g hg => (L.smul_i₀_eq_iff _).1 (Socle.fix_of_innerAt (hK g hg))
      hmov := ⟨S.e g, by
        change W.X.incl S.v (S.e.symm (S.e g)) ∉ _
        rwa [MulEquiv.symm_apply_apply]⟩

      a := 0
      n := n
      hn := (show S.d.mfix = _ from hd) ▸ dvd_mul_right _ _
      ha := hK
      hout := fun x hx => hn hx.1
      hN := fun h => hcop (h.mul_left _) }

end NL

/-- **Exclusion of nonabelian layers.** -/
theorem nonabelian : Contract.Nonabelian := fun _ h X hperf => by
  by_contra hC
  let W := Ctx.mk' h X
  obtain ⟨H, hH, hne⟩ := W.exists_open_ne_top hC
  obtain ⟨Φ, _, _, _, f, hf, hΦ, hopen⟩ := NL.exists_open_simple_quotient H hH hne hperf
  exact NL.Socle.false (W := W) ⟨X.surjective_θ, f, hf, hΦ⟩ hopen

end

end LayerPart.NA
