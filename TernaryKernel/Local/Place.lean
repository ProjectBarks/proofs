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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Local.Normal
public import TernaryKernel.Quaternion.Local.Adic

/-!
# Subgroups of the local groups of a setup
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LSm

open CoreLib (SUq Setup)
open TernaryKernel

variable {G G' : Type} [Group G] [Group G']

theorem eq_top_of_comap (e : G ≃* G') {H : Subgroup G} (h : H.comap e.symm.toMonoidHom = ⊤) :
    H = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have : e g ∈ H.comap e.symm.toMonoidHom := h ▸ Subgroup.mem_top _
  simpa using this

theorem not_mem_center_map (e : G ≃* G') {g : G} (hg : g ∉ Subgroup.center G) :
    e g ∉ Subgroup.center G' := fun h => hg <| Subgroup.mem_center_iff.2 fun k => e.injective <| by
  rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.1 h (e k)

theorem mem_comap_symm (e : G ≃* G') {H : Subgroup G} {g : G} (hg : g ∈ H) :
    e g ∈ H.comap e.symm.toMonoidHom := by simpa using hg

section
variable {F : Type} [Field F] [CharZero F] [Full.Local.LField F] {δ b₁ b₂ : ℕ}

theorem root_ne {r : F} (hr : r * r = -(δ : F)) (hδ : (δ : F) ≠ 0) : r ≠ 0 := by
  rintro rfl
  exact hδ (by simpa using hr)

theorem su_fi (hδ : (δ : F) ≠ 0) (h₁ : (b₁ : F) ≠ 0) (h₂ : (b₂ : F) ≠ 0)
    (H : Subgroup (SUq F δ b₁ b₂)) [H.FiniteIndex] : H = ⊤ := by
  by_cases hs : ∃ r : F, r * r = -(δ : F)
  · obtain ⟨r, hr⟩ := hs
    exact eq_top_of_comap _ (LayerLib.eq_top_of_finiteIndex
      (H.comap (OrbitLib.splitEquiv hr (root_ne hr hδ) h₁ h₂).symm.toMonoidHom))
  · obtain ⟨W⟩ := nonempty_wf hs hδ h₁ h₂
    exact W.eq_top_of_fi H

theorem su_normal (hδ : (δ : F) ≠ 0) (h₁ : (b₁ : F) ≠ 0) (h₂ : (b₂ : F) ≠ 0)
    (H : Subgroup (SUq F δ b₁ b₂)) [H.Normal] {g : SUq F δ b₁ b₂} (hg : g ∈ H)
    (hc : g ∉ Subgroup.center (SUq F δ b₁ b₂)) : H = ⊤ := by
  by_cases hs : ∃ r : F, r * r = -(δ : F)
  · obtain ⟨r, hr⟩ := hs
    let e := OrbitLib.splitEquiv hr (root_ne hr hδ) h₁ h₂
    rcases LayerLib.normal_le_center_or_eq_top (H.comap e.symm.toMonoidHom) with h | h
    · exact absurd (h (mem_comap_symm e hg)) (not_mem_center_map e hc)
    · exact eq_top_of_comap e h
  · obtain ⟨W⟩ := nonempty_wf hs hδ h₁ h₂
    exact W.eq_top_of_normal hg hc

end

variable (Z : Setup)

theorem gv_fi (v : Place) (H : Subgroup (Z.Gv v)) [H.FiniteIndex] : H = ⊤ := by
  by_cases hv : v = Z.p
  · subst hv
    refine eq_top_iff.2 fun g _ => ?_
    rw [show g = 1 from Subtype.ext (Subgroup.mem_bot.1 (Z.GvS_p.le g.2))]
    exact one_mem _
  · exact eq_top_of_comap (MulEquiv.subgroupCongr (Z.GvS_eq hv))
      (su_fi (Nat.cast_ne_zero.2 Z.pos.1.ne') (Nat.cast_ne_zero.2 Z.pos.2.1.ne')
        (Nat.cast_ne_zero.2 Z.pos.2.2.ne') _)

theorem gv_normal (v : Place) (H : Subgroup (Z.Gv v)) [H.Normal] {g : Z.Gv v} (hg : g ∈ H)
    (hc : g ∉ Subgroup.center (Z.Gv v)) : H = ⊤ := by
  by_cases hv : v = Z.p
  · subst hv
    rw [show g = 1 from Subtype.ext (Subgroup.mem_bot.1 (Z.GvS_p.le g.2))] at hc
    exact absurd (one_mem _) hc
  · let e := MulEquiv.subgroupCongr (Z.GvS_eq hv)
    exact eq_top_of_comap e
      (su_normal (Nat.cast_ne_zero.2 Z.pos.1.ne') (Nat.cast_ne_zero.2 Z.pos.2.1.ne')
        (Nat.cast_ne_zero.2 Z.pos.2.2.ne') _ (mem_comap_symm e hg) (not_mem_center_map e hc))

end LSm
