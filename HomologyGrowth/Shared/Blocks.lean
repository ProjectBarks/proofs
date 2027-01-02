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

public import HomologyGrowth.Shared.Dual
public import HomologyGrowth.FormTheory.Space

@[expose] public section

/-!
# Orthogonal projections onto the blocks
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NumberField HomologyGrowth
open FormTheory (Eps fm EndV toAut toAut_mem_isom nd_iff orth_iff mem_perp_iff)
open FormTheory (Form)

namespace Shared

noncomputable section

variable {X : Sp} [Eps X]

open Classical in
/-- The orthogonal projection onto `W`. -/
def oprj (W : X.Sub) : EndV X.D X.m :=
  if h : (fm X).Nondeg W then W.projection _ h.isCompl else 0

theorem oprj_left {W : X.Sub} (hW : (fm X).Nondeg W) {x : X.V} (hx : x ∈ W) : oprj W x = x := by
  rw [oprj, dite_eq_left hW]; exact Submodule.projection_apply_of_mem_left _ hx

theorem oprj_right {W : X.Sub} (hW : (fm X).Nondeg W) {x : X.V} (hx : x ∈ (fm X).perp W) :
    oprj W x = 0 := by
  rw [oprj, dite_eq_left hW]; exact (Submodule.projection_apply_eq_zero_iff _).2 hx

theorem oprj_mem {W : X.Sub} (hW : (fm X).Nondeg W) (x : X.V) : oprj W x ∈ W := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Form.exists_split hW.isCompl x
  rwa [map_add, oprj_left hW hu, oprj_right hW hv, add_zero]

theorem sub_oprj_mem {W : X.Sub} (hW : (fm X).Nondeg W) (x : X.V) :
    x - oprj W x ∈ (fm X).perp W := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Form.exists_split hW.isCompl x
  rwa [map_add, oprj_left hW hu, oprj_right hW hv, add_zero, add_sub_cancel_left]

theorem oprj_comm {W : X.Sub} (hW : (fm X).Nondeg W) {g : X.GLV} (hg : g ∈ X.h.isom)
    (hgW : ∀ x ∈ W, X.act g x ∈ W) (x : X.V) : X.act g (oprj W x) = oprj W (X.act g x) := by
  have hg' : toAut g ∈ (fm X).isom := (toAut_mem_isom X.h Eps.cases).2 hg
  have hW' : Form.act (toAut g) W = W := (Form.act_eq_iff (g := toAut g) (W := W)).2 hgW
  change toAut g (oprj W x) = oprj W (toAut g x)
  obtain ⟨u, hu, v, hv, rfl⟩ := Form.exists_split hW.isCompl x
  have hv' : toAut g v ∈ (fm X).perp W := Form.act_perp hg' hW' ▸ (Form.mem_act (g := toAut g)).2 hv
  have hu' : toAut g u ∈ W := hgW u hu
  rw [map_add, map_add, map_add, map_add, oprj_left hW hu, oprj_left hW hu', oprj_right hW hv,
    oprj_right hW hv', map_zero]

theorem finite_blocks {B : Set X.Sub} {Z : X.Sub} (hB : X.Blocks B Z) : B.Finite := by
  have hi : iSupIndep fun W : (B \ {⊥} : Set X.Sub) => W.1 := fun W => by
    refine Disjoint.mono_right (iSup₂_le fun W' hne => ?_) (nd_iff.1 (hB.2.1 W.1 W.2.1).1)
    exact orth_iff.1 (hB.2.2 W'.2.1 W.2.1 fun e => hne (Subtype.ext e))
  have : Finite (B \ {⊥} : Set X.Sub) :=
    Set.finite_univ_iff.1 ((Submodule.finite_ne_bot_of_iSupIndep hi).subset fun W _ => W.2.2)
  exact ((Set.toFinite (B \ {⊥})).insert ⊥).subset fun W hW => by
    by_cases h : W = ⊥
    · exact .inl h
    · exact .inr ⟨hW, h⟩

/-- A common denominator for the projections onto the blocks. -/
theorem exists_oprj_den {B : Set X.Sub} {Z : X.Sub} (hB : X.Blocks B Z) {L : X.Lat}
    (hL : X.IsLat L) : ∃ n : ℕ, n ≠ 0 ∧ ∀ W ∈ B, ∀ x ∈ L, n • oprj W x ∈ L := by
  obtain ⟨n, hn, h⟩ := exists_common_nat (finite_blocks hB).toFinset
    (fun W n => ∀ x ∈ L, n • oprj W x ∈ L) (fun _ _ k h x hx => by rw [mul_smul]; exact nsmul_mem (h x hx) k)
    fun W _ => exists_nsmul_map_mem hL.2 hL.1 ((oprj W).restrictScalars X.F)
  exact ⟨n, hn, fun W hW => h W ((Set.Finite.mem_toFinset _).2 hW)⟩

theorem nearSplit_of {B : Set X.Sub} {Z : X.Sub} (hB : X.Blocks B Z) {n : ℕ} {L : X.Lat}
    (h : ∀ W ∈ B, ∀ x ∈ L, n • oprj W x ∈ L) : X.NearSplit B n L := fun W hW x hx => by
  have hW' := nd_iff.1 (hB.2.1 W hW).1
  refine ⟨_, h W hW x hx, nsmul_mem (oprj_mem hW' x) n, n • x - n • oprj W x,
    sub_mem (nsmul_mem hx n) (h W hW x hx), mem_perp_iff.1 ?_, by abel⟩
  rw [← smul_sub]; exact nsmul_mem (sub_oprj_mem hW' x) n

end

end Shared
