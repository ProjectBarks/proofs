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

public import TernaryKernel.Quaternion.Group.Sys

/-!
# Passage to larger sets of places, in abstract form

If the congruence subgroup property holds for `gam one`, strong approximation holds, and the
local groups at the places of `W` have no proper finite-index subgroups, then the congruence
subgroup property holds for the larger group `gamW W one`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Full.Group

open Filter Topology

/-- The group has no proper subgroup of finite index. -/
def NoFiniteIndex (Q : Type) [Group Q] : Prop := ∀ H : Subgroup Q, H.FiniteIndex → H = ⊤

theorem NoFiniteIndex.of_surjective {Q R : Type} [Group Q] [Group R] (h : NoFiniteIndex Q)
    (f : Q →* R) (hf : Function.Surjective f) : NoFiniteIndex R := fun H hH => by
  have := hH
  rw [← Subgroup.map_comap_eq_self_of_surjective hf H, h (H.comap f) inferInstance,
    Subgroup.map_top_of_surjective f hf]

theorem transvection_pow {F : Type} [CommRing F] {i j : Fin 2} (h : i ≠ j) (c : F) (n : ℕ) :
    Matrix.SpecialLinearGroup.transvection h c ^ n =
      Matrix.SpecialLinearGroup.transvection h (n * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Matrix.SpecialLinearGroup.transvection_add]
    congr 1; push_cast; ring

/-- `SL₂(F)` has no proper subgroup of finite index when `F` has characteristic zero. -/
theorem noFiniteIndex_SL2 (F : Type) [Field F] [CharZero F] :
    NoFiniteIndex (Matrix.SpecialLinearGroup (Fin 2) F) := fun H hH => by
  have := hH
  refine eq_top_iff.2 fun g _ => Matrix.SL2.transvection_induction (· ∈ H) (fun i j hij c => ?_)
    (fun _ _ => mul_mem) g
  have hn : H.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hn' : (H.normalCore.index : F) ≠ 0 := Nat.cast_ne_zero.2 hn
  have := H.normalCore.pow_index_mem
    (Matrix.SpecialLinearGroup.transvection hij (c / H.normalCore.index))
  rw [transvection_pow, mul_div_cancel₀ _ hn'] at this
  exact H.normalCore_le this

/-! ### Choice of the reduced set of places -/

/-- The number of finite places in a reduced set, given the number `r` of split archimedean
places and whether one of them is real. -/
def reducedCard (r : ℕ) (real : Bool) : ℕ := if r ≤ 1 then 2 - r else if real then 0 else 1

/-- The condition `Alg.InScope` in terms of ranks. -/
def Admissible (r : ℕ) (real : Bool) (n : ℕ) : Prop := 2 ≤ r + n ∧ (0 < n ∨ real = true)

theorem admissible_reducedCard (r : ℕ) (real : Bool) (hr : real = true → 1 ≤ r) :
    Admissible r real (reducedCard r real) := by
  unfold Admissible reducedCard
  cases real <;> simp at hr ⊢ <;> split_ifs <;> omega

theorem reducedCard_le {r n : ℕ} {real : Bool} (h : Admissible r real n) :
    reducedCard r real ≤ n := by
  unfold Admissible at h; unfold reducedCard
  cases real <;> simp at h ⊢ <;> split_ifs <;> omega

/-- Every admissible set of finite places contains a subset of reduced size. -/
theorem exists_reduced {V : Type} {r : ℕ} {real : Bool} (T : Finset V)
    (h : Admissible r real T.card) : ∃ T₀ ⊆ T, T₀.card = reducedCard r real :=
  Finset.exists_subset_card_eq (reducedCard_le h)

namespace Sys

variable {V L G : Type} {Gv : V → Type} [Group G] [∀ v, Group (Gv v)] {S : Sys V L G Gv}

variable (S) in
/-- The adelic elements integral outside `W`. -/
def BW (W : Set V) : Subgroup S.GA where
  carrier := {x | ∀ v, v ∉ W → S.comp v x ∈ S.K v S.one}
  one_mem' v _ := by rw [map_one]; exact one_mem _
  mul_mem' ha hb v hv := by rw [map_mul]; exact mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv := by rw [map_inv]; exact inv_mem (ha v hv)

theorem B_le_BW (W : Set V) (m : L) : S.B m ≤ S.BW W := fun _ h v _ =>
  mem_box.1 (box_le_one m h) v

theorem isOpen_BW (W : Set V) : IsOpen (S.BW W : Set S.GA) :=
  Subgroup.isOpen_mono (B_le_BW W S.one) (S.isOpen_B _)

/--  The congruence subgroup property passes to larger sets of places. -/
theorem cspW_of_csp (hs : S.Approx) (hc : S.CSP) (W : Set V)
    (hW : ∀ v ∈ W, NoFiniteIndex (Gv v)) : S.CSPW W := by
  classical
  intro H hH
  have := hH
  let Γ := S.gamW W S.one
  let j : S.gam S.one →* Γ := Subgroup.inclusion (S.gam_le_gamW W S.one)
  obtain ⟨m, hm⟩ := hc (H.comap j) inferInstance
  let f : Γ →* S.GA := S.toGA.comp Γ.subtype
  let C := (H.map f).topologicalClosure
  have hmem : ∀ g ∈ H, f g ∈ C := fun g hg => Subgroup.le_topologicalClosure _ ⟨g, hg, rfl⟩
  have hdense : ∀ (U : Set S.GA), IsOpen U → ∀ x ∈ U, x ∈ S.BW W → ∃ g : Γ, f g ∈ U := by
    intro U hU x hx hxW
    obtain ⟨_, ⟨h1, h2⟩, g, rfl⟩ := (S.denseRange_toGA hs).inter_open_nonempty _
      (hU.inter (isOpen_BW W)) ⟨x, hx, hxW⟩
    exact ⟨⟨g, h2⟩, h1⟩
  have hBC : S.B m ≤ C := by
    intro x hx
    have : (S.B m : Set S.GA) ⊆ closure (f '' H) := by
      intro y hy
      refine closure_mono ?_ ((S.denseRange_toGA hs).open_subset_closure_inter (S.isOpen_B m) hy)
      rintro _ ⟨h, g, rfl⟩
      have hg := S.toGA_mem_B.1 h
      exact ⟨j ⟨g, box_le_one m hg⟩, hm _ hg, rfl⟩
    exact this hx
  have hCo : IsOpen (C : Set S.GA) := Subgroup.isOpen_mono hBC (S.isOpen_B m)
  have hpull : ∀ g : Γ, f g ∈ C → g ∈ H := by
    intro g hg
    obtain ⟨_, h1, g', hg', h2⟩ := mem_closure_iff_nhds.1
      (show f g ∈ closure _ from hg) _ (coset_mem_nhds (S.isOpen_B m) (f g))
    subst h2
    have h3 : S.toGA ((g : G)⁻¹ * g') ∈ S.B m := by rw [map_mul, map_inv]; exact h1
    have h4 := S.toGA_mem_B.1 h3
    have h5 : g⁻¹ * g' ∈ H := hm ⟨_, box_le_one m h4⟩ h4
    simpa using mul_mem hg' (inv_mem h5)
  obtain ⟨T, hT⟩ := exists_cover_of_finiteIndex H
  have hcov : ∀ x ∈ S.BW W, ∃ t ∈ T.image f, t⁻¹ * x ∈ C := by
    intro x hx
    obtain ⟨g, hg⟩ := hdense _ (isOpen_coset hCo x) x (self_mem_coset _ _) hx
    obtain ⟨t, ht, h⟩ := hT g
    refine ⟨f t, Finset.mem_image_of_mem _ ht, ?_⟩
    have := hmem _ h
    rw [map_mul, map_inv] at this
    simpa using mul_mem this (inv_mem hg)
  have hloc : ∀ v ∈ W, ∀ a, S.incl v a ∈ C := by
    intro v hv a
    have hfin : (C.comap (S.incl v)).FiniteIndex :=
      finiteIndex_of_cover _ _ _ fun a => hcov _ fun w hw => by
        rw [S.comp_incl_ne (v := v) (fun e : w = v => hw (e ▸ hv))]; exact one_mem _
    have : a ∈ C.comap (S.incl v) := by rw [hW v hv _ hfin]; trivial
    exact this
  refine ⟨m, fun g hg => hpull g ?_⟩
  let T' : Finset V := ((finite_bad (f g)).toFinset ∪ S.supp m).filter (· ∈ W)
  have h1 : S.proj T' (f g) ∈ C :=
    S.mem_of_supported T' (fun v hv => hloc v (Finset.mem_filter.1 hv).2)
      fun v hv => S.comp_proj_of_notMem _ hv
  have h2 : S.proj (T' : Set V)ᶜ (f g) ∈ C := hBC (mem_box.2 fun v => by
    by_cases hv : v ∈ T'
    · rw [S.comp_proj_of_notMem _ (not_not.2 hv)]; exact one_mem _
    · rw [S.comp_proj_of_mem _ hv]
      by_cases hvW : v ∈ W
      · simp only [T', Finset.mem_filter, Finset.mem_union, hvW, and_true, not_or] at hv
        rw [S.supp_spec m v hv.2]
        simpa using hv.1
      · exact hg v hvW)
  rw [← S.proj_mul_proj_compl T' (f g)]
  exact mul_mem h1 h2

end Sys

end Full.Group
