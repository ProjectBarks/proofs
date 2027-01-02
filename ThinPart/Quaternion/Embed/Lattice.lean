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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Embed.Count

@[expose] public section

set_option linter.all false

/-!
# Square classes of groups with a discrete logarithmic embedding
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Embed

open Subgroup Module

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- The squares of elements of `U`. -/
def dbl (U : Subgroup G) : Subgroup G := U.map (powMonoidHom 2)

theorem dbl_le (U : Subgroup G) : dbl U ≤ U := by
  rintro _ ⟨h, hh, rfl⟩; exact pow_mem hh 2

theorem dbl_mono {U V : Subgroup G} (h : U ≤ V) : dbl U ≤ dbl V := map_mono h

theorem map_dbl (f : G →* H) (U : Subgroup G) : (dbl U).map f = dbl (U.map f) := by
  rw [dbl, dbl, map_map, map_map]; congr 1; ext g; simp

/-- In a finite group, squaring has as many cokernel classes as kernel elements. -/
theorem relIndex_dbl_of_finite {Z : Subgroup G} [Finite Z] :
    (dbl Z).relIndex Z = Nat.card (Z ⊓ (powMonoidHom 2 : G →* G).ker : Subgroup G) := by
  have h1 := relIndex_map_mul (powMonoidHom 2 : G →* G) (bot_le : ⊥ ≤ Z)
  have h2 := relIndex_mul_relIndex ⊥ (dbl Z) Z bot_le (dbl_le Z)
  rw [Subgroup.map_bot, relIndex_bot_left, relIndex_bot_left, relIndex_bot_left] at h1
  rw [relIndex_bot_left, relIndex_bot_left] at h2
  have h0 : Nat.card (dbl Z) ≠ 0 := by
    intro h; rw [h, zero_mul] at h2; exact Nat.card_pos.ne h2
  exact mul_left_cancel₀ h0 (h2.trans h1.symm)

theorem two_le_relIndex {A B : Subgroup G} (hfin : A.relIndex B ≠ 0) {g : G} (hg : g ∈ B)
    (hgA : g ∉ A) : 2 ≤ A.relIndex B := by
  have : A.relIndex B ≠ 1 := fun h => hgA (relIndex_eq_one.1 h hg)
  omega

/-- Independent conditions of index two. -/
theorem two_pow_le_relIndex {ι : Type*} {A B : Subgroup G} (hfin : A.relIndex B ≠ 0)
    (I : Finset ι) (C : ι → Subgroup G) (c : ι → G) (hA : ∀ i ∈ I, A ≤ C i)
    (hc : ∀ i ∈ I, c i ∈ B) (hout : ∀ i ∈ I, c i ∉ C i)
    (hin : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i ∈ C j) : 2 ^ I.card ≤ A.relIndex B := by
  classical
  suffices key : ∀ J ⊆ I, 2 ^ J.card ≤ (⨅ j ∈ J, C j).relIndex B from
    (key I subset_rfl).trans (relIndex_le_of_le_left (le_iInf₂ hA) hfin)
  intro J
  induction J using Finset.induction_on with
  | empty => intro _; simp
  | insert i J hi ih =>
    intro hJ
    have hiI : i ∈ I := hJ (Finset.mem_insert_self _ _)
    have hJI : J ⊆ I := (Finset.subset_insert _ _).trans hJ
    have hD : A ≤ ⨅ j ∈ J, C j := le_iInf₂ fun j hj => hA j (hJI hj)
    rw [Finset.card_insert_of_notMem hi, Finset.iInf_insert, pow_succ, mul_comm,
      ← relIndex_inf_mul_relIndex]
    have hf : (C i).relIndex ((⨅ j ∈ J, C j) ⊓ B) ≠ 0 := fun h =>
      hfin (relIndex_eq_zero_of_le_right inf_le_right (relIndex_eq_zero_of_le_left (hA i hiI) h))
    refine Nat.mul_le_mul (two_le_relIndex hf (g := c i) ⟨?_, hc i hiI⟩ (hout i hiI)) (ih hJI)
    show c i ∈ ⨅ j ∈ J, C j
    simp only [mem_iInf]
    exact fun j hj => hin i hiI j (hJI hj) (fun h => hi (h ▸ hj))

/-! ### Lattices -/

variable {ι : Type} [Finite ι]

/-- Bounded subsets are finite. -/
def Disc (L : AddSubgroup (ι → ℝ)) : Prop := ∀ C : ℝ, {l ∈ L | ∀ i, |l i| ≤ C}.Finite

theorem Disc.discrete {L : AddSubgroup (ι → ℝ)} (h : Disc L) :
    DiscreteTopology L.toIntSubmodule := by
  have := Fintype.ofFinite ι
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine isOpen_singleton_of_finite_mem_nhds 0 (s := Metric.closedBall 0 1)
    (Metric.closedBall_mem_nhds _ (by simp)) ?_
  refine Set.Finite.of_finite_image ((h 1).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x.2, fun i => ?_⟩
  have : ‖(x : ι → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
  exact (norm_le_pi_norm (x : ι → ℝ) i).trans this

theorem Disc.relIndex {L : AddSubgroup (ι → ℝ)} (h : Disc L) :
    (L.map (nsmulAddMonoidHom 2)).relIndex L =
      2 ^ finrank ℝ (Submodule.span ℝ (L : Set (ι → ℝ))) := by
  have := Fintype.ofFinite ι
  have := h.discrete
  rw [AddSubgroup.relIndex_map_nsmul]
  have h2 : DiscreteTopology (Submodule.span ℤ (L : Set (ι → ℝ))) := by
    rwa [show Submodule.span ℤ (L : Set (ι → ℝ)) = L.toIntSubmodule from
      Submodule.span_eq L.toIntSubmodule]
  have := Real.finrank_eq_int_finrank_of_discrete h2
  rw [Set.finrank, Set.finrank, show Submodule.span ℤ (L : Set (ι → ℝ)) = L.toIntSubmodule from
      Submodule.span_eq L.toIntSubmodule] at this
  rw [this]; rfl

/-- The image of `U` under a logarithmic embedding. -/
def img (f : G →* Multiplicative (ι → ℝ)) (U : Subgroup G) : AddSubgroup (ι → ℝ) :=
  (U.map f).toAddSubgroup'

theorem mem_img {f : G →* Multiplicative (ι → ℝ)} {U : Subgroup G} {l : ι → ℝ} :
    l ∈ img f U ↔ ∃ g ∈ U, (f g).toAdd = l := Iff.rfl

theorem relIndex_dbl_map (f : G →* Multiplicative (ι → ℝ)) {U : Subgroup G}
    (h : Disc (img f U)) :
    (dbl (U.map f)).relIndex (U.map f) =
      2 ^ finrank ℝ (Submodule.span ℝ (img f U : Set (ι → ℝ))) := by
  rw [← h.relIndex, ← relIndex_toAddSubgroup]
  congr 1

theorem mem_ker_of_sq {f : G →* Multiplicative (ι → ℝ)} {g : G} (h : g ^ 2 ∈ f.ker) :
    g ∈ f.ker := by
  rw [MonoidHom.mem_ker, map_pow] at h
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  ext i
  have := congrFun (congrArg Multiplicative.toAdd h) i
  simp at this ⊢
  exact this

theorem relIndex_dbl_ker (f : G →* Multiplicative (ι → ℝ)) (U : Subgroup G) :
    (dbl U).relIndex (U ⊓ f.ker) = (dbl (U ⊓ f.ker)).relIndex (U ⊓ f.ker) := by
  rw [← inf_relIndex_right (dbl U) (U ⊓ f.ker), ← inf_relIndex_right (dbl (U ⊓ f.ker)) (U ⊓ f.ker)]
  congr 1
  apply le_antisymm
  · rintro _ ⟨⟨g, hg, rfl⟩, hk⟩
    exact ⟨⟨g, ⟨hg, mem_ker_of_sq hk.2⟩, rfl⟩, hk⟩
  · exact fun g hg => ⟨dbl_mono inf_le_left hg.1, hg.2⟩

/-- The number of square classes. -/
theorem relIndex_dbl_eq (f : G →* Multiplicative (ι → ℝ)) {U : Subgroup G}
    (h : Disc (img f U)) [Finite (U ⊓ f.ker : Subgroup G)]
    (hspan : Submodule.span ℝ (img f U : Set (ι → ℝ)) = ⊤) :
    (dbl U).relIndex U =
      2 ^ Nat.card ι * Nat.card (U ⊓ f.ker ⊓ (powMonoidHom 2 : G →* G).ker : Subgroup G) := by
  have := Fintype.ofFinite ι
  rw [← relIndex_map_mul f (dbl_le U), map_dbl, relIndex_dbl_map f h, hspan, finrank_top,
    finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, relIndex_dbl_ker, relIndex_dbl_of_finite]

/-- A lower bound for the number of classes modulo a subgroup of `U` whose image consists of
doubles. -/
theorem le_relIndex_of_img {κ : Type} [Finite κ] (f : G →* Multiplicative (ι → ℝ))
    {C U : Subgroup G} (h : Disc (img f U)) (hCU : C ≤ U) (hfin : C.relIndex U ≠ 0)
    (hC : C.map f ≤ dbl (U.map f)) (p : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (hp : (Submodule.span ℝ (img f U : Set (ι → ℝ))).map p = ⊤) :
    2 ^ Nat.card κ * C.relIndex (U ⊓ f.ker) ≤ C.relIndex U := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have e := relIndex_map_mul f hCU
  rw [← e]
  refine Nat.mul_le_mul_right _ (le_trans ?_ (relIndex_le_of_le_left hC
    (left_ne_zero_of_mul (e ▸ hfin))))
  rw [relIndex_dbl_map f h]
  refine Nat.pow_le_pow_right two_pos ?_
  have := Submodule.finrank_map_le p (Submodule.span ℝ (img f U : Set (ι → ℝ)))
  rwa [hp, finrank_top, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at this

/-- A spanning criterion for subspaces of `(α ⊕ β) → ℝ`. -/
theorem span_sum_eq_top {α β : Type} [Finite α] (W : Submodule ℝ (α ⊕ β → ℝ))
    (hα : ∀ a, ∃ x ∈ W, x (.inl a) ≠ 0 ∧ ∀ a', a' ≠ a → x (.inl a') = 0)
    (hβ : ∀ y : β → ℝ, ∃ x ∈ W, (∀ a, x (.inl a) = 0) ∧ ∀ b, x (.inr b) = y b) : W = ⊤ := by
  classical
  have := Fintype.ofFinite α
  have hb : ∀ x : α ⊕ β → ℝ, (∀ a, x (.inl a) = 0) → x ∈ W := fun x hx => by
    obtain ⟨z, hz, h1, h2⟩ := hβ fun b => x (.inr b)
    convert hz
    ext (a | b)
    · rw [hx, h1]
    · rw [h2]
  have ha : ∀ a, Pi.single (Sum.inl a) (1 : ℝ) ∈ W := fun a => by
    obtain ⟨x, hx, h1, h2⟩ := hα a
    have := hb ((x (.inl a))⁻¹ • x - Pi.single (.inl a) 1) fun a' => by
      by_cases e : a' = a
      · subst e; simp [h1]
      · simp [e, h2 a' e]
    simpa using W.sub_mem (W.smul_mem (x (.inl a))⁻¹ hx) this
  rw [eq_top_iff]
  rintro x -
  have h3 : ∑ a, x (.inl a) • Pi.single (Sum.inl a) (1 : ℝ) ∈ W :=
    W.sum_mem fun a _ => W.smul_mem _ (ha a)
  have := hb (x - ∑ a, x (.inl a) • Pi.single (Sum.inl a) (1 : ℝ)) fun a => by
    simp [Finset.sum_apply, Pi.single_apply]
  simpa using W.add_mem this h3

end GapTheory.QF.Embed

end
