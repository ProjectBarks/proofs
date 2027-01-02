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

public import ThinPart.OrbitGeom.TBridge

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open Representation TensorProduct

/-- Relative index computed through a homomorphism. -/
theorem relIndex_eq_card {A B : Type} [AddCommGroup A] [AddCommGroup B] (S T : AddSubgroup A)
    (f : S →+ B) (hf : ∀ x : S, f x = 0 ↔ (x : A) ∈ T) : T.relIndex S = Nat.card f.range := by
  have : T.addSubgroupOf S = f.ker := by ext x; exact (hf x).symm
  rw [AddSubgroup.relIndex, this, AddSubgroup.index_ker]

theorem relIndex_ne_zero_of_nsmul {A : Type} [AddCommGroup A] {S T : AddSubgroup A}
    [Module.Finite ℤ S] {n : ℕ} (hn : n ≠ 0) (h : ∀ x ∈ S, n • x ∈ T) : T.relIndex S ≠ 0 := by
  have : NeZero n := ⟨hn⟩
  have : Finite (S ⧸ T.addSubgroupOf S) :=
    Finite.of_surjective (α := ModN S n) ((ModN.liftEquiv (G := S) (n := n)).symm
      ⟨QuotientAddGroup.mk' _, fun (y : S) => (QuotientAddGroup.eq_zero_iff (n • y)).2 (h y y.2)⟩) fun x => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ x; exact ⟨ModN.mkQ n y, rfl⟩
  exact Nat.card_pos.ne'

instance {X : Type} [Finite X] (Z : AddSubgroup (X → ℤ)) : Module.Finite ℤ Z :=
  inferInstanceAs (Module.Finite ℤ Z.toIntSubmodule)

instance {X M : Type} [Finite X] [AddCommGroup M] [Module.Finite ℤ M]
    (Z : AddSubgroup (X → M)) : Module.Finite ℤ Z :=
  inferInstanceAs (Module.Finite ℤ Z.toIntSubmodule)

variable {G M X ι : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulAction G X] [Fintype X] [Fintype ι]

/-- Elements fixed by `H` modulo `n`. -/
def Act.fixMod (a : Act G M) (H : Subgroup G) (n : ℕ) : AddSubgroup M where
  carrier := {x | ∀ g ∈ H, a g x - x ∈ mulS n M}
  add_mem' hx hy g hg := by
    rw [map_add, add_sub_add_comm]; exact add_mem (hx g hg) (hy g hg)
  zero_mem' g _ := by simp
  neg_mem' hx g hg := by rw [map_neg, neg_sub_neg, ← neg_sub]; exact neg_mem (hx g hg)

/-- The order of `Ĥ⁰(H, M/n)`. -/
def Act.tate0 (a : Act G M) (H : Subgroup G) (n : ℕ) : ℕ :=
  ((a.nrm H).range ⊔ mulS n M).relIndex (a.fixMod H n)

theorem nrm_red (a : Act G M) (p : ℕ) [Fact p.Prime] (H : Subgroup G) [Fintype H] (x : M) :
    Representation.norm ((a.red p).comp H.subtype) (QM.mk p ⊥ x) = QM.mk p ⊥ (a.nrm H x) := by
  rw [norm_app, Act.nrm_app, map_sum]
  exact Finset.sum_congr (by congr!) fun _ _ => rfl

theorem tate0_red (a : Act G M) (p : ℕ) [Fact p.Prime] (H : Subgroup G) [Fintype H] (c : ℕ)
    (hc : a.tate0 H p ≤ p ^ c) :
    finrank (ZMod p) (invariants ((a.red p).comp H.subtype)) ≤
      finrank (ZMod p) (LinearMap.range (Representation.norm ((a.red p).comp H.subtype))) + c := by
  set I := invariants ((a.red p).comp H.subtype)
  set R := LinearMap.range (Representation.norm ((a.red p).comp H.subtype))
  have hI : (a.fixMod H p).map (QM.mk p ⊥) = I.toAddSubgroup := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩ g
      change QM.mk p ⊥ (a g x) = QM.mk p ⊥ x
      rw [← sub_eq_zero, ← map_sub, mk_bot_eq_zero]; exact hx g g.2
    · intro hv
      obtain ⟨x, rfl⟩ := QM.mk_surj v
      refine ⟨x, fun g hg => ?_, rfl⟩
      rw [mem_mulS, ← mk_bot_eq_zero, map_sub, sub_eq_zero]; exact hv ⟨g, hg⟩
  have hR : (R.toAddSubgroup).comap (QM.mk p ⊥) = (a.nrm H).range ⊔ mulS p M := by
    ext x
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨y, rfl⟩ := QM.mk_surj v
      rw [nrm_red, ← sub_eq_zero, ← map_sub, mk_bot_eq_zero] at hv
      exact ⟨_, ⟨y, rfl⟩, _, neg_mem (mem_mulS.2 hv), by abel⟩
    · rintro ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
      rw [map_add, (mk_bot_eq_zero (x := z)).2 hz, add_zero]
      exact ⟨_, nrm_red a p H y⟩
  rw [Act.tate0, ← hR, AddSubgroup.relIndex_comap, hI] at hc
  have hle : R.toAddSubgroup ≤ I.toAddSubgroup := by
    rintro _ ⟨v, rfl⟩; exact norm_mem_inv _ v
  have h := AddSubgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hle
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at h
  change Nat.card R * _ = Nat.card I at h
  rw [card_eq_pow (p := p) R, card_eq_pow (p := p) I] at h
  rw [← Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt, ← h, pow_add]
  exact Nat.mul_le_mul_left _ hc

end

end OrbitGeom.Tor
