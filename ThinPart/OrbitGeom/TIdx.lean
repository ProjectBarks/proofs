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

public import Mathlib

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

open AddSubgroup

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {S T U V : AddSubgroup A} {m n : ℕ}

/-- `[S : S ∩ T]` is finite and at most `n`. -/
def IdxLe (T S : AddSubgroup A) (n : ℕ) : Prop := T.relIndex S ≠ 0 ∧ T.relIndex S ≤ n

namespace IdxLe

theorem of_le (h : S ≤ T) (hn : 1 ≤ n) : IdxLe T S n := by
  rw [IdxLe, relIndex_eq_one.2 h]; exact ⟨one_ne_zero, hn⟩

theorem mono (h : IdxLe T S m) (hmn : m ≤ n) : IdxLe T S n := ⟨h.1, h.2.trans hmn⟩

theorem up (h : IdxLe T S n) (hTU : T ≤ U) : IdxLe U S n :=
  ⟨fun h0 => h.1 (relIndex_eq_zero_of_le_left hTU h0), (relIndex_le_of_le_left hTU h.1).trans h.2⟩

theorem down (h : IdxLe T S n) (hUS : U ≤ S) : IdxLe T U n :=
  ⟨fun h0 => h.1 (relIndex_eq_zero_of_le_right hUS h0), (relIndex_le_of_le_right hUS h.1).trans h.2⟩

theorem trans (h : IdxLe T U m) (h' : IdxLe U S n) : IdxLe T S (m * n) :=
  ⟨relIndex_ne_zero_trans h.1 h'.1, by
    have h0 : (T ⊓ U).relIndex S ≠ 0 := by
      rw [← relIndex_inf_mul_relIndex]; exact mul_ne_zero (h.down inf_le_left).1 h'.1
    rw [← relIndex_inf_mul_relIndex] at *
    exact (relIndex_le_of_le_left inf_le_left (by rwa [← relIndex_inf_mul_relIndex])).trans
      (by rw [← relIndex_inf_mul_relIndex]; exact Nat.mul_le_mul (h.down inf_le_left).2 h'.2)⟩

theorem inf (h : IdxLe T S m) (h' : IdxLe U S n) : IdxLe (T ⊓ U) S (m * n) :=
  ⟨relIndex_inf_ne_zero h.1 h'.1, relIndex_inf_le.trans (Nat.mul_le_mul h.2 h'.2)⟩

theorem comap {T S : AddSubgroup B} (f : A →+ B) (h : IdxLe T S n) :
    IdxLe (T.comap f) (S.comap f) n := by
  rw [IdxLe, relIndex_comap]; exact h.down (map_comap_le _ _)

theorem map (f : A →+ B) (h : IdxLe T S n) : IdxLe (T.map f) (S.map f) n := by
  rw [IdxLe, ← relIndex_comap]; exact h.up (le_comap_map _ _)

/-- Pull back along `f`. -/
theorem of_map {T' S' : AddSubgroup B} (f : A →+ B) (h : IdxLe T' S' n)
    (hS : ∀ x ∈ S, f x ∈ S') (hT : ∀ x ∈ S, f x ∈ T' → x ∈ T) : IdxLe T S n := by
  have : IdxLe (T'.comap f) S n := by rw [IdxLe, relIndex_comap]; exact h.down (map_le_iff_le_comap.2 hS)
  rw [IdxLe, ← inf_relIndex_right] at this ⊢
  exact IdxLe.up this fun x hx => ⟨hT x hx.2 hx.1, hx.2⟩

/-- Push forward along `f`. -/
theorem of_surj {T' S' : AddSubgroup B} (f : A →+ B) (h : IdxLe T S n)
    (hS : ∀ y ∈ S', ∃ x ∈ S, f x - y ∈ T') (hT : ∀ x ∈ S, x ∈ T → f x ∈ T') : IdxLe T' S' n := by
  have h1 : IdxLe (T ⊓ S) S n := by rw [IdxLe, inf_relIndex_right]; exact h
  have h2 : IdxLe T' (S.map f) n := (h1.map f).up (by rintro _ ⟨x, hx, rfl⟩; exact hT x hx.2 hx.1)
  rw [IdxLe, ← relIndex_sup_right (H := S.map f)] at h2
  refine IdxLe.down h2 fun y hy => ?_
  obtain ⟨x, hx, e⟩ := hS y hy
  exact mem_sup.2 ⟨f x, ⟨x, hx, rfl⟩, _, neg_mem e, by abel⟩

/-- Bound by a finite set of representatives. -/
theorem of_reps {κ : Type} [Finite κ] (r : κ → A) (hn : Nat.card κ ≤ n) [Nonempty κ]
    (h : ∀ x ∈ S, ∃ i, x - r i ∈ T) : IdxLe T S n := by
  let g : κ → S ⧸ T.addSubgroupOf S := fun i =>
    if hi : ∃ x ∈ S, x - r i ∈ T then QuotientAddGroup.mk ⟨hi.choose, hi.choose_spec.1⟩ else 0
  have hg : Function.Surjective g := fun q => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨i, hi⟩ := h x x.2
    have hi' : ∃ x ∈ S, x - r i ∈ T := ⟨x, x.2, hi⟩
    refine ⟨i, ?_⟩
    simp only [g, dif_pos hi']
    rw [QuotientAddGroup.eq]
    change -hi'.choose + x ∈ T
    convert sub_mem hi hi'.choose_spec.2 using 1; abel
  have := Finite.of_surjective g hg
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_surjective g hg).trans hn⟩

/-- Representatives of the cosets. -/
theorem reps (h : T.relIndex S ≠ 0) :
    ∃ r : Fin (T.relIndex S) → A, (∀ i, r i ∈ S) ∧ ∀ x ∈ S, ∃ i, x - r i ∈ T := by
  have : Finite (S ⧸ T.addSubgroupOf S) := Nat.finite_of_card_ne_zero h
  let e := Finite.equivFin (S ⧸ T.addSubgroupOf S)
  refine ⟨fun i => ((e.symm i).out : S), fun i => ((e.symm i).out : S).2, fun x hx => ?_⟩
  refine ⟨e (QuotientAddGroup.mk ⟨x, hx⟩), ?_⟩
  simp only [Equiv.symm_apply_apply]
  have := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk (s := T.addSubgroupOf S) ⟨x, hx⟩))
  rw [sub_eq_neg_add]; exact this

end IdxLe

theorem nsmul_mem_of_idx (x : A) (hx : x ∈ S) : T.relIndex S • x ∈ T :=
  nsmul_index_mem (T.addSubgroupOf S) ⟨x, hx⟩

/-- `[S : T] ≤ n ^ rank S` when `n S ≤ T`. -/
theorem idxLe_of_nsmul [Module.Finite ℤ S] [Module.Free ℤ S] (hn : n ≠ 0)
    (h : ∀ x ∈ S, n • x ∈ T) : IdxLe T S (n ^ finrank ℤ S) := by
  have : Free ℤ S.toIntSubmodule := ‹Free ℤ S›
  have : Module.Finite ℤ S.toIntSubmodule := ‹Module.Finite ℤ S›
  have e := relIndex_map_nsmul n S
  have : IdxLe (S.map (nsmulAddMonoidHom n)) S (n ^ finrank ℤ S) := by
    rw [IdxLe, e]; exact ⟨pow_ne_zero _ hn, le_rfl⟩
  exact this.up (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- The diamond identity. -/
theorem idx_diamond (h1 : T ≤ S) (h2 : T ≤ U) (h3 : S ≤ V) (h4 : U ≤ V) :
    T.relIndex S * S.relIndex V = T.relIndex U * U.relIndex V := by
  rw [relIndex_mul_relIndex _ _ _ h1 h3, relIndex_mul_relIndex _ _ _ h2 h4]

/-- Index of the image. -/
theorem idx_map_of_inj (f : A →+ B) (hT : T ≤ S) (hf : ∀ x ∈ S, f x = 0 → x = 0) :
    (T.map f).relIndex (S.map f) = T.relIndex S := by
  rw [← relIndex_comap, ← inf_relIndex_right, ← inf_relIndex_right T]
  congr 1; ext x
  refine ⟨?_, fun hx => ⟨⟨x, hx.1, rfl⟩, hx.2⟩⟩
  rintro ⟨⟨y, hy, e⟩, hx⟩
  have := hf (y - x) (sub_mem (hT hy) hx) (by rw [map_sub, e, sub_self])
  exact ⟨sub_eq_zero.1 this ▸ hy, hx⟩

end

end OrbitGeom.Tor
