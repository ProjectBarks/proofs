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

public import HomologyGrowth.CheapRebuilding.Sub
public import HomologyGrowth.Shared.Base

@[expose] public section

/-!
# Complexes of lists
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
open Shared

variable {α : Type} {G : Type} [Group G]

theorem mapDomain_eq_push {β : Type} (e : α → β) (c : Ch α) : Finsupp.mapDomain e c = push e c := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => rw [Finsupp.mapDomain_add, hc, hd, map_add]
  | hs b a => simp

theorem bdL_cons (a : α) (l : List α) : bdL (a :: l) = bs l - push (List.cons a) (bdL l) := by
  rw [bdL, mapDomain_eq_push]

@[simp] theorem bd_bs (l : List α) : bd α (bs l) = bdL l := by simp [bd]

theorem bd_cons (a : α) (c : Ch (List α)) :
    bd α (push (List.cons a) c) = c - push (List.cons a) (bd α c) :=
  mp_apply_ext (f := bd α ∘ₗ push (List.cons a))
    (g := LinearMap.id - push (List.cons a) ∘ₗ bd α) (fun l => by simp [bdL_cons]) c

theorem bd_bdL (l : List α) : bd α (bdL l) = 0 := by
  induction l with
  | nil => simp [bdL]
  | cons a l ih => rw [bdL_cons, map_sub, bd_cons, bd_bs, ih]; simp

theorem supp_bdL (l : List α) : Supp (fun l' => ∃ k < l.length, l' = l.eraseIdx k) (bdL l) := by
  induction l with
  | nil => exact Supp.zero
  | cons a l ih =>
    rw [bdL_cons]
    refine (Supp.single ⟨0, by simp, rfl⟩ 1).sub (supp_push _ ih ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k + 1, by simpa using hk, rfl⟩

theorem bdL_map (e : α → α) (l : List α) : bdL (l.map e) = push (List.map e) (bdL l) := by
  induction l with
  | nil => simp [bdL]
  | cons a l ih =>
    rw [List.map_cons, bdL_cons, bdL_cons, ih, map_sub, push_single, push_push, push_push]; rfl

theorem isCx_bd : IsCx (List.length (α := α)) (bd α) :=
  ⟨fun l => by
    change Supp _ (bd α (bs l)); rw [bd_bs]
    exact (supp_bdL l).mono fun _ ⟨k, hk, e⟩ => by
      rw [e, List.length_eraseIdx_of_lt hk]; omega,
   mp_apply_ext (f := bd α ∘ₗ bd α) (g := 0) fun l => by simp [bd_bdL]⟩

theorem mem_chains {C : Set (List α)} {r : ℕ} {c : Ch (List α)} :
    c ∈ chains C r ↔ Supp (fun l => l ∈ C ∧ l.length = r) c := by
  rw [chains, Finsupp.mem_supported]
  exact ⟨fun h l hl => h (Finsupp.mem_support_iff.2 hl),
    fun h l hl => h l (Finsupp.mem_support_iff.1 hl)⟩

/-- The complex of all lists, with the action induced by an action on vertices. -/
abbrev lcx (A : Act G α) : Cx G :=
  ⟨List α, ⟨fun g => List.map (A.sm g), fun l => by
    change l.map (A.sm 1) = l; rw [funext A.one]; exact List.map_id' l,
    fun g h l => by
    change l.map (A.sm (g * h)) = (l.map (A.sm h)).map (A.sm g); simp [A.mul]⟩, List.length, bd α⟩

theorem lcx_good (A : Act G α) : (lcx A).Good :=
  ⟨isCx_bd, fun g l => List.length_map _, eqv_of fun g l => by
    change bd α (bs (l.map (A.sm g))) = push (List.map (A.sm g)) (bd α (bs l))
    rw [bd_bs, bd_bs, bdL_map]⟩

theorem lcx_aug (A : Act G α) : (lcx A).Aug :=
  ⟨[], rfl, fun _ h => List.eq_nil_of_length_eq_zero h⟩

theorem mem_lcx_stab (A : Act G α) (l : List α) (g : G) :
    g ∈ (lcx A).A.stab l ↔ ∀ a ∈ l, A.sm g a = a := by
  change l.map (A.sm g) = l ↔ _
  conv_lhs => rhs; rw [← List.map_id l]
  rw [List.map_inj_left]; rfl

/-- A face-closed invariant set of lists containing `[]`. -/
structure LCplx (A : Act G α) (C : Set (List α)) : Prop where
  nil : [] ∈ C
  face : ∀ l ∈ C, ∀ k < l.length, l.eraseIdx k ∈ C
  inv : ∀ g, ∀ l ∈ C, l.map (A.sm g) ∈ C

theorem LCplx.subC {A : Act G α} {C : Set (List α)} (h : LCplx A C) :
    Cx.SubC (lcx A) (· ∈ C) :=
  ⟨h.inv, fun l hl => by
    change Supp _ (bd α (bs l)); rw [bd_bs]
    exact (supp_bdL l).mono fun _ ⟨k, hk, e⟩ => e ▸ h.face l hl k hk,
   fun l hl => (List.eq_nil_of_length_eq_zero hl) ▸ h.nil⟩

theorem LCplx.ex {A : Act G α} {C : Set (List α)} (h : LCplx A C) {k : ℕ} (hk : Acyc C k) :
    h.subC.cx.Ex k := fun r hr => h.subC.exAt fun z hz hp hd => by
  obtain ⟨c, hc, e⟩ := hk r hr z (mem_chains.2 (hp.and hz)) hd
  exact ⟨c, (mem_chains.1 hc).mono fun _ h => h.2, (mem_chains.1 hc).mono fun _ h => h.1, e⟩

/-- The bar complex on all lists. -/
theorem lcplx_univ (A : Act G α) : LCplx A Set.univ := ⟨trivial, fun _ _ _ _ => trivial,
  fun _ _ _ => trivial⟩

theorem acyc_univ (a : α) (k : ℕ) : Acyc (Set.univ : Set (List α)) k := fun r _ z hz hd =>
  ⟨push (List.cons a) z, mem_chains.2 (supp_push _ (mem_chains.1 hz) fun l hl =>
    ⟨trivial, by simp [hl.2]⟩), by rw [bd_cons, hd]; simp⟩

/-! ### Order complexes -/

section ord
variable [PartialOrder α] [MulAction G α] {P : Set α}

theorem lcplx_ord (h : PosetAct G P) : LCplx (Act.of G α) (ordC P) :=
  ⟨⟨List.Pairwise.nil, by simp⟩,
   fun l hl k _ => ⟨hl.1.sublist (List.eraseIdx_sublist l k),
     fun a ha => hl.2 a (List.mem_of_mem_eraseIdx ha)⟩,
   fun g l hl => ⟨hl.1.map (g • ·) fun x y hxy => lt_of_le_not_ge (h.mono g x y hxy.le) fun h' =>
      hxy.not_ge (by simpa using h.mono g⁻¹ _ _ h'),
     fun a ha => by
       obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (show a ∈ l.map (g • ·) from ha)
       exact h.inv g b (hl.2 b hb)⟩⟩

theorem lcx_stab_eq (l : List α) : (lcx (Act.of G α)).A.stab l = stabL G l := by
  ext g
  rw [mem_lcx_stab]
  simp [stabL, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  rfl
end ord

end
end CheapRebuilding
