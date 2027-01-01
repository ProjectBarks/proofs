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

/-!
# Quadruples of cycles

For a finite commutative group `G`, `a b : G` and a map `σ : G → G`, the quadruple of `x`
consists of `x`, `σ x`, `b x`, `σ (b x)`. `IsQuadFamily a b σ S` says that the cycles of
`⟨a⟩` through the points of the quadruples of the `x ∈ S` are pairwise distinct.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open Finset

variable {G : Type*} [CommGroup G]

/-- The cycles of multiplication by `a`. -/
abbrev Cyc (a : G) := G ⧸ Subgroup.zpowers a

/-- The cycle of `x`. -/
abbrev cyc (a x : G) : Cyc a := (x : G ⧸ Subgroup.zpowers a)

theorem cyc_pow_mul (a x : G) (j : ℕ) : cyc a (a ^ j * x) = cyc a x := by
  rw [cyc, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2
    (pow_mem (Subgroup.mem_zpowers a) j), one_mul]

theorem cyc_mul_self (a x : G) : cyc a (a * x) = cyc a x := by
  simpa only [pow_one] using cyc_pow_mul a x 1

theorem exists_pow_of_cyc_eq [Finite G] {a x y : G} (h : cyc a x = cyc a y) :
    ∃ j : ℕ, y = a ^ j * x := by
  classical
  rw [cyc, cyc, QuotientGroup.eq] at h
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.2 h
  exact ⟨j, by rw [show a ^ j = x⁻¹ * y from hj, mul_comm, mul_inv_cancel_left]⟩

theorem exists_pow_lt_of_cyc_eq [Finite G] {a x y : G} (h : cyc a x = cyc a y) :
    ∃ j < orderOf a, y = a ^ j * x := by
  obtain ⟨j, rfl⟩ := exists_pow_of_cyc_eq h
  exact ⟨j % orderOf a, Nat.mod_lt _ (orderOf_pos a), by rw [pow_mod_orderOf]⟩

theorem cyc_mul_congr {a x y : G} (b : G) (h : cyc a x = cyc a y) :
    cyc a (b * x) = cyc a (b * y) := by
  simp only [cyc, QuotientGroup.mk_mul] at h ⊢; rw [h]

/-- The point of the quadruple of `x` indexed by `p = (apply σ, apply b)`. -/
def quad (b : G) (σ : G → G) (x : G) (p : Bool × Bool) : G :=
  let y := if p.2 then b * x else x
  if p.1 then σ y else y

@[simp] theorem quad_ff (b : G) (σ : G → G) (x : G) : quad b σ x (false, false) = x := rfl
@[simp] theorem quad_ft (b : G) (σ : G → G) (x : G) : quad b σ x (false, true) = b * x := rfl
@[simp] theorem quad_tf (b : G) (σ : G → G) (x : G) : quad b σ x (true, false) = σ x := rfl
@[simp] theorem quad_tt (b : G) (σ : G → G) (x : G) : quad b σ x (true, true) = σ (b * x) :=
  rfl

/-- The cycles through the quadruples of the points of `S` are pairwise distinct. -/
def IsQuadFamily (a b : G) (σ : G → G) (S : Finset G) : Prop :=
  Function.Injective fun p : S × Bool × Bool => cyc a (quad b σ p.1 p.2)

theorem IsQuadFamily.cyc_eq {a b : G} {σ : G → G} {S : Finset G} (h : IsQuadFamily a b σ S)
    {x y : G} (hx : x ∈ S) (hy : y ∈ S) {p q : Bool × Bool}
    (e : cyc a (quad b σ x p) = cyc a (quad b σ y q)) : x = y ∧ p = q := by
  have := @h (⟨x, hx⟩, p) (⟨y, hy⟩, q) e
  simpa using this

/-- Greedy selection: if every member of `C` conflicts with at most `m` members of `C`
(itself included), some `S ⊆ C` without conflicts has `|C| ≤ m |S|`. -/
theorem exists_indep_subset {α : Type*} [DecidableEq α] (C : Finset α) (R : α → α → Prop)
    [DecidableRel R] (hR : ∀ x y, R x y → R y x) (m : ℕ)
    (hm : ∀ x ∈ C, (C.filter fun y => y = x ∨ R x y).card ≤ m) :
    ∃ S ⊆ C, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R x y) ∧ C.card ≤ m * S.card := by
  classical
  let ok : Finset α → Prop := fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R x y
  obtain ⟨S, hS, hmax⟩ := exists_max_image (C.powerset.filter ok) card
    ⟨∅, by simp [ok]⟩
  rw [mem_filter, mem_powerset] at hS
  refine ⟨S, hS.1, hS.2, ?_⟩
  have hsub : C ⊆ S.biUnion fun x => C.filter fun y => y = x ∨ R x y := by
    intro z hz
    by_contra hno
    simp only [mem_biUnion, mem_filter, not_exists, not_and, not_or] at hno
    have hzS : z ∉ S := fun h => (hno z h hz).1 rfl
    have hins : ok (insert z S) := by
      intro x hx y hy hxy
      rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
      · exact absurd rfl hxy
      · exact fun h => (hno y hy' hz).2 (hR _ _ h)
      · exact (hno x hx' hz).2
      · exact hS.2 x hx' y hy' hxy
    have := hmax _ (mem_filter.2 ⟨mem_powerset.2 (insert_subset hz hS.1), hins⟩)
    rw [card_insert_of_notMem hzS] at this
    omega
  calc C.card ≤ (S.biUnion fun x => C.filter fun y => y = x ∨ R x y).card := card_le_card hsub
    _ ≤ ∑ x ∈ S, (C.filter fun y => y = x ∨ R x y).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, m := sum_le_sum fun x hx => hm x (hS.1 hx)
    _ = m * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- From a set `P` of points whose quadruples consist of four distinct cycles each, one
extracts a quadruple family with `|P| ≤ 16 r |S|`, `r` the order of `a`. Each of the four
maps `x ↦ quad b σ x p` must induce an injection on cycles. -/
theorem exists_quadFamily [Fintype G] (a b : G) (σ : G → G)
    (hσ : ∀ x y, cyc a (σ x) = cyc a (σ y) → cyc a x = cyc a y) (P : Finset G)
    (hP : ∀ x ∈ P, Function.Injective fun p => cyc a (quad b σ x p)) :
    ∃ S ⊆ P, IsQuadFamily a b σ S ∧ P.card ≤ 16 * orderOf a * S.card := by
  classical
  have hinj : ∀ (p : Bool × Bool) x y, cyc a (quad b σ x p) = cyc a (quad b σ y p) →
      cyc a x = cyc a y := by
    have hb : ∀ x y, cyc a (b * x) = cyc a (b * y) → cyc a x = cyc a y := fun x y h => by
      simpa using cyc_mul_congr b⁻¹ h
    rintro ⟨_ | _, _ | _⟩ x y h
    exacts [h, hb _ _ h, hσ _ _ h, hb _ _ (hσ _ _ h)]
  -- one representative per cycle
  let C : Finset G := (P.image (cyc a)).attach.image fun c => (mem_image.1 c.2).choose
  have hC : ∀ x ∈ C, x ∈ P := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := mem_image.1 hx
    exact (mem_image.1 c.2).choose_spec.1
  have hCc : Set.InjOn (cyc a) C := by
    intro x hx y hy h
    obtain ⟨c, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨d, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rw [(mem_image.1 c.2).choose_spec.2, (mem_image.1 d.2).choose_spec.2] at h
    rw [Subtype.ext h]
  have hcard : P.card ≤ orderOf a * C.card := by
    have h1 : C.card = (P.image (cyc a)).card := by
      rw [card_image_of_injective _ fun c d h => Subtype.ext (by
        rw [← (mem_image.1 c.2).choose_spec.2, ← (mem_image.1 d.2).choose_spec.2]
        exact congrArg _ h), card_attach]
    rw [h1]
    refine card_le_mul_card_image P _ fun c hc => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    refine (card_le_card (t := (range (orderOf a)).image fun j => a ^ j * x) ?_).trans
      (card_image_le.trans (card_range _).le)
    intro y hy
    obtain ⟨j, hj, rfl⟩ := exists_pow_lt_of_cyc_eq (mem_filter.1 hy).2.symm
    exact mem_image_of_mem _ (mem_range.2 hj)
  let R : G → G → Prop := fun x y => ∃ p q, cyc a (quad b σ x p) = cyc a (quad b σ y q)
  obtain ⟨S, hS, hSR, hSc⟩ := exists_indep_subset C R (fun x y ⟨p, q, h⟩ => ⟨q, p, h.symm⟩) 16
    fun x _ => by
      let F : (Bool × Bool) × Bool × Bool → Finset G := fun r =>
        C.filter fun y => cyc a (quad b σ x r.1) = cyc a (quad b σ y r.2)
      have hF : ∀ r, (F r).card ≤ 1 := fun r => card_le_one.2 fun y hy z hz => by
        rw [mem_filter] at hy hz
        exact hCc hy.1 hz.1 (hinj r.2 _ _ (hy.2.symm.trans hz.2))
      calc _ ≤ (univ.biUnion F).card := card_le_card fun y hy => by
            rw [mem_filter] at hy
            obtain ⟨p, q, h⟩ : R x y := hy.2.elim (fun e => ⟨(false, false), (false, false),
              by rw [e]⟩) id
            exact mem_biUnion.2 ⟨(p, q), mem_univ _, mem_filter.2 ⟨hy.1, h⟩⟩
        _ ≤ ∑ r, (F r).card := card_biUnion_le
        _ ≤ ∑ _r : (Bool × Bool) × Bool × Bool, 1 := sum_le_sum fun r _ => hF r
        _ = 16 := by simp
  refine ⟨S, fun x hx => hC x (hS hx), ?_, ?_⟩
  · rintro ⟨⟨x, hx⟩, p⟩ ⟨⟨y, hy⟩, q⟩ h
    by_cases hxy : x = y
    · subst hxy; rw [@hP x (hC x (hS hx)) p q h]
    · exact absurd ⟨p, q, h⟩ (hSR x hx y hy hxy)
  · calc P.card ≤ orderOf a * C.card := hcard
      _ ≤ orderOf a * (16 * S.card) := Nat.mul_le_mul_left _ hSc
      _ = _ := by ring

end LayerLib
