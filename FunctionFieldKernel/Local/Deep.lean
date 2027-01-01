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

public import FunctionFieldKernel.Local.Comm
public import FunctionFieldKernel.Local.Sphere
public import FunctionFieldKernel.Layer2.Depth

/-!
# The local data of the nonabelian window

A finite continuous quotient of `K(m)` of order at most `n` has nilpotency class at most
`n`, so by Lemma 18(a) it kills `K((n+1) m)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace LocalGroup

open Subgroup

/-- In a finite group the lower central series of a subgroup stabilizes within `|Q|` steps. -/
theorem lowerCentralSeries_stable {Q : Type*} [Group Q] [Finite Q] (R : Subgroup Q) {N n : ℕ}
    (hN : R.lowerCentralSeries N = ⊥) (hn : Nat.card Q ≤ n) : R.lowerCentralSeries n = ⊥ := by
  have stay : ∀ i, R.lowerCentralSeries (i + 1) = R.lowerCentralSeries i →
      ∀ j, R.lowerCentralSeries (i + j) = R.lowerCentralSeries i := fun i hi j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc, lowerCentralSeries_succ, ih, ← lowerCentralSeries_succ, hi]
  have key : ∀ i, R.lowerCentralSeries i = ⊥ ∨ Nat.card (R.lowerCentralSeries i) + i ≤ Nat.card Q := by
    intro i
    induction i with
    | zero => exact Or.inr (card_le_card_group _)
    | succ i ih =>
      rcases ih with ih | ih
      · exact Or.inl (le_bot_iff.1 (ih ▸ R.lowerCentralSeries_antitone (Nat.le_succ i)))
      by_cases h : R.lowerCentralSeries (i + 1) = R.lowerCentralSeries i
      · left
        rw [h, ← stay i h N, add_comm]
        exact le_bot_iff.1 (hN ▸ R.lowerCentralSeries_antitone (Nat.le_add_right N i))
      · right
        have : Nat.card (R.lowerCentralSeries (i + 1)) < Nat.card (R.lowerCentralSeries i) :=
          card_lt_of_lt (lt_of_le_of_ne (R.lowerCentralSeries_antitone (Nat.le_succ i)) h)
        omega
  rcases key n with h | h
  · exact h
  · have := Nat.card_pos (α := R.lowerCentralSeries n); omega

variable {F : Type} [Field F] [LField F]

/-- A subgroup normalized by `K(m)`, of index at most `n` and containing some `K(N)`,
contains `K((n+1) m)`. -/
theorem cong_le_of_relIndex_le (h2 : vl (2 : F) = 1) {n m N : ℕ} (hm : 1 ≤ m)
    {H : Subgroup (G F)} (hN : cong F N ≤ H)
    (hnorm : ∀ x ∈ cong F m, ∀ h ∈ H, x * h * x⁻¹ ∈ H)
    (hi : H.relIndex (cong F m) ≤ n) : cong F ((n + 1) * m) ≤ H := by
  let H' := H.subgroupOf (cong F m)
  have : H'.Normal := ⟨fun h hh x => hnorm x x.2 h hh⟩
  have h0 : (cong F N).relIndex (cong F m) ≠ 0 :=
    fun h => (relIndex_cong_le (F := F) N).1 (relIndex_eq_zero_of_le_right (cong_le_K m) h)
  have : Finite (cong F m ⧸ H') := Nat.finite_of_card_ne_zero
    (ne_zero_of_dvd_ne_zero h0 (relIndex_dvd_of_le_left _ hN))
  let f := QuotientGroup.mk' H'
  have hf : ∀ g : cong F m, f g = 1 ↔ (g : G F) ∈ H := fun g => QuotientGroup.eq_one_iff g
  have hfN : ∀ g : cong F m, (g : G F) ∈ cong F N → f g = 1 := fun g hg => (hf g).2 (hN hg)
  have hser : ∀ i, (cong F m).lowerCentralSeries i ≤ cong F (m + i) := fun i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [lowerCentralSeries_succ, commutator_le]
      exact fun x hx y hy => cong_anti (by omega) (cm_mem_cong (ih hx) hy)
  have hbot : (⊤ : Subgroup (cong F m ⧸ H')).lowerCentralSeries N = ⊥ := by
    rw [← QuotientGroup.range_mk' H', MonoidHom.range_eq_map, ← map_lowerCentralSeries,
      Subgroup.map_eq_bot_iff]
    intro g hg
    refine hfN g (cong_anti (Nat.le_add_left N m) (hser N ?_))
    rw [← top_subtype_lowerCentralSeries]
    exact ⟨g, hg, rfl⟩
  intro g hg
  have hgm : g ∈ cong F m := cong_anti (Nat.le_mul_of_pos_left m (Nat.succ_pos n)) hg
  exact (hf ⟨g, hgm⟩).1 (cong_le_ker_of_nilpotent h2 hm f hfN
    (lowerCentralSeries_stable ⊤ hbot hi) hg)

variable (F) in
/-- The local data of the nonabelian window for `SL₂(F)`. -/
def loc2 (h2 : vl (2 : F) = 1) : LayerWindow.Loc (G F) where
  K := cong F
  K_anti _ _ h := cong_anti h
  sphere := sphere F
  stable _ _ hk _ hy := LayerWindow.stable_of_orbit rfl hk hy
  q := q F ^ 2
  one_lt_q := Nat.one_lt_pow two_ne_zero one_lt_q
  card l _ := by rw [← pow_mul]; exact ⟨finite_sphere l, le_ncard_sphere l⟩
  c := 2
  fix _ _ hg _ hy := sphere_fix hg hy
  shallow := Shal
  moves _ hl _ hg := sphere_moves hl hg
  deep n := ⟨n + 1, fun _ hm _ ⟨_, hN⟩ => cong_le_of_relIndex_le h2 hm hN⟩

end LocalGroup

end
