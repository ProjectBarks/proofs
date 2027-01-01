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

public import CubicKernel.Base
public import CubicKernel.Encoding.Loc

@[expose] public section

/-! # Orders of SO3 and SL3 over prime fields -/

set_option linter.all false

namespace CubicKernel.Arith.En

open Matrix Finset CubicKernel.Core CubicKernel.Core.BB CubicKernel.Forms

attribute [local instance] Classical.propDecidable

noncomputable section

/-- A bound for the order of `SO₃(𝔽_p)`. -/
def so (p : ℕ) : ℕ := if p = 2 then 2 ^ 9 else p * (p ^ 2 - 1)

/-- Slack at `p = 2`. -/
def sl2 (p : ℕ) : ℕ := if p = 2 then 2 ^ 20 else 1

theorem two_ne {p : ℕ} [Fact p.Prime] (h : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])

theorem card_fr_le_so {p : ℕ} [hp : Fact p.Prime] {A : M3 (ZMod p)} (hA : Unimod A) :
    (fr A A).card ≤ so p := by
  unfold so
  split_ifs with h2
  · subst h2
    exact (card_le_univ _).trans (le_of_eq (by rw [← Nat.card_eq_fintype_card, Matrix.card_matrix]; simp))
  have hc := (show A.IsSymm from hA.1).natCard_isometryMatrices_eq_of_card_eq_two_mul_add_one
    (by rwa [ZMod.ringChar_zmod_n]) (by simp [hA.2]) (m := 1) (by simp)
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  have hc' : Nat.card (isometryMatrices A) = 2 * (p * (p ^ 2 - 1)) := by
    apply Nat.cast_injective (R := ℤ)
    rw [hc, ZMod.card]; push_cast [h1]; simp; ring
  have hne : (1 : ZMod p) ≠ -1 := fun h => two_ne h2 (by linear_combination h)
  let f : Bool × fr A A → isometryMatrices A := fun x =>
    ⟨if x.1 then x.2.1 else -x.2.1, by
      have := (mem_fr.1 x.2.2).2
      rw [mem_isometryMatrices]; split_ifs
      · exact this
      · simpa [pb] using this⟩
  have hd : ∀ X ∈ fr A A, ∀ Y ∈ fr A A, -X ≠ Y := fun X hX Y hY e => by
    have := congrArg det e
    rw [det_neg, (mem_fr.1 hX).1, (mem_fr.1 hY).1] at this
    rw [Fintype.card_fin] at this; exact hne (by linear_combination -this)
  have hf : Function.Injective f := by
    rintro ⟨a, X, hX⟩ ⟨b, Y, hY⟩ e
    have e' := congrArg Subtype.val e
    cases a <;> cases b <;> simp only [f, Bool.false_eq_true, ite_false, ite_true, neg_inj] at e'
    · subst e'; rfl
    · exact absurd e' (hd X hX Y hY)
    · exact absurd e'.symm (hd Y hY X hX)
    · subst e'; rfl
  have := Nat.card_le_card_of_injective f hf
  rw [hc', Nat.card_prod] at this
  simpa using this

theorem arith {p : ℕ} (hp : 2 ≤ p) : (p * (p ^ 2 - 1)) ^ 2 * p ^ 2 * (p - 1) ≤
    (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  generalize hP : k + 1 = P
  have hk : P = k + 1 := hP.symm
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_pow 2 P (by omega))
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_pow 3 P (by omega))
  have h3 : P ^ 3 = P * a + P := by rw [pow_succ', ha]; ring
  have h4 : P ^ 3 = P ^ 2 * k + P ^ 2 := by rw [pow_succ, ← mul_add_one, ← hk]
  have hab : P * a ≤ b := by omega
  rw [h3, Nat.add_sub_cancel, ← h3, h4, Nat.add_sub_cancel, ← h4, ha, hb, hk]
  simp only [Nat.add_sub_cancel]
  rw [← hk]
  calc (P * a) ^ 2 * (a + 1) * k = (P * a) * (P * a) * ((a + 1) * k) := by ring
    _ ≤ _ := by gcongr

theorem so_sq_le {p : ℕ} [hp : Fact p.Prime] :
    so p ^ 2 * p ^ 2 ≤ sl2 p * Nat.card (SL3 (ZMod p)) := by
  unfold so sl2
  split_ifs with h2
  · subst h2
    exact le_trans (by norm_num) (Nat.le_mul_of_pos_right _ Nat.card_pos)
  rw [one_mul, Matrix.card_SL_field, ZMod.card, Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.out.one_lt),
    Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  exact arith hp.out.two_le

end

end CubicKernel.Arith.En
