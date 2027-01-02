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

public import ThinPart.LevelTheory.LevelBound

@[expose] public section

set_option linter.all false

/-!
# Scalars in distinct classes modulo `π ^ a`
-/

namespace LevelTheory

open Finset

noncomputable section

/-- A ring of integers `O` in `F` acting on the filtered lattice `S`, with residue field of
size `q`. -/
structure DVRData {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (S : FiltLie F V)
    (q : ℕ) where
  O : Subring F
  π_mem : S.π ∈ O
  smul_mem : ∀ c ∈ O, ∀ (j : ℤ) (x : V), x ∈ S.L j → c • x ∈ S.L j
  /-- Every nonzero element of `O` is a unit times a power of `π`. -/
  factor : ∀ c ∈ O, c ≠ 0 → ∃ (i : ℕ) (u : F), u ∈ O ∧ u⁻¹ ∈ O ∧ u ≠ 0 ∧ c = u * S.π ^ i
  /-- Representatives of the residue field. -/
  R : Fin q → F
  R_mem : ∀ r, R r ∈ O
  R_inj : ∀ r r', r ≠ r' → (R r - R r') * S.π⁻¹ ∉ O

namespace DVRData

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {S : FiltLie F V} {q : ℕ}
  (D : DVRData S q)

/-- The element with digits `d`. -/
def digits : (a : ℕ) → (Fin a → Fin q) → F
  | 0, _ => 0
  | a + 1, d => D.R (d 0) + S.π * digits a (Fin.tail d)

theorem digits_mem (a : ℕ) (d : Fin a → Fin q) : D.digits a d ∈ D.O := by
  induction a with
  | zero => exact zero_mem _
  | succ a ih => exact add_mem (D.R_mem _) (mul_mem D.π_mem (ih _))

theorem digits_sub : ∀ (a : ℕ) (d d' : Fin a → Fin q), d ≠ d' →
    ∃ i < a, ∃ c ∈ D.O, c * S.π⁻¹ ∉ D.O ∧ D.digits a d - D.digits a d' = S.π ^ i * c
  | 0, _, _, h => absurd (Subsingleton.elim _ _) h
  | a + 1, d, d', h => by
    have hπ := S.π_ne
    by_cases h0 : d 0 = d' 0
    · have ht : Fin.tail d ≠ Fin.tail d' := fun e => h (by
        rw [← Fin.cons_self_tail d, ← Fin.cons_self_tail d', h0, e])
      obtain ⟨i, hi, c, hc, hc', e⟩ := digits_sub a _ _ ht
      exact ⟨i + 1, by omega, c, hc, hc', by simp only [digits, h0]; linear_combination S.π * e⟩
    · refine ⟨0, by omega, D.R (d 0) - D.R (d' 0) + S.π * (D.digits a (Fin.tail d) -
        D.digits a (Fin.tail d')), add_mem (sub_mem (D.R_mem _) (D.R_mem _))
        (mul_mem D.π_mem (sub_mem (D.digits_mem _ _) (D.digits_mem _ _))), fun hm => ?_,
        by simp only [digits]; ring⟩
      refine D.R_inj _ _ h0 ?_
      have := sub_mem hm (sub_mem (D.digits_mem a (Fin.tail d)) (D.digits_mem a (Fin.tail d')))
      convert this using 1
      field_simp; ring

theorem scalars_fun (D : DVRData S q) (a : ℕ) : S.Scalars a (Fin a → Fin q) := by
  intro w hw
  refine ⟨fun d => D.digits a d • w, fun d => D.smul_mem _ (D.digits_mem a d) 0 w hw,
    fun d d' h => ?_⟩
  obtain ⟨i, hi, c, hc, hc', e⟩ := D.digits_sub a d d' h
  have hπ := S.π_ne
  have hc0 : c ≠ 0 := fun h => hc' (by simp [h])
  obtain ⟨k, u, hu, hu', hu0, rfl⟩ := D.factor c hc hc0
  obtain _ | k := k
  · exact ⟨i, u, hi, hu0, by rw [← sub_smul, e]; congr 1; simp; ring, D.smul_mem _ hu'⟩
  · refine absurd ?_ hc'
    convert mul_mem hu (pow_mem D.π_mem k) using 1
    field_simp; ring

/-- `q ^ a` scalars in distinct classes modulo `π ^ a`. -/
theorem scalars (D : DVRData S q) (a : ℕ) : S.Scalars a (Fin (q ^ a)) := by
  intro w hw
  obtain ⟨W, hW, h⟩ := D.scalars_fun a w hw
  exact ⟨fun c => W (finFunctionFinEquiv.symm c), fun c => hW _,
    fun c d hcd => h _ _ (finFunctionFinEquiv.symm.injective.ne hcd)⟩

end DVRData

end

end LevelTheory
