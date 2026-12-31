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

public import Fried.NormalForm.Walls

/-! An infinite orbit of walls under a symmetry of a wall system: all forward translates lie on
one side of the base wall, and all backward translates lie on one side. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.NormalForm

/-- A translation-invariant nesting of walls indexed by `ℤ`. -/
structure ZNest (f : ℤ → Bool) : Prop where
  sep : ∀ a b c : ℤ, a ≠ b → a ≠ c → b ≠ c → f (a - c) ≠ f (b - c) → f (b - a) = f (c - a)
  fin : {c : ℤ | c ≠ 0 ∧ c ≠ 1 ∧ f (0 - c) ≠ f (1 - c)}.Finite

namespace ZNest
variable {f : ℤ → Bool} (N : ZNest f)
include N

lemma scale {s : ℤ} (hs : s = 1 ∨ s = -1) : ZNest fun k => f (s * k) := by
  rcases hs with rfl | rfl
  · simpa using N
  refine ⟨fun a b c h1 h2 h3 h => ?_, ?_⟩
  · have := N.sep (-a) (-b) (-c) (by omega) (by omega) (by omega) (by
      rwa [show -a - -c = -1 * (a - c) by ring, show -b - -c = -1 * (b - c) by ring])
    rwa [show -b - -a = -1 * (b - a) by ring, show -c - -a = -1 * (c - a) by ring] at this
  · refine ((N.fin.image fun c => 1 - c)).subset ?_
    rintro c ⟨h0, h1, h⟩
    refine ⟨1 - c, ⟨by omega, by omega, ?_⟩, by ring⟩
    rw [show (0 : ℤ) - (1 - c) = -1 * (1 - c) by ring, show (1 : ℤ) - (1 - c) = -1 * (0 - c) by ring]
    exact h.symm

/-- If `s` and `-s` lie on different sides, so do all their multiples. -/
lemma ordered {s : ℤ} (hs : 0 < s) (h : f s ≠ f (-s)) (m : ℕ) :
    f ((m + 1) * s) = f s ∧ f (-((m + 1) * s)) = f (-s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨i1, i2⟩ := ih
    have hp : (0 : ℤ) < (m + 1) * s := by positivity
    push_cast
    rw [show ((m : ℤ) + 1 + 1) * s = (m + 1) * s + s by ring]
    generalize ((m : ℤ) + 1) * s = t at *
    constructor
    · have := N.sep 0 (t + s) t (by omega) (by omega) (by omega) (by
        rw [zero_sub, add_sub_cancel_left, i2]; exact h.symm)
      rw [sub_zero, sub_zero] at this; exact this.trans i1
    · have := N.sep 0 (-(t + s)) (-t) (by omega) (by omega) (by omega) (by
        rw [show (0 : ℤ) - -t = t by ring, show -(t + s) - -t = -s by ring, i1]; exact h)
      rw [sub_zero, sub_zero] at this; exact this.trans i2

lemma comb_aux (h : f 1 = f (-1)) {k : ℤ} (hk : 2 ≤ k) (h1 : f (1 - k) = f 1) (h2 : f k ≠ f 1) :
    False := by
  have h3 : f (-k) = f 1 := by
    by_contra h3
    have := N.sep 0 1 k (by omega) (by omega) (by omega) (by
      rw [zero_sub, h1]; exact h3)
    rw [sub_zero, sub_zero] at this; exact h2 this.symm
  have ho := N.ordered (s := k) (by omega) (h3 ▸ h2)
  have h4 : ∀ m : ℕ, f ((m + 1) * k + 1) = f 1 := fun m => by
    have hp : (0 : ℤ) < (m + 1) * k := by positivity
    have := N.sep 0 ((m + 1) * k + 1) 1 (by omega) (by omega) (by omega) (by
      rw [zero_sub, add_sub_cancel_right, (ho m).1, ← h]; exact h2.symm)
    rwa [sub_zero, sub_zero] at this
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => -(((m : ℤ) + 1) * k))
    (fun a b e => ?_) (fun m => ?_) N.fin
  · have := mul_right_cancel₀ (show k ≠ 0 by omega) (neg_injective e); omega
  · have hp : (0 : ℤ) < (m + 1) * k := by positivity
    refine ⟨by omega, by omega, ?_⟩
    rw [show (0 : ℤ) - -((m + 1) * k) = (m + 1) * k by ring,
      show (1 : ℤ) - -((m + 1) * k) = (m + 1) * k + 1 by ring, (ho m).1, h4]
    exact h2

lemma comb (h : f 1 = f (-1)) (m : ℕ) : f (m + 1) = f 1 ∧ f (-(m + 1)) = f 1 := by
  induction m with
  | zero => simpa using h.symm
  | succ m ih =>
    obtain ⟨i1, i2⟩ := ih
    push_cast
    constructor
    · by_contra h2
      exact N.comb_aux h (k := m + 1 + 1) (by omega) (by rw [← i2]; congr 1) h2
    · by_contra h2
      have N' := N.scale (s := -1) (.inr rfl)
      refine N'.comb_aux (k := m + 1 + 1) (by simpa using h.symm) (by omega) ?_ ?_
      · rw [show -1 * (1 - ((m : ℤ) + 1 + 1)) = m + 1 by ring, i1]; simpa using h
      · rw [neg_one_mul, neg_one_mul, ← h]; exact h2

/-- All forward translates lie on one side. -/
theorem fwd (m : ℕ) : f (m + 1) = f 1 := by
  by_cases h : f 1 = f (-1)
  · exact (N.comb h m).1
  · simpa using (N.ordered one_pos h m).1

theorem bwd (m : ℕ) : f (-(m + 1)) = f (-1) := by
  simpa using (N.scale (s := -1) (.inr rfl)).fwd m

end ZNest
end Fried.NormalForm
