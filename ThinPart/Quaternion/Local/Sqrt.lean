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

public import ThinPart.Quaternion.Local.Field

@[expose] public section

set_option linter.all false

/-!
# Square roots in a local field

Newton's method for `z² = d`, valid in every residue characteristic, and its consequences
for units in odd residue characteristic.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Local

variable {F : Type} [Field F] [LField F]

/-- One Newton step for square roots. -/
theorem sqrt_step {d a : F} {e i : ℤ} (ha : a ≠ 0) (he : ord (2 * a) = e) (hi : 0 ≤ i)
    (h : Sm (2 * e + 1 + i) (a ^ 2 - d)) :
    ∃ a', Sm (e + 1 + i) (a' - a) ∧ Sm (2 * e + 1 + (i + 1)) (a' ^ 2 - d) := by
  have h2 : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  obtain ⟨t, hte⟩ : ∃ t, t * (2 * a) = a ^ 2 - d := ⟨_, inv_mul_cancel_right₀ h2 _⟩
  have hts : Sm (e + 1 + i) t := by
    refine (sm_mul_iff' (y := 2 * a) h2).1 ?_
    rw [hte, he]
    exact h.mono (by omega)
  refine ⟨a - t, by simpa using hts.neg, ?_⟩
  have : (a - t) ^ 2 - d = t * t := by linear_combination -hte
  rw [this]
  exact hts.mul' hts (by omega)

theorem ord_two_mul_eq {a a' : F} {e : ℤ} (ha : a ≠ 0) (he : ord (2 * a) = e)
    (h : Sm (e + 1) (a' - a)) : a' ≠ 0 ∧ ord (2 * a') = e := by
  subst he
  have h2 : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hd : Sm (ord (2 * a) + 1) (2 * a' - 2 * a) := by
    rw [← mul_sub]; exact Sm.two.mul' h (by omega)
  have h3 : Sm (ord (2 * a)) (2 * a') := (sm_congr (hd.mono (by omega))).2 (sm_ord _)
  have h4 : ¬ Sm (ord (2 * a) + 1) (2 * a') := fun H => not_sm_ord_succ h2 ((sm_congr hd).1 H)
  exact ⟨right_ne_zero_of_mul (ne_zero_of_not_sm h4), ord_eq_of_sm h3 h4⟩

/-- Iterating a refinement step. -/
theorem exists_chain {X : Type*} (P : ℕ → X → Prop) (R : ℕ → X → X → Prop) {x₀ : X}
    (h₀ : P 0 x₀) (step : ∀ i x, P i x → ∃ y, P (i + 1) y ∧ R i x y) :
    ∃ f : ℕ → X, f 0 = x₀ ∧ (∀ i, P i (f i)) ∧ ∀ i, R i (f i) (f (i + 1)) := by
  let s : (i : ℕ) → {x // P i x} := fun i =>
    Nat.rec ⟨x₀, h₀⟩ (fun i x => ⟨(step i x.1 x.2).choose, (step i x.1 x.2).choose_spec.1⟩) i
  exact ⟨fun i => (s i).1, rfl, fun i => (s i).2,
    fun i => (step i (s i).1 (s i).2).choose_spec.2⟩

/-- **Hensel's lemma for square roots.** If `e = ord (2a)` and `a² ≡ d mod ϖ^(2e+1)`, then
`d` has a square root `z ≡ a mod ϖ^(e+1)`. -/
theorem exists_sqrt_near' {d a : F} {e : ℤ} (ha : a ≠ 0) (he : ord (2 * a) = e)
    (h : Sm (2 * e + 1) (a ^ 2 - d)) : ∃ z : F, z ^ 2 = d ∧ Sm (e + 1) (z - a) := by
  obtain ⟨f, hf0, hf, hs⟩ := exists_chain
    (fun i x => Sm (e + 1) (x - a) ∧ Sm (2 * e + 1 + i) (x ^ 2 - d))
    (fun i x y => Sm (e + 1 + i) (y - x)) (x₀ := a) ⟨by simp, by simpa using h⟩
    fun i x hx => by
      obtain ⟨hx0, hxe⟩ := ord_two_mul_eq ha he hx.1
      obtain ⟨y, hy1, hy2⟩ := sqrt_step hx0 hxe (Int.natCast_nonneg i) hx.2
      exact ⟨y, ⟨sm_trans (hy1.mono (by omega)) hx.1, hy2.mono (by push_cast; omega)⟩, hy1⟩
  obtain ⟨z, hz⟩ := exists_limit (c := e + 1) f hs
  have hza : Sm (e + 1) (z - a) := by simpa [hf0] using hz 0
  refine ⟨z, sub_eq_zero.1 (eq_zero_of_forall_sm fun n => ?_), hza⟩
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (n : ℤ) ≤ e + 1 + i + e ∧ (n : ℤ) ≤ 2 * e + 1 + i :=
    ⟨(n - 2 * e).toNat, by have := Int.self_le_toNat (n - 2 * e); omega⟩
  obtain ⟨-, hxe⟩ := ord_two_mul_eq ha he (hf i).1
  have hsum : Sm e (z + f i) := by
    have : z + f i = (z - f i) + 2 * f i := by ring
    rw [this]
    refine ((hz i).mono (by omega)).add ?_
    have := sm_ord (2 * f i); rwa [hxe] at this
  have : z ^ 2 - d = (z - f i) * (z + f i) + (f i ^ 2 - d) := by ring
  rw [this]
  exact ((hz i).mul' hsum hi.1).add ((hf i).2.mono hi.2)

theorem exists_sqrt_near {d a : F} (ha : a ≠ 0) (h : Sm (2 * ord (2 * a) + 1) (a ^ 2 - d)) :
    ∃ z : F, z ^ 2 = d ∧ Sm (ord (2 * a) + 1) (z - a) := exists_sqrt_near' ha rfl h

theorem sm_two_mul_iff (hp : rc F ≠ 2) {k : ℤ} {x : F} : Sm k (2 * x) ↔ Sm k x := by
  rw [mul_comm, sm_unit_mul_iff (unit_two hp)]

/-- Hensel's lemma for square roots of units in odd residue characteristic. -/
theorem exists_sqrt (hp : rc F ≠ 2) {d a : F} (hd : vl d = 1)
    (h : Sm 1 (a ^ 2 - d)) : ∃ z : F, z ^ 2 = d := by
  have ha1 : vl a = 1 := unit_of_sq (unit_of_sm_sub hd h)
  have he : ord (2 * a) = 0 := (vl_eq_one_iff.1 (unit_mul (unit_two hp) ha1)).2
  obtain ⟨z, hz, -⟩ := exists_sqrt_near (ne_zero_of_unit ha1) (d := d) (by simpa [he] using h)
  exact ⟨z, hz⟩

theorem red_sq {x : F} (hx : Sm 0 x) : red (x ^ 2) = red x ^ 2 := by
  rw [sq, sq, red_mul hx hx]

/-- A unit is a square iff its residue is. -/
theorem exists_sqrt_iff (hp : rc F ≠ 2) {d : F} (hd : vl d = 1) :
    (∃ z : F, z ^ 2 = d) ↔ IsSquare (red d) := by
  constructor
  · rintro ⟨z, rfl⟩
    have hz := sm_of_unit (unit_of_sq hd)
    exact ⟨red z, by rw [sq, red_mul hz hz]⟩
  · rintro ⟨s, hs⟩
    refine exists_sqrt hp hd (a := lift s) ?_
    have : Sm 0 (lift s ^ 2) := by simpa using (sm_lift s).pow 2
    rw [← red_eq_iff this (sm_of_unit hd), red_sq (sm_lift s), red_lift, hs, sq]

/-- In odd residue characteristic, every element of `1 + ϖ O` is a square. -/
theorem exists_sqrt_of_sm_sub_one (hp : rc F ≠ 2) {d : F} (h : Sm 1 (d - 1)) :
    ∃ z : F, z ^ 2 = d :=
  exists_sqrt hp (unit_of_sm_sub_one h) (a := 1) (by simpa using sm_symm h)

/-- In every residue characteristic, deep principal units are squares. -/
theorem exists_sqrt_of_deep {d : F} (h : Sm (2 * ord (2 : F) + 1) (d - 1)) :
    ∃ z : F, z ^ 2 = d ∧ Sm (ord (2 : F) + 1) (z - 1) := by
  have := exists_sqrt_near (a := (1 : F)) (d := d) one_ne_zero (by simpa using sm_symm h)
  simpa using this

end GapTheory.QF.Local

end
