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

public import SuperApproximation.Definitions

/-!
# Normalized discrete valuations, given by their filtration
-/

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The filtration `D i = ϖ^i O` of a normalized discrete valuation on `L`. -/
structure VF (L : Type) [Field L] where
  D : ℤ → L → Prop
  π : L
  π_ne : π ≠ 0
  mono : ∀ {i j x}, D i x → j ≤ i → D j x
  add : ∀ {i x y}, D i x → D i y → D i (x + y)
  neg : ∀ {i x}, D i x → D i (-x)
  mul : ∀ {i j x y}, D i x → D j y → D (i + j) (x * y)
  one : D 0 1
  inv : ∀ {i x}, ¬ D (i + 1) x → D (-i) x⁻¹
  zpow : ∀ i : ℤ, D i (π ^ i)
  sep : ∀ {x}, (∀ i, D i x) → x = 0
  bdd : ∀ x, ∃ i, D i x

namespace VF
variable {L : Type} [Field L] (V : VF L) {i j k : ℤ} {x y : L}

theorem zero (i : ℤ) : V.D i 0 := by simpa using V.add (V.zpow i) (V.neg (V.zpow i))
theorem sub (h : V.D i x) (h' : V.D i y) : V.D i (x - y) := by
  rw [sub_eq_add_neg]; exact V.add h (V.neg h')
theorem sum {ι : Type*} {t : Finset ι} {f : ι → L} (h : ∀ a ∈ t, V.D i (f a)) :
    V.D i (∑ a ∈ t, f a) := sum_induction f (V.D i) (fun _ _ => V.add) (V.zero i) h
theorem mul' (h : V.D i x) (h' : V.D j y) (hk : k ≤ i + j) : V.D k (x * y) := V.mono (V.mul h h') hk
theorem int (z : ℤ) : V.D 0 (z : L) := by
  induction z using Int.induction_on with
  | zero => simpa using V.zero 0
  | succ n ih => push_cast at ih ⊢; exact V.add ih V.one
  | pred n ih => push_cast at ih ⊢; exact V.sub ih V.one
theorem nat (z : ℕ) : V.D 0 (z : L) := by simpa using V.int z
theorem ne_zero (h : ¬ V.D i x) : x ≠ 0 := fun e => h (e ▸ V.zero i)
theorem not_one : ¬ V.D 1 1 := by
  intro h
  have : ∀ n : ℕ, V.D n 1 := fun n => by
    induction n with
    | zero => exact V.one
    | succ n ih => simpa using V.mul ih h
  exact one_ne_zero (V.sep fun i => V.mono (this i.toNat) (Int.self_le_toNat i))
theorem zpow_mul_iff (k : ℤ) : V.D (k + i) (V.π ^ k * x) ↔ V.D i x := by
  refine ⟨fun h => ?_, V.mul (V.zpow k)⟩
  have := V.mul (V.zpow (-k)) h
  rwa [← mul_assoc, ← zpow_add₀ V.π_ne, neg_add_cancel, zpow_zero, one_mul,
    neg_add_cancel_left] at this
theorem not_zpow (k : ℤ) : ¬ V.D (k + 1) (V.π ^ k) := by
  simpa using (V.zpow_mul_iff (i := 1) (x := 1) k).not.2 V.not_one
/-- `x` has valuation exactly `i`. -/
def Ex (i : ℤ) (x : L) : Prop := V.D i x ∧ ¬ V.D (i + 1) x
theorem ex_zpow (k : ℤ) : V.Ex k (V.π ^ k) := ⟨V.zpow k, V.not_zpow k⟩
theorem ex_one : V.Ex 0 1 := ⟨V.one, V.not_one⟩
theorem ex_unique (h : V.Ex i x) (h' : V.Ex j x) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact h.2 (V.mono h'.1 hl)
  · exact h'.2 (V.mono h.1 hl)
theorem ex_inv (h : V.Ex i x) : V.Ex (-i) x⁻¹ := by
  refine ⟨V.inv h.2, fun h' => V.not_one ?_⟩
  have := V.mul h.1 h'
  rwa [mul_inv_cancel₀ (V.ne_zero h.2), show i + (-i + 1) = 1 by ring] at this
theorem ex_mul_iff (h : V.Ex i x) : V.D (i + j) (x * y) ↔ V.D j y := by
  refine ⟨fun h' => ?_, V.mul h.1⟩
  have := V.mul (V.ex_inv h).1 h'
  rwa [← mul_assoc, inv_mul_cancel₀ (V.ne_zero h.2), one_mul, neg_add_cancel_left] at this
theorem ex_mul (h : V.Ex i x) (h' : V.Ex j y) : V.Ex (i + j) (x * y) :=
  ⟨V.mul h.1 h'.1, by rw [add_assoc, V.ex_mul_iff h]; exact h'.2⟩
theorem ex_neg (h : V.Ex i x) : V.Ex i (-x) :=
  ⟨V.neg h.1, fun h' => h.2 (by simpa using V.neg h')⟩
theorem pow (h : V.D i x) (n : ℕ) : V.D (n * i) (x ^ n) := by
  induction n with
  | zero => simpa using V.one
  | succ n ih => rw [pow_succ]; exact V.mul' ih h (by push_cast; ring_nf; rfl)
theorem ex_pow (h : V.Ex i x) (n : ℕ) : V.Ex (n * i) (x ^ n) := by
  induction n with
  | zero => simpa using V.ex_one
  | succ n ih =>
    rw [pow_succ, show ((n + 1 : ℕ) : ℤ) * i = n * i + i by push_cast; ring]; exact V.ex_mul ih h
theorem prod {ι : Type*} (t : Finset ι) (f : ι → L) (a : ι → ℤ) (h : ∀ l ∈ t, V.D (a l) (f l)) :
    V.D (∑ l ∈ t, a l) (∏ l ∈ t, f l) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using V.one
  | insert l t hl ih =>
    rw [sum_insert hl, prod_insert hl]
    exact V.mul (h l (mem_insert_self _ _)) (ih fun l' hl' => h l' (mem_insert_of_mem hl'))
theorem prod0 {ι : Type*} (t : Finset ι) (f : ι → L) (h : ∀ l ∈ t, V.D 0 (f l)) :
    V.D 0 (∏ l ∈ t, f l) := by simpa using V.prod t f 0 h

/-- The greatest `i` in `[i₀, i₁]` at which a downward closed property holds. -/
theorem _root_.SumProduct.exists_cap (P : ℤ → Prop) (hP : ∀ {i j}, P i → j ≤ i → P j) {i₀ i₁ : ℤ}
    (h01 : i₀ ≤ i₁) (h0 : P i₀) : ∃ i, i₀ ≤ i ∧ i ≤ i₁ ∧ P i ∧ (i = i₁ ∨ ¬ P (i + 1)) := by
  obtain ⟨n, rfl⟩ := Int.le.dest h01
  induction n with
  | zero => exact ⟨i₀, le_rfl, by simp, h0, Or.inl (by simp)⟩
  | succ n ih =>
    obtain ⟨i, h1, h2, h3, h4 | h4⟩ := ih (by omega)
    · by_cases h : P (i + 1)
      · exact ⟨i + 1, by omega, by push_cast; omega, h, Or.inl (by push_cast; omega)⟩
      · exact ⟨i, h1, by push_cast; omega, h3, Or.inr h⟩
    · exact ⟨i, h1, by push_cast; omega, h3, Or.inr h4⟩

theorem exists_ex_of (h : V.D i x) (h' : ¬ V.D j x) : ∃ k, i ≤ k ∧ k < j ∧ V.Ex k x := by
  have hij : i ≤ j := le_of_not_ge fun hle => h' (V.mono h hle)
  obtain ⟨k, h1, h2, h3, h4 | h4⟩ := exists_cap (V.D · x) V.mono hij h
  · exact absurd (h4 ▸ h3) h'
  · exact ⟨k, h1, lt_of_le_of_ne h2 fun e => h' (e ▸ h3), h3, h4⟩

theorem exists_ex (hx : x ≠ 0) : ∃ i, V.Ex i x := by
  obtain ⟨i, hi⟩ := V.bdd x
  obtain ⟨j, hj⟩ : ∃ j, ¬ V.D j x := by by_contra hc; push Not at hc; exact hx (V.sep hc)
  obtain ⟨k, -, -, hk⟩ := V.exists_ex_of hi hj
  exact ⟨k, hk⟩

theorem symm (h : V.D i (x - y)) : V.D i (y - x) := by simpa using V.neg h
theorem trans {z : L} (h : V.D i (x - y)) (h' : V.D i (y - z)) : V.D i (x - z) := by
  simpa using V.add h h'
theorem of_sub (h : V.D i (x - y)) (h' : V.D i y) : V.D i x := by simpa using V.add h h'
theorem ex_of_sub (h : V.Ex i y) (h' : V.D (i + 1) (x - y)) : V.Ex i x :=
  ⟨V.of_sub (V.mono h' (by omega)) h.1, fun hx => h.2 (V.of_sub (V.symm h') hx)⟩

/-- The ball `ϖ^i O` as an additive subgroup. -/
def ball (i : ℤ) : AddSubgroup L where
  carrier := {x | V.D i x}
  add_mem' := V.add
  zero_mem' := V.zero i
  neg_mem' := V.neg

@[simp] theorem mem_ball : x ∈ V.ball i ↔ V.D i x := Iff.rfl

/-! ### Vectors -/

section Vec
variable {ι : Type*} {a b : ι → L}

/-- Every coordinate has valuation at least `i`. -/
def DV (i : ℤ) (a : ι → L) : Prop := ∀ l, V.D i (a l)

theorem dv_mono (h : V.DV i a) (hij : j ≤ i) : V.DV j a := fun l => V.mono (h l) hij
theorem dv_zero (i : ℤ) : V.DV i (0 : ι → L) := fun _ => V.zero i
theorem dv_add (h : V.DV i a) (h' : V.DV i b) : V.DV i (a + b) := fun l => V.add (h l) (h' l)
theorem dv_sub (h : V.DV i a) (h' : V.DV i b) : V.DV i (a - b) := fun l => V.sub (h l) (h' l)
theorem dv_neg (h : V.DV i a) : V.DV i (-a) := fun l => V.neg (h l)
theorem dv_smul (h : V.D i x) (h' : V.DV j a) (hk : k ≤ i + j) : V.DV k (x • a) :=
  fun l => V.mul' h (h' l) hk
theorem dv_sum {κ : Type*} {t : Finset κ} {f : κ → ι → L} (h : ∀ c ∈ t, V.DV i (f c)) :
    V.DV i (∑ c ∈ t, f c) := fun l => by
  rw [Finset.sum_apply]; exact V.sum fun c hc => h c hc l
theorem dot [Fintype ι] (h : V.DV i a) (h' : V.DV j b) (hk : k ≤ i + j) : V.D k (a ⬝ᵥ b) :=
  V.sum fun l _ => V.mul' (h l) (h' l) hk
theorem exists_not_dv (h : ¬ V.DV i a) : ∃ l, ¬ V.D i (a l) := by
  unfold DV at h; push Not at h; exact h
theorem exists_exv (h : V.DV i a) (h' : ¬ V.DV j a) :
    ∃ k l, i ≤ k ∧ k < j ∧ V.DV k a ∧ ¬ V.D (k + 1) (a l) := by
  have hij : i ≤ j := le_of_not_ge fun hle => h' (V.dv_mono h hle)
  obtain ⟨k, h1, h2, h3, h4 | h4⟩ := exists_cap (V.DV · a) V.dv_mono hij h
  · exact absurd (h4 ▸ h3) h'
  · obtain ⟨l, hl⟩ := V.exists_not_dv h4
    exact ⟨k, l, h1, lt_of_le_of_ne h2 fun e => h' (e ▸ h3), h3, hl⟩
theorem dv_single [DecidableEq ι] (l : ι) (h : V.D i x) : V.DV i (Pi.single l x) := fun l' => by
  by_cases e : l' = l
  · subst e; simpa using h
  · rw [Pi.single_eq_of_ne e]; exact V.zero i

/-- The ball in `L^ι`. -/
def ballV (ι : Type*) (i : ℤ) : AddSubgroup (ι → L) where
  carrier := {a | V.DV i a}
  add_mem' := V.dv_add
  zero_mem' := V.dv_zero i
  neg_mem' := V.dv_neg

end Vec
end VF

end

end SumProduct
