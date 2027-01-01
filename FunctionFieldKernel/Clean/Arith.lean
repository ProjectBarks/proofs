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
# Abstract arithmetic of ideals and reduction of witnesses
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CleanPairs

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

/-- The arithmetic of nonzero ideals: a multiplicative norm, finitely many elements of bounded
norm, and primes. -/
structure Arith (I : Type) [CommMonoid I] where
  N : I → ℕ
  N_pos : ∀ (a : I), 0 < N a
  N_mul : ∀ (a b : I), N (a * b) = N a * N b
  eq_one : ∀ (a : I), N a = 1 → a = 1
  /-- Elements of norm below `n`. -/
  below : ℕ → Finset I
  mem_below : ∀ (n : ℕ) (a : I), a ∈ below n ↔ N a < n
  IsP : I → Prop
  p_dvd : ∀ (p a b : I), IsP p → p ∣ a * b → p ∣ a ∨ p ∣ b
  p_ne : ∀ (p : I), IsP p → p ≠ 1
  exists_p : ∀ (a : I), a ≠ 1 → ∃ p : I, IsP p ∧ p ∣ a
  split : ∀ (e a b : I), e ∣ a * b → ∃ x y : I, x ∣ a ∧ y ∣ b ∧ e = x * y
  sq_mul : ∀ (p a b : I), IsP p → p * p ∣ a * b → p * p ∣ a ∨ p * p ∣ b ∨ (p ∣ a ∧ p ∣ b)

/-- The pair `(z, h)` is clean. -/
def IsClean {I G : Type} [CommMonoid I] [Zero G] (cls : I → G) (z h : I) : Prop :=
  ∀ e, e ∣ z * h → cls e = 0 → e = 1 ∨ e = z ∨ e = h ∨ e = z * h

namespace Arith

variable {I : Type} [CommMonoid I] (R : Arith I)

lemma N_one : R.N 1 = 1 := by
  have h := R.N_mul 1 1
  rw [mul_one] at h
  have := R.N_pos 1
  nlinarith

lemma one_lt {a : I} (ha : a ≠ 1) : 1 < R.N a :=
  lt_of_le_of_ne (R.N_pos a) fun h => ha (R.eq_one a h.symm)

lemma N_le {a b : I} (h : a ∣ b) : R.N a ≤ R.N b := by
  obtain ⟨c, rfl⟩ := h
  rw [R.N_mul]; exact Nat.le_mul_of_pos_right _ (R.N_pos c)

lemma N_real_pos (a : I) : (0 : ℝ) < R.N a := by exact_mod_cast R.N_pos a

/-- All prime factors have norm at least `w`. -/
def Rough (w : ℕ) (a : I) : Prop := ∀ p, R.IsP p → p ∣ a → w ≤ R.N p

/-- No prime square divides `a`. -/
def Sqf (a : I) : Prop := ∀ p, R.IsP p → ¬ p * p ∣ a

/-- No common prime factor. -/
def Cop (a b : I) : Prop := ∀ p, R.IsP p → p ∣ a → ¬ p ∣ b

variable {R}

lemma Rough.of_dvd {w : ℕ} {a b : I} (h : R.Rough w b) (hab : a ∣ b) : R.Rough w a :=
  fun p hp hpa => h p hp (hpa.trans hab)

lemma Rough.mul {w : ℕ} {a b : I} (ha : R.Rough w a) (hb : R.Rough w b) : R.Rough w (a * b) :=
  fun p hp hd => (R.p_dvd p a b hp hd).elim (ha p hp) (hb p hp)

lemma Rough.le {w : ℕ} {a : I} (h : R.Rough w a) (ha : a ≠ 1) : w ≤ R.N a := by
  obtain ⟨p, hp, hd⟩ := R.exists_p a ha
  exact (h p hp hd).trans (R.N_le hd)

lemma rough_one (w : ℕ) : R.Rough w 1 := fun p hp hd => by
  have := R.N_le hd
  rw [R.N_one] at this
  exact absurd (R.eq_one p (le_antisymm this (R.N_pos p))) (R.p_ne p hp)

lemma sqf_mul {a b : I} (hc : R.Cop a b) (ha : R.Sqf a) (hb : R.Sqf b) : R.Sqf (a * b) :=
  fun p hp hd => by
    rcases R.sq_mul p a b hp hd with h | h | h
    exacts [ha p hp h, hb p hp h, hc p hp h.1 h.2]

variable (R)

/-- Sum of reciprocal norms. -/
def rsum (F : Finset I) : ℝ := ∑ n ∈ F, 1 / (R.N n : ℝ)

lemma rsum_nonneg (F : Finset I) : 0 ≤ R.rsum F := sum_nonneg fun _ _ => by positivity

lemma rsum_mono {F G : Finset I} (h : F ⊆ G) : R.rsum F ≤ R.rsum G :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma card_le_rsum {F : Finset I} {T : ℝ} (h : ∀ n ∈ F, (R.N n : ℝ) ≤ T) :
    (#F : ℝ) ≤ T * R.rsum F := by
  rw [rsum, mul_sum, card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun n hn => ?_
  rw [mul_one_div, Nat.cast_one, le_div_iff₀ (R.N_real_pos n), one_mul]
  exact h n hn

end Arith

/-- A homomorphism on a divisor-closed set of elements to a group of exponent two. -/
structure Det (I G : Type) [CommMonoid I] [AddCommGroup G] where
  ok : I → Prop
  ok_dvd : ∀ (a b : I), ok b → a ∣ b → ok a
  ok_mul : ∀ (a b : I), ok a → ok b → ok (a * b)
  cls : I → G
  cls_mul : ∀ (a b : I), ok a → ok b → cls (a * b) = cls a + cls b
  two : ∀ x : G, x + x = 0

namespace Det

variable {I G : Type} [CommMonoid I] [AddCommGroup G] (D : Det I G)

include D in
lemma eq_of_add_eq_zero {x y : G} (h : x + y = 0) : x = y := by
  calc x = x + (x + y) := by rw [h, add_zero]
    _ = y := by rw [← add_assoc, D.two, zero_add]

lemma half (R : Arith I) {a z : I} (hz : D.ok z) (h0 : D.cls z = 0) (ha : a ∣ z) :
    ∃ a', a' ∣ z ∧ R.N a' * R.N a' ≤ R.N z ∧ D.cls a' = D.cls a ∧ (a' = a ∨ a' * a = z) := by
  obtain ⟨b, rfl⟩ := ha
  rw [D.cls_mul a b (D.ok_dvd _ _ hz (dvd_mul_right _ _))
    (D.ok_dvd _ _ hz (dvd_mul_left _ _))] at h0
  rw [R.N_mul]
  rcases le_total (R.N a) (R.N b) with h | h
  · exact ⟨a, dvd_mul_right _ _, Nat.mul_le_mul_left _ h, rfl, Or.inl rfl⟩
  · exact ⟨b, dvd_mul_left _ _, Nat.mul_le_mul_right _ h, (D.eq_of_add_eq_zero h0).symm,
      Or.inr (mul_comm _ _)⟩

/-- Reduction of a witness to a small one. -/
lemma reduce (R : Arith I) {z h : I} (hz : D.ok z) (hh : D.ok h)
    (hz0 : D.cls z = 0) (hh0 : D.cls h = 0) (hnc : ¬ IsClean D.cls z h) :
    ∃ a b, a ∣ z ∧ b ∣ h ∧ R.N a * R.N a ≤ R.N z ∧ R.N b * R.N b ≤ R.N h ∧ a * b ≠ 1 ∧
      D.cls (a * b) = 0 := by
  unfold IsClean at hnc
  push Not at hnc
  obtain ⟨e, he, he0, n1, n2, n3, n4⟩ := hnc
  obtain ⟨a, b, ha, hb, rfl⟩ := R.split e z h he
  rw [D.cls_mul a b (D.ok_dvd _ _ hz ha) (D.ok_dvd _ _ hh hb)] at he0
  obtain ⟨a', ha', sa, ca, ea⟩ := D.half R hz hz0 ha
  obtain ⟨b', hb', sb, cb, eb⟩ := D.half R hh hh0 hb
  refine ⟨a', b', ha', hb', sa, sb, fun h1 => ?_, ?_⟩
  · have h1' := congrArg R.N h1
    rw [R.N_mul, R.N_one, mul_eq_one] at h1'
    obtain rfl := R.eq_one _ h1'.1
    obtain rfl := R.eq_one _ h1'.2
    rw [one_mul] at ea eb
    rcases ea with ea | ea <;> rcases eb with eb | eb <;> subst_vars <;> simp_all
  · rw [D.cls_mul _ _ (D.ok_dvd _ _ hz ha') (D.ok_dvd _ _ hh hb'), ca, cb, he0]

/-- The sum `Sig` of Proposition 10. -/
lemma sigma_le (R : Arith I) {A C : ℝ} (hC : 0 ≤ C) (F : Finset I) (hF : ∀ n ∈ F, D.ok n)
    (hA : R.rsum F ≤ A) (hcls : ∀ x : G, R.rsum {n ∈ F | n ≠ 1 ∧ D.cls n = x} ≤ C)
    (S : Finset (I × I))
    (hS : ∀ q ∈ S, q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 * q.2 ≠ 1 ∧ D.cls (q.1 * q.2) = 0) :
    ∑ q ∈ S, 1 / (R.N (q.1 * q.2) : ℝ) ≤ C * (A + 1) := by
  let f : I × I → ℝ := fun q =>
    if q.1 * q.2 ≠ 1 ∧ D.cls (q.1 * q.2) = 0 then 1 / (R.N (q.1 * q.2) : ℝ) else 0
  have h1 : ∑ q ∈ S, 1 / (R.N (q.1 * q.2) : ℝ) ≤ ∑ q ∈ F ×ˢ F, f q := by
    calc _ = ∑ q ∈ S, f q := sum_congr rfl fun q hq => (ite_eq_left (hS q hq).2.2).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun q hq => mem_product.2 ⟨(hS q hq).1, (hS q hq).2.1⟩)
        fun q _ _ => by simp only [f]; split_ifs <;> positivity
  refine h1.trans ?_
  rw [sum_product]
  have h2 : ∀ a ∈ F, ∑ b ∈ F, f (a, b) ≤
      1 / (R.N a : ℝ) * C + (if a ≠ 1 ∧ D.cls a = 0 then 1 / (R.N a : ℝ) else 0) := by
    intro a ha
    have hle : ∑ b ∈ F, f (a, b) ≤ ∑ b ∈ F,
        (1 / (R.N a : ℝ) * (if b ≠ 1 ∧ D.cls b = D.cls a then 1 / (R.N b : ℝ) else 0) +
          if b = 1 then (if a ≠ 1 ∧ D.cls a = 0 then 1 / (R.N a : ℝ) else 0) else 0) := by
      refine sum_le_sum fun b hb => ?_
      simp only [f]
      by_cases hb1 : b = 1
      · subst hb1; simp
      · rw [ite_eq_right hb1, add_zero]
        split_ifs with c1 c2 c2
        · rw [R.N_mul]; push_cast; rw [one_div_mul_one_div]
        · rw [D.cls_mul a b (hF a ha) (hF b hb)] at c1
          exact absurd ⟨hb1, (D.eq_of_add_eq_zero c1.2).symm⟩ c2
        · positivity
        · simp
    refine hle.trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq']
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
    · have := hcls (D.cls a)
      rwa [Arith.rsum, sum_filter] at this
    · split_ifs <;> simp
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  have h3 := hcls 0
  rw [Arith.rsum, sum_filter] at h3
  have h4 : R.rsum F * C ≤ A * C := mul_le_mul_of_nonneg_right hA hC
  unfold Arith.rsum at h4
  linarith

end Det

end

end CleanPairs
