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
# Sieve weights

Sieve weights for an arbitrary index type and error weights.

A sieve weight on a finite set `P` is a coefficient function `c : Finset ι → ℝ`. Its value at
`f : ι → ℝ` is `∑ J ⊆ P, c J * ∏ p ∈ J, f p`.
-/

@[expose] public section

namespace QuaternionKernel.Sieve

set_option linter.unusedSectionVars false

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Value of the weight `c` on `P` at `f`. -/
def ev (P : Finset ι) (c : Finset ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ J ∈ P.powerset, c J * ∏ p ∈ J, f p

/-- The survival product `∏ p ∈ P, (1 - f p)`. -/
def surv (P : Finset ι) (f : ι → ℝ) : ℝ := ∏ p ∈ P, (1 - f p)

/-- The accumulated error of the weight `c` for per-prime error weights `e`. -/
def err (P : Finset ι) (e : ι → ℝ) (c : Finset ι → ℝ) : ℝ := ev P (fun J => |c J|) e

theorem err_nonneg {P : Finset ι} {e : ι → ℝ} (he : ∀ p ∈ P, 0 ≤ e p) (c : Finset ι → ℝ) :
    0 ≤ err P e c :=
  sum_nonneg fun _ hJ => mul_nonneg (abs_nonneg _)
    (prod_nonneg fun p hp => he p (mem_powerset.mp hJ hp))

theorem ev_congr {P : Finset ι} {c d : Finset ι → ℝ} (f : ι → ℝ)
    (h : ∀ J ⊆ P, c J = d J) : ev P c f = ev P d f :=
  sum_congr rfl fun J hJ => by rw [h J (mem_powerset.mp hJ)]

theorem ev_add (P : Finset ι) (c d : Finset ι → ℝ) (f : ι → ℝ) :
    ev P (fun J => c J + d J) f = ev P c f + ev P d f := by
  simp only [ev, add_mul, sum_add_distrib]

theorem ev_sub (P : Finset ι) (c d : Finset ι → ℝ) (f : ι → ℝ) :
    ev P (fun J => c J - d J) f = ev P c f - ev P d f := by
  simp only [ev, sub_mul, sum_sub_distrib]

theorem ev_zero (P : Finset ι) (f : ι → ℝ) : ev P (fun _ => 0) f = 0 := by simp [ev]

theorem ev_empty (c : Finset ι → ℝ) (f : ι → ℝ) : ev ∅ c f = c ∅ := by simp [ev]

theorem ev_insert {a : ι} {P : Finset ι} (ha : a ∉ P) (c : Finset ι → ℝ) (f : ι → ℝ) :
    ev (insert a P) c f = ev P c f + f a * ev P (fun J => c (insert a J)) f := by
  simp only [ev, sum_powerset_insert ha, mul_sum]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [prod_insert fun h => ha (mem_powerset.mp hJ h)]
  ring

theorem err_add_le {P : Finset ι} {e : ι → ℝ} (he : ∀ p ∈ P, 0 ≤ e p) (c d : Finset ι → ℝ) :
    err P e (fun J => c J + d J) ≤ err P e c + err P e d := by
  simp only [err, ev, ← sum_add_distrib, ← add_mul]
  exact sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right (abs_add_le _ _)
    (prod_nonneg fun p hp => he p (mem_powerset.mp hJ hp))

theorem err_sub_le {P : Finset ι} {e : ι → ℝ} (he : ∀ p ∈ P, 0 ≤ e p) (c d : Finset ι → ℝ) :
    err P e (fun J => c J - d J) ≤ err P e c + err P e d := by
  simp only [err, ev, ← sum_add_distrib, ← add_mul]
  exact sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right (abs_sub _ _)
    (prod_nonneg fun p hp => he p (mem_powerset.mp hJ hp))

/-! ### Products of weights on disjoint supports -/

/-- Product of a weight `c` on `B` and a weight `d` on a disjoint set. -/
def comb (B : Finset ι) (c d : Finset ι → ℝ) (J : Finset ι) : ℝ := c (J ∩ B) * d (J \ B)

theorem ev_comb {B R : Finset ι} (hBR : Disjoint B R) (c d : Finset ι → ℝ) (f : ι → ℝ) :
    ev (B ∪ R) (comb B c d) f = ev B c f * ev R d f := by
  induction B using Finset.induction_on generalizing c with
  | empty =>
    rw [empty_union, ev_empty]
    simp only [ev, comb, inter_empty, sdiff_empty, mul_sum, mul_assoc]
  | insert a B ha ih =>
    rw [disjoint_insert_left] at hBR
    have ha' : a ∉ B ∪ R := by simp [ha, hBR.1]
    rw [insert_union, ev_insert ha', ev_insert ha]
    have h1 : ev (B ∪ R) (comb (insert a B) c d) f = ev (B ∪ R) (comb B c d) f := by
      refine ev_congr f fun J hJ => ?_
      have hJa : a ∉ J := fun h => ha' (hJ h)
      simp [comb, inter_insert_of_notMem hJa, sdiff_insert_of_notMem hJa]
    have h2 : ev (B ∪ R) (fun J => comb (insert a B) c d (insert a J)) f =
        ev (B ∪ R) (comb B (fun J => c (insert a J)) d) f := by
      refine ev_congr f fun J hJ => ?_
      have hJa : a ∉ J := fun h => ha' (hJ h)
      have e1 : insert a J ∩ insert a B = insert a (J ∩ B) := by
        ext x; simp only [mem_inter, mem_insert]; tauto
      have e2 : insert a J \ insert a B = J \ B := by
        ext x; simp only [mem_sdiff, mem_insert]
        by_cases hx : x = a
        · subst hx; simp [hJa]
        · simp [hx]
      simp only [comb, e1, e2]
    rw [h1, h2, ih hBR.2, ih hBR.2]
    ring

theorem err_comb {B R : Finset ι} (hBR : Disjoint B R) (e : ι → ℝ) (c d : Finset ι → ℝ) :
    err (B ∪ R) e (comb B c d) = err B e c * err R e d := by
  simp only [err]
  rw [← ev_comb hBR]
  exact ev_congr _ fun J _ => abs_mul _ _

/-! ### Weights of one block -/

/-- Coefficient of the elementary symmetric function of degree `k`. -/
def symC (k : ℕ) (J : Finset ι) : ℝ := if J.card = k then 1 else 0

/-- Coefficient of the Bonferroni sum up to degree `r`. -/
def bonfC (r : ℕ) (J : Finset ι) : ℝ := if J.card ≤ r then (-1) ^ J.card else 0

/-- Coefficient of the unsigned sum up to degree `r`. -/
def truncC (r : ℕ) (J : Finset ι) : ℝ := if J.card ≤ r then 1 else 0

theorem card_insert_of_sub {a : ι} {P J : Finset ι} (ha : a ∉ P) (hJ : J ⊆ P) :
    (insert a J).card = J.card + 1 :=
  card_insert_of_notMem fun h => ha (hJ h)

theorem ev_sym_zero (P : Finset ι) (f : ι → ℝ) : ev P (symC 0) f = 1 := by
  rw [ev, sum_eq_single ∅]
  · simp [symC]
  · intro J _ hJ
    simp [symC, hJ]
  · simp

theorem ev_sym_empty_succ (k : ℕ) (f : ι → ℝ) : ev ∅ (symC (k + 1)) f = 0 := by
  simp [ev_empty, symC]

theorem ev_sym_insert_succ {a : ι} {P : Finset ι} (ha : a ∉ P) (k : ℕ) (f : ι → ℝ) :
    ev (insert a P) (symC (k + 1)) f = ev P (symC (k + 1)) f + f a * ev P (symC k) f := by
  rw [ev_insert ha, ev_congr (c := fun J => symC (k + 1) (insert a J)) (d := symC k) f fun J hJ => by simp [symC, card_insert_of_sub ha hJ]]

theorem ev_bonf_zero (P : Finset ι) (f : ι → ℝ) : ev P (bonfC 0) f = 1 := by
  rw [← ev_sym_zero P f]
  refine ev_congr f fun J _ => ?_
  unfold bonfC symC
  by_cases h : J.card = 0 <;> simp [h]

theorem ev_bonf_empty (r : ℕ) (f : ι → ℝ) : ev ∅ (bonfC r) f = 1 := by
  simp [ev_empty, bonfC]

theorem ev_bonf_insert_succ {a : ι} {P : Finset ι} (ha : a ∉ P) (r : ℕ) (f : ι → ℝ) :
    ev (insert a P) (bonfC (r + 1)) f = ev P (bonfC (r + 1)) f - f a * ev P (bonfC r) f := by
  rw [ev_insert ha]
  have : ev P (fun J => bonfC (r + 1) (insert a J)) f = -ev P (bonfC r) f := by
    rw [ev_congr (d := fun J => -bonfC r J) f fun J hJ => by
      simp only [bonfC, card_insert_of_sub ha hJ, Nat.add_le_add_iff_right]
      split_ifs <;> ring]
    simp [ev, sum_neg_distrib]
  rw [this]; ring

theorem ev_bonf_succ (P : Finset ι) (r : ℕ) (f : ι → ℝ) :
    ev P (bonfC (r + 1)) f = ev P (bonfC r) f + (-1) ^ (r + 1) * ev P (symC (r + 1)) f := by
  simp only [ev, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  simp only [bonfC, symC]
  rcases lt_trichotomy J.card (r + 1) with h | h | h
  · rw [ite_eq_left h.le, ite_eq_left (Nat.le_of_lt_succ h), ite_eq_right h.ne]; ring
  · rw [h]; simp
  · rw [ite_eq_right (not_le.mpr h), ite_eq_right (by omega), ite_eq_right h.ne']; ring

theorem surv_nonneg {P : Finset ι} {f : ι → ℝ} (hf : ∀ p ∈ P, f p ≤ 1) : 0 ≤ surv P f :=
  prod_nonneg fun p hp => sub_nonneg.mpr (hf p hp)

theorem surv_le_one {P : Finset ι} {f : ι → ℝ} (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) :
    surv P f ≤ 1 :=
  prod_le_one₀ (fun p hp => sub_nonneg.mpr (hf p hp).2) fun p hp => by linarith [(hf p hp).1]

/-- Bonferroni's inequalities for independent events. -/
theorem bonf_sign {P : Finset ι} {f : ι → ℝ} (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) (r : ℕ) :
    0 ≤ (-1) ^ r * (ev P (bonfC r) f - surv P f) := by
  induction P using Finset.induction_on generalizing r with
  | empty => simp [ev_bonf_empty, surv]
  | insert a P ha ih =>
    have hfa := hf a (mem_insert_self a P)
    have hf' : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1 := fun p hp => hf p (mem_insert_of_mem hp)
    cases r with
    | zero =>
      rw [ev_bonf_zero]
      simpa using surv_le_one hf
    | succ r =>
      have h1 := ih hf' (r + 1)
      have h2 := mul_nonneg hfa.1 (ih hf' r)
      rw [ev_bonf_insert_succ ha, surv, prod_insert ha, ← surv]
      have : (-1 : ℝ) ^ (r + 1) * (ev P (bonfC (r + 1)) f - f a * ev P (bonfC r) f -
          (1 - f a) * surv P f) = (-1) ^ (r + 1) * (ev P (bonfC (r + 1)) f - surv P f) +
          f a * ((-1) ^ r * (ev P (bonfC r) f - surv P f)) := by ring
      rw [this]; exact add_nonneg h1 h2

theorem neg_one_pow_two_mul (t : ℕ) : (-1 : ℝ) ^ (2 * t) = 1 := by
  rw [pow_mul]; norm_num

theorem bonf_upper {P : Finset ι} {f : ι → ℝ} (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) (t : ℕ) :
    surv P f ≤ ev P (bonfC (2 * t)) f := by
  have := bonf_sign hf (2 * t)
  rw [neg_one_pow_two_mul] at this; linarith

theorem bonf_lower {P : Finset ι} {f : ι → ℝ} (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) (t : ℕ) :
    ev P (bonfC (2 * t)) f - ev P (symC (2 * t + 1)) f ≤ surv P f := by
  have := bonf_sign hf (2 * t + 1)
  rw [ev_bonf_succ, pow_succ, neg_one_pow_two_mul] at this; linarith

theorem ev_sym_nonneg {P : Finset ι} {f : ι → ℝ} (hf : ∀ p ∈ P, 0 ≤ f p) (k : ℕ) :
    0 ≤ ev P (symC k) f :=
  sum_nonneg fun J hJ => mul_nonneg (by unfold symC; split_ifs <;> norm_num)
    (prod_nonneg fun p hp => hf p (mem_powerset.mp hJ hp))

theorem pow_add_le_add_pow_aux {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (k : ℕ) :
    s ^ (k + 1) + (k + 1) * a * s ^ k ≤ (s + a) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hs ha)
    have h2 : 0 ≤ ((k : ℝ) + 1) * a * s ^ k * a := by positivity
    push_cast
    calc _ ≤ (s ^ (k + 1) + (k + 1) * a * s ^ k) * (s + a) := by
          rw [← sub_nonneg]
          convert h2 using 1; ring
      _ ≤ _ := by rw [pow_succ (s + a)]; exact h1

/-- `k!` times the elementary symmetric function is at most the `k`-th power of the sum. -/
theorem factorial_mul_sym_le {P : Finset ι} {f : ι → ℝ} (hf : ∀ p ∈ P, 0 ≤ f p) (k : ℕ) :
    (k.factorial : ℝ) * ev P (symC k) f ≤ (∑ p ∈ P, f p) ^ k := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [ev_sym_zero]
    | succ k => simp [ev_sym_empty_succ]
  | insert a P ha ih =>
    have hfa := hf a (mem_insert_self a P)
    have hf' : ∀ p ∈ P, 0 ≤ f p := fun p hp => hf p (mem_insert_of_mem hp)
    cases k with
    | zero => simp [ev_sym_zero]
    | succ k =>
      rw [ev_sym_insert_succ ha, sum_insert ha, add_comm (f a)]
      refine le_trans ?_ (pow_add_le_add_pow_aux (sum_nonneg hf') hfa k)
      have h1 := ih hf' (k + 1)
      have h2 := mul_le_mul_of_nonneg_left (ih hf' k) (by positivity : (0 : ℝ) ≤ (k + 1) * f a)
      have e : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [e] at h1 ⊢
      linarith

theorem ev_trunc_zero (P : Finset ι) (f : ι → ℝ) : ev P (truncC 0) f = 1 := by
  rw [← ev_sym_zero P f]
  exact ev_congr f fun J _ => by simp [truncC, symC]

theorem trunc_le {P : Finset ι} {f : ι → ℝ} (hf : ∀ p ∈ P, 0 ≤ f p) (r : ℕ) :
    ev P (truncC r) f ≤ (1 + ∑ p ∈ P, f p) ^ r := by
  induction P using Finset.induction_on generalizing r with
  | empty => simp [ev_empty, truncC]
  | insert a P ha ih =>
    have hfa := hf a (mem_insert_self a P)
    have hf' : ∀ p ∈ P, 0 ≤ f p := fun p hp => hf p (mem_insert_of_mem hp)
    cases r with
    | zero => simp [ev_trunc_zero]
    | succ r =>
      rw [ev_insert ha, ev_congr (c := fun J => truncC (r + 1) (insert a J)) (d := truncC r) f fun J hJ => by
        simp [truncC, card_insert_of_sub ha hJ], sum_insert ha]
      set T := 1 + ∑ p ∈ P, f p with hT
      have hT1 : 1 ≤ T := by rw [hT]; linarith [sum_nonneg hf']
      have h1 := ih hf' (r + 1)
      have h2 := mul_le_mul_of_nonneg_left (ih hf' r) hfa
      have h3 : T ^ (r + 1) + f a * T ^ r ≤ (T + f a) ^ (r + 1) := by
        have := pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_right hfa : T ≤ T + f a) r
        rw [pow_succ T, pow_succ (T + f a)]
        nlinarith
      rw [show 1 + (f a + ∑ p ∈ P, f p) = T + f a by rw [hT]; ring]
      linarith

/-- The total error of the two weights of one block. -/
theorem err_block_le {P : Finset ι} {e : ι → ℝ} (he : ∀ p ∈ P, 0 ≤ e p) (t : ℕ) :
    err P e (bonfC (2 * t)) + err P e (symC (2 * t + 1)) ≤ (1 + ∑ p ∈ P, e p) ^ (2 * t + 1) := by
  refine le_trans (le_of_eq ?_) (trunc_le he _)
  rw [err, err, ← ev_add]
  refine ev_congr _ fun J _ => ?_
  simp only [bonfC, symC, truncC]
  rcases lt_trichotomy J.card (2 * t + 1) with h | h | h
  · rw [ite_eq_left (Nat.le_of_lt_succ h), ite_eq_right h.ne, ite_eq_left h.le]; simp
  · rw [h]; simp
  · rw [ite_eq_right (by omega), ite_eq_right h.ne', ite_eq_right (not_le.mpr h)]; simp

end QuaternionKernel.Sieve
