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
public import CubicKernel.Sieve.Crit

@[expose] public section

/-! # Counting deficient pairs at one prime -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

/-- A cubic `2 x³ + b x² + 1` has at most three roots. -/
theorem card_roots_le {K : Type*} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (b : K)
    (T : Finset K) (hT : ∀ x ∈ T, 2 * x ^ 3 + b * x ^ 2 + 1 = 0) : T.card ≤ 3 := by
  by_contra hlt
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hxy, hxz, hxw, hyz, hyw, hzw⟩ :
      ∃ x y z w, x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ w ∈ T ∧ x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧
        z ≠ w := by
    obtain ⟨U, hU, hc⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
    obtain ⟨x, V, hx, rfl, hc'⟩ := card_eq_succ.1 hc
    obtain ⟨y, z, w, h1, h2, h3, rfl⟩ := card_eq_three.1 hc'
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact ⟨x, y, z, w, hU (by simp), hU (by simp), hU (by simp), hU (by simp), hx.1, hx.2.1,
      hx.2.2, h1, h2, h3⟩
  have key : ∀ s t, s ∈ T → t ∈ T → s ≠ t → 2 * (s ^ 2 + s * t + t ^ 2) + b * (s + t) = 0 :=
    fun s t hs ht hst => (mul_eq_zero.1 (show (s - t) * _ = 0 by
      linear_combination hT s hs - hT t ht)).resolve_left (sub_ne_zero.2 hst)
  have key2 : ∀ t, t ∈ T → x ≠ t → y ≠ t → 2 * (x + y + t) + b = 0 := fun t ht h1 h2' =>
    (mul_eq_zero.1 (show (y - t) * _ = 0 by
      linear_combination key x y hx hy hxy - key x t hx ht h1)).resolve_left (sub_ne_zero.2 h2')
  have : 2 * (z - w) = 0 := by linear_combination key2 z hz hxz hyz - key2 w hw hxw hyw
  exact hzw (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2))

/-- Deficient pairs with roots congruent modulo `p` have `c` congruent modulo `p²`. -/
theorem dvd_sub_of_def {p : ℕ} (hp : p.Prime) {b c c' r r' : ℤ}
    (h1 : (p : ℤ) ^ 2 ∣ cub b c (-1) r) (h2 : (p : ℤ) ∣ 3 * r ^ 2 + 2 * b * r + c)
    (h1' : (p : ℤ) ^ 2 ∣ cub b c' (-1) r') (hr : (p : ℤ) ∣ r' - r) : (p : ℤ) ^ 2 ∣ c' - c := by
  have h3 : (p : ℤ) ^ 2 ∣ cub b c (-1) r' := by
    have : cub b c (-1) r' = cub b c (-1) r + (3 * r ^ 2 + 2 * b * r + c) * (r' - r) +
        (r' - r) ^ 2 * (r' + 2 * r + b) := by unfold cub; ring
    rw [this]
    refine dvd_add (dvd_add h1 ?_) ((pow_dvd_pow_of_dvd hr 2).mul_right _)
    rw [pow_two]; exact mul_dvd_mul h2 hr
  have h4 : (p : ℤ) ^ 2 ∣ (c' - c) * r' := by
    convert dvd_sub h1' h3 using 1; unfold cub; ring
  have hnr : ¬ (p : ℤ) ∣ r' := fun h => by
    have : (p : ℤ) ∣ 1 := by
      have := dvd_sub (h.mul_left (r' ^ 2 + b * r' + c'))
        ((dvd_pow_self _ two_ne_zero).trans h1')
      convert this using 1; unfold cub; ring
    exact (Nat.prime_iff_prime_int.1 hp).not_dvd_one this
  exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hnr).pow_left.dvd_of_dvd_mul_right h4

/-- In `range J`, a class modulo `m` has at most `J / m + 1` elements. -/
theorem card_class_le {J m : ℕ} (hm : 0 < m) (T : Finset ℕ) (hT : T ⊆ range J)
    (hc : ∀ i ∈ T, ∀ j ∈ T, (m : ℤ) ∣ (i : ℤ) - j) : T.card ≤ J / m + 1 := by
  have := card_le_card_of_injOn (s := T) (t := range (J / m + 1)) (fun j => j / m)
    (fun j hj => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.1 (hT hj)).le))) ?_
  · simpa using this
  intro i hi j hj (e : i / m = j / m)
  have hmod : i ≡ j [MOD m] := (Nat.modEq_iff_dvd.2 (hc j hj i hi))
  rw [← Nat.div_add_mod i m, ← Nat.div_add_mod j m, e, hmod]

/-- For fixed `b`, the number of indices at which `(b, c₀ + d j)` is deficient at `p`. -/
theorem card_def_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d)
    (b c₀ : ℤ) (J : ℕ) (T : Finset ℕ) (hT : T ⊆ range J)
    (hdef : ∀ j ∈ T, Def p b (c₀ + d * j) (-1)) : T.card ≤ 3 * (J / p ^ 2 + 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  choose! r hr1 hr2 using hdef
  let f : ℕ → ZMod p := fun j => r j
  have h2 : (2 : ZMod p) ≠ 0 := fun e => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e))
    omega
  have himg : (T.image f).card ≤ 3 := by
    refine card_roots_le h2 b _ fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    have e1 := zmod_zero.2 ((dvd_pow_self _ two_ne_zero).trans (hr1 j hj))
    have e2 := zmod_zero.2 (hr2 j hj)
    rw [cast_cub] at e1
    push_cast at e1 e2
    unfold cub at e1
    simp only [f]
    linear_combination (r j : ZMod p) * e2 - e1
  refine (card_le_mul_card_image (f := f) T (J / p ^ 2 + 1) fun x _ => ?_).trans ?_
  · refine card_class_le (pow_pos hp.pos 2) _ ((filter_subset _ _).trans hT) fun i hi j hj => ?_
    obtain ⟨hi, ei⟩ := mem_filter.1 hi
    obtain ⟨hj, ej⟩ := mem_filter.1 hj
    have hrr : (p : ℤ) ∣ r i - r j := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (ej.trans ei.symm)
    have := dvd_sub_of_def hp (hr1 j hj) (hr2 j hj) (hr1 i hi) hrr
    have h' : (p : ℤ) ^ 2 ∣ ((i : ℤ) - j) * d := by convert this using 1; ring
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hd).pow_left.dvd_of_dvd_mul_right h'
  · rw [mul_comm]; exact Nat.mul_le_mul_right _ himg

/-- `∑_{K ≤ m < M} 1/m² ≤ 1/(K-1)`. -/
theorem sum_inv_sq_le {K : ℕ} (hK : 2 ≤ K) (M : ℕ) :
    ∑ m ∈ Ico K M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((K : ℝ) - 1) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have key : ∀ M, K ≤ M → ∑ m ∈ Ico K M, (1 : ℝ) / (m : ℝ) ^ 2 ≤
      1 / ((K : ℝ) - 1) - 1 / ((M : ℝ) - 1) := fun M hM => by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [sum_Ico_succ_top hM]
      have hM' : (K : ℝ) ≤ M := by exact_mod_cast hM
      have : (1 : ℝ) / (M : ℝ) ^ 2 ≤ 1 / ((M : ℝ) - 1) - 1 / M := by
        have a : (0 : ℝ) < M - 1 := by linarith
        have b : (0 : ℝ) < M := by linarith
        rw [div_sub_div _ _ a.ne' b.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast; rw [add_sub_cancel_right]; linarith
  rcases le_total K M with h | h
  · refine (key M h).trans ?_
    have hM' : (K : ℝ) ≤ M := by exact_mod_cast h
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  · rw [Ico_eq_empty_of_le h, sum_empty]; exact div_nonneg zero_le_one (by linarith)

end

end CubicKernel.Arith.Sv
