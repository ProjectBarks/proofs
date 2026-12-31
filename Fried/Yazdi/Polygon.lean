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

/-! A finite set of nonzero complex points whose convex hull is mapped into itself by
multiplication with `t` has at least `3 / (4 η)` points, where `1 - t.re ≤ η * t.im`.
This is a variant of Yazdi, arXiv:1711.06885, Proposition 2.6, proved by walking around the
hull. -/

@[expose] public section

namespace Fried.Yazdi

open Finset Complex Real

/-- One step of the walk: the growth of the logarithm of the modulus pays for the angle. -/
lemma step_bound {η : ℝ} (hη : 0 < η) {r : ℂ} (hr : 0 < r.im) (h : 1 ≤ r.re + η * r.im) :
    0 < arg r ∧ η * arg r - 8 * η ^ 2 ≤ Real.log ‖r‖ := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hn : 0 < ‖r‖ := norm_pos_iff.2 hr0
  have hs : 0 < Real.sin (arg r) := by rw [sin_arg]; positivity
  have hφ : 0 < arg r := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 hr.le) fun e => ?_
    rw [← e, Real.sin_zero] at hs; exact lt_irrefl _ hs
  refine ⟨hφ, ?_⟩
  have hre : r.re = ‖r‖ * Real.cos (arg r) := by rw [cos_arg hr0]; field_simp
  have him : r.im = ‖r‖ * Real.sin (arg r) := by rw [sin_arg]; field_simp
  set φ := arg r
  set g := Real.cos φ + η * Real.sin φ with hg
  have h1 : 1 ≤ ‖r‖ * g := by rw [hre, him] at h; rw [hg]; linarith
  have hg0 : 0 < g := by
    by_contra hc; push Not at hc; nlinarith
  have hlog : 1 - g ≤ Real.log ‖r‖ := by
    have := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul hn.ne' hg0.ne'] at this
    linarith [Real.log_le_sub_one_of_pos hg0]
  have hpi := arg_le_pi r
  have hj := Real.mul_le_sin (x := φ / 2) (by positivity) (by linarith)
  have hj' : φ / 4 ≤ Real.sin (φ / 2) := by
    refine le_trans ?_ hj
    rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
    nlinarith [pi_lt_four]
  have hc : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub]; ring_nf
  have hsin : Real.sin φ ≤ φ := Real.sin_le hφ.le
  have hsq : (φ / 4) ^ 2 ≤ Real.sin (φ / 2) ^ 2 := by gcongr
  have : g ≤ 1 - φ ^ 2 / 8 + η * φ := by
    rw [hg, hc]; nlinarith
  nlinarith [sq_nonneg (φ - 8 * η)]

/-- A closed walk of such steps has many steps. -/
lemma cycle_bound {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m) (q : ℕ → ℂ) (hq : ∀ k, q k ≠ 0)
    (hcyc : q m = q 0)
    (hstep : ∀ k, 0 < (q (k + 1) / q k).im ∧ 1 ≤ (q (k + 1) / q k).re + η * (q (k + 1) / q k).im) :
    3 ≤ 4 * η * m := by
  set r : ℕ → ℂ := fun k => q (k + 1) / q k with hr
  have hb := fun k => step_bound hη (hstep k).1 (hstep k).2
  have hprod : ∏ k ∈ range m, r k = 1 := by
    have : ∀ j, ∏ k ∈ range j, r k = q j / q 0 := by
      intro j
      induction j with
      | zero => simp [hq 0]
      | succ j ih => rw [prod_range_succ, ih]; simp only [hr]; field_simp [hq j]
    rw [this, hcyc, div_self (hq 0)]
  have hlog : ∑ k ∈ range m, Real.log ‖r k‖ = 0 := by
    rw [← Real.log_prod (fun k _ => norm_ne_zero_iff.2 (div_ne_zero (hq _) (hq _))),
      ← norm_prod, hprod, norm_one, Real.log_one]
  have hsum : ∑ k ∈ range m, (η * arg (r k) - 8 * η ^ 2) ≤ 0 :=
    hlog ▸ sum_le_sum fun k _ => (hb k).2
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  set S := ∑ k ∈ range m, arg (r k) with hS
  have hS0 : 0 < S := sum_pos (fun k _ => (hb k).1) (nonempty_range_iff.2 hm.ne')
  have hexp : exp (S * I) = 1 := by
    have e : ∏ k ∈ range m, r k = ((∏ k ∈ range m, ‖r k‖ : ℝ) : ℂ) * exp (S * I) := by
      rw [hS, ofReal_sum, sum_mul, Complex.exp_sum, ofReal_prod, ← prod_mul_distrib]
      exact prod_congr rfl fun k _ => (norm_mul_exp_arg_mul_I _).symm
    rw [← norm_prod, hprod, norm_one] at e
    simpa using e.symm
  obtain ⟨j, hj⟩ := (exp_eq_one_iff_of_im_nonneg (by simpa using hS0.le)).1 hexp
  have hj' : S = j * (2 * π) := by simpa using congrArg im hj
  have hj0 : (1 : ℝ) ≤ j := by
    rcases j with _ | j
    · simp at hj'; linarith
    · exact_mod_cast Nat.succ_pos j
  have h6 : 6 ≤ S := by rw [hj']; nlinarith [pi_gt_three]
  have : η * 6 ≤ η * (8 * η * m) := by nlinarith
  have := le_of_mul_le_mul_left this hη
  linarith

/-- Some iterate of a self-map of a finite type lies on a cycle of length at most the
cardinality. -/
lemma exists_cycle {ι : Type*} [Fintype ι] (f : ι → ι) (i : ι) :
    ∃ (j : ι) (m : ℕ), 0 < m ∧ m ≤ Fintype.card ι ∧ f^[m] j = j := by
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card ι + 1) => f^[k] i) (by simp)
  have key : ∀ a b : ℕ, a < b → b ≤ Fintype.card ι → f^[a] i = f^[b] i →
      ∃ (j : ι) (m : ℕ), 0 < m ∧ m ≤ Fintype.card ι ∧ f^[m] j = j := by
    intro a b h1 h2 h3
    refine ⟨f^[a] i, b - a, by omega, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h1.le, h3]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key a b h (Nat.lt_succ_iff.1 b.2) he
  · exact key b a h (Nat.lt_succ_iff.1 a.2) he.symm

variable {ι : Type*} [Fintype ι]

/-- `p i` has a supporting line whose outward normal has positive component along `p i`. -/
def Supported (p : ι → ℂ) (i : ι) : Prop :=
  ∃ τ : ℝ, ∀ j, (p j / p i).re - 1 ≤ τ * (p j / p i).im

/-- The next point counterclockwise on the hull. -/
lemma exists_next {p : ι → ℂ} (hp : ∀ i, p i ≠ 0) {t : ℂ} (ht : 0 < t.im) {η : ℝ}
    (hη : 1 ≤ t.re + η * t.im) (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hc1 : ∀ i, ∑ j, c i j = 1) (hct : ∀ i, t * p i = ∑ j, (c i j : ℂ) * p j)
    {i : ι} (hi : Supported p i) :
    ∃ j, Supported p j ∧ 0 < (p j / p i).im ∧ 1 ≤ (p j / p i).re + η * (p j / p i).im := by
  obtain ⟨τ, hτ⟩ := hi
  set r : ι → ℂ := fun j => p j / p i with hr
  have hcomb : t = ∑ j, (c i j : ℂ) * r j := by
    have : t = t * p i / p i := by field_simp [hp i]
    rw [this, hct, sum_div]
    exact sum_congr rfl fun j _ => mul_div_assoc _ _ _
  have hre : t.re = ∑ j, c i j * (r j).re := by rw [hcomb, re_sum]; simp
  have him : t.im = ∑ j, c i j * (r j).im := by rw [hcomb, im_sum]; simp
  have hne : (univ.filter fun j => 0 < (r j).im).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : t.im ≤ 0 := him ▸ sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hc i j) (not_lt.1 (h (mem_univ j)))
    linarith
  obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun j => ((r j).re - 1) / (r j).im) hne
  have hj : 0 < (r j).im := (mem_filter.1 hj).2
  set σ := ((r j).re - 1) / (r j).im with hσ
  have hσj : (r j).re - 1 = σ * (r j).im := by rw [hσ, div_mul_cancel₀ _ hj.ne']
  have hστ : σ ≤ τ := (div_le_iff₀ hj).2 (hτ j)
  have hall : ∀ k, (r k).re - 1 ≤ σ * (r k).im := by
    intro k
    rcases lt_or_ge 0 (r k).im with hk | hk
    · exact (div_le_iff₀ hk).1 (hmax k (mem_filter.2 ⟨mem_univ _, hk⟩))
    · exact (hτ k).trans (mul_le_mul_of_nonpos_right hστ hk)
  have htσ : t.re - 1 ≤ σ * t.im := by
    have : t.re - 1 = ∑ k, c i k * ((r k).re - 1) := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hc1, hre]
    rw [this, him, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hall k) (hc i k)
  have hση : -η ≤ σ := le_of_mul_le_mul_right (by linarith) ht
  refine ⟨j, ⟨((r j).im + σ * (r j).re) / ((r j).re - σ * (r j).im), fun k => ?_⟩, hj, ?_⟩
  · have e : r k = p k / p j * r j := by simp only [hr]; field_simp [hp j]
    have h1 : (r j).re - σ * (r j).im = 1 := by linarith
    have h2 := hall k
    rw [e, mul_re, mul_im] at h2
    rw [h1, div_one]
    linear_combination h2 - (p k / p j).re * h1
  · change 1 ≤ (r j).re + η * (r j).im
    nlinarith

/-- **Variant of Yazdi's Proposition 2.6.** If `t p i` is a convex combination of the nonzero
points `p j` for every `i`, and `1 - t.re ≤ η t.im`, then there are at least `3 / (4 η)`
points. -/
theorem card_bound [Nonempty ι] {p : ι → ℂ} (hp : ∀ i, p i ≠ 0) {t : ℂ} (ht : 0 < t.im)
    {η : ℝ} (hη0 : 0 < η) (hη : 1 ≤ t.re + η * t.im) (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hc1 : ∀ i, ∑ j, c i j = 1) (hct : ∀ i, t * p i = ∑ j, (c i j : ℂ) * p j) :
    3 ≤ 4 * η * Fintype.card ι := by
  classical
  obtain ⟨i0, -, hi0⟩ := exists_max_image univ (fun i => ‖p i‖) univ_nonempty
  have hs0 : Supported p i0 := by
    refine ⟨0, fun j => ?_⟩
    have : ‖p j / p i0‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.2 (hp i0))]; exact hi0 j (mem_univ _)
    linarith [re_le_norm (p j / p i0)]
  choose f hf using fun i : {i // Supported p i} => exists_next hp ht hη c hc hc1 hct i.2
  let F : {i // Supported p i} → {i // Supported p i} := fun i => ⟨f i, (hf i).1⟩
  obtain ⟨j, m, hm, hmc, hcyc⟩ := exists_cycle F ⟨i0, hs0⟩
  have := cycle_bound hη0 hm (fun k => p (F^[k] j).1) (fun k => hp _) (by simp [hcyc])
    (fun k => by simp only [Function.iterate_succ_apply']; exact (hf _).2)
  have hle : (m : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast hmc.trans (Fintype.card_subtype_le _)
  nlinarith

end Fried.Yazdi
