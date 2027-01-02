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

public import ThinPart.LieArith.Geom

@[expose] public section

set_option linter.all false

/-!
# Counting tuples of algebraic integers of bounded height

The number of `N`-tuples `x` of integers of `K` with
`∑_w m_w max_i log⁺ |x i|_w ≤ H` is at most `exp (C (N+1) (H + [K:ℚ]))`.
This is the counting of characteristic polynomials in Lemma 3.3(3).
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField NumberField.InfinitePlace Module Finset Real

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The largest positive logarithm of the entries of a tuple at a place. -/
def htAt {N : ℕ} (x : Fin N → 𝓞 K) (w : InfinitePlace K) : ℝ :=
  (univ.fold max 0 fun i => log (ab w (x i)) : ℝ)

theorem htAt_nonneg {N : ℕ} (x : Fin N → 𝓞 K) (w : InfinitePlace K) : 0 ≤ htAt x w :=
  (le_fold_max _).2 (Or.inl le_rfl)

theorem le_htAt {N : ℕ} (x : Fin N → 𝓞 K) (w : InfinitePlace K) (i : Fin N) :
    log (ab w (x i)) ≤ htAt x w :=
  (le_fold_max _).2 (Or.inr ⟨i, mem_univ _, le_rfl⟩)

theorem htAt_le {N : ℕ} {x : Fin N → 𝓞 K} {w : InfinitePlace K} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, log (ab w (x i)) ≤ b) : htAt x w ≤ b :=
  (fold_max_le _).2 ⟨hb, fun i _ => h i⟩

/-- The height of a tuple. -/
def ht {N : ℕ} (x : Fin N → 𝓞 K) : ℝ := ∑ w : InfinitePlace K, mult w * htAt x w

theorem ab_le_exp_htAt {N : ℕ} (x : Fin N → 𝓞 K) (w : InfinitePlace K) (i : Fin N) :
    ab w (x i) ≤ exp (htAt x w) := by
  rcases (ab_nonneg w (x i)).eq_or_lt with h | h
  · rw [← h]; exact (exp_pos _).le
  · exact (log_le_iff_le_exp h).1 (le_htAt x w i)

/-- The number of multi-indices `j` with `∑ j i ≤ H` is at most `2 ^ #ι e^H`. -/
theorem card_multiIndex_le {ι : Type*} [Fintype ι] (J : Finset (ι → ℕ)) {H : ℝ}
    (hJ : ∀ j ∈ J, ((∑ i, j i : ℕ) : ℝ) ≤ H) :
    (J.card : ℝ) ≤ 2 ^ Fintype.card ι * exp H := by
  classical
  let M := ⌊H⌋₊ + 1
  have hsub : J ⊆ Fintype.piFinset fun _ : ι => range M := fun j hj =>
    Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor
      ((Nat.cast_le.2 (single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (mem_univ i))).trans
        (hJ j hj))))
  have hgeom : ∑ t ∈ range M, (1 / 2 : ℝ) ^ t ≤ 2 := sum_geometric_two_le M
  calc (J.card : ℝ) = ∑ _j ∈ J, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ J, exp H * ∏ i, (1 / 2 : ℝ) ^ j i := sum_le_sum fun j hj => by
        rw [prod_pow_eq_pow_sum, one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        calc (2 : ℝ) ^ ∑ i, j i ≤ exp 1 ^ ∑ i, j i :=
              pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) _
          _ = exp (∑ i, j i : ℕ) := by rw [← exp_nat_mul, mul_one]
          _ ≤ exp H := exp_le_exp.2 (hJ j hj)
    _ ≤ ∑ j ∈ Fintype.piFinset fun _ : ι => range M, exp H * ∏ i, (1 / 2 : ℝ) ^ j i :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = exp H * (∑ t ∈ range M, (1 / 2 : ℝ) ^ t) ^ Fintype.card ι := by
        rw [← mul_sum, ← prod_univ_sum (fun _ : ι => range M) fun _ t => (1 / 2 : ℝ) ^ t]
        simp
    _ ≤ exp H * 2 ^ Fintype.card ι := by gcongr
    _ = _ := mul_comm _ _

/-- The box index of a tuple. -/
def box {N : ℕ} (x : Fin N → 𝓞 K) (w : InfinitePlace K) : ℕ := ⌊htAt x w⌋₊

theorem sum_box_le {N : ℕ} (x : Fin N → 𝓞 K) : ((∑ w, box x w : ℕ) : ℝ) ≤ ht x := by
  push_cast
  refine sum_le_sum fun w _ => (Nat.floor_le (htAt_nonneg x w)).trans ?_
  exact le_mul_of_one_le_left (htAt_nonneg x w) (Nat.one_le_cast.2 mult_pos)

/-- Counting inside one box. -/
theorem card_box_le {N : ℕ} (F : Finset (Fin N → 𝓞 K)) (j : InfinitePlace K → ℕ) {H : ℝ}
    (hj : ((∑ w, j w : ℕ) : ℝ) ≤ H) (hF : ∀ x ∈ F, box x = j) :
    (F.card : ℝ) ≤ exp (N * (2 * H + 6 * finrank ℚ K)) := by
  classical
  let B : InfinitePlace K → ℝ := fun w => exp (j w + 1)
  let A : Finset (𝓞 K) := (finite_polydisk B).toFinset
  have hA : ∀ x ∈ A, ∀ w, ab w x ≤ B w := fun x hx => (Set.Finite.mem_toFinset _).1 hx
  have hsub : F ⊆ Fintype.piFinset fun _ : Fin N => A := fun x hx =>
    Fintype.mem_piFinset.2 fun i => (Set.Finite.mem_toFinset _).2 fun w => by
      refine (ab_le_exp_htAt x w i).trans (exp_le_exp.2 ?_)
      rw [← hF x hx]
      exact (Nat.lt_floor_add_one _).le
  have hcard : (F.card : ℝ) ≤ (A.card : ℝ) ^ N := by
    have := card_le_card hsub
    rw [Fintype.card_piFinset] at this
    simp only [prod_const, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hB : ∀ w, 1 ≤ B w := fun w => one_le_exp (by positivity)
  have hlog : log A.card ≤ 2 * H + 6 * finrank ℚ K := by
    refine (log_card_polydisk_le A B (fun w => (exp_pos _).le) hA).trans ?_
    have h1 : ∑ w, log (4 * B w + 1) ≤ ∑ w, ((j w : ℝ) + 3) := sum_le_sum fun w _ => by
      have h5 : 4 * B w + 1 ≤ exp ((j w : ℝ) + 3) := by
        have : (5 : ℝ) ≤ exp 2 := by
          have := quadratic_le_exp_of_nonneg (x := 2) zero_le_two
          linarith
        calc 4 * B w + 1 ≤ 5 * B w := by linarith [hB w]
          _ ≤ exp 2 * B w := by gcongr
          _ = _ := by simp only [B]; rw [← exp_add]; ring_nf
      exact (log_le_iff_le_exp (by linarith [hB w])).2 h5
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    push_cast at hj
    have : (Fintype.card (InfinitePlace K) : ℝ) ≤ finrank ℚ K := Nat.cast_le.2 card_place_le
    linarith
  have hA' : (A.card : ℝ) ≤ exp (2 * H + 6 * finrank ℚ K) := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · rw [h, Nat.cast_zero]; exact (exp_pos _).le
    · exact (log_le_iff_le_exp (Nat.cast_pos.2 h)).1 hlog
  rw [exp_nat_mul]
  exact hcard.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hA' _)

/-- **Counting tuples of bounded height** (Lemma 3.3(3)). -/
theorem card_ht_le {N : ℕ} (F : Finset (Fin N → 𝓞 K)) {H : ℝ} (hF : ∀ x ∈ F, ht x ≤ H) :
    (F.card : ℝ) ≤ exp ((2 * N + 1) * H + (6 * N + 1) * finrank ℚ K) := by
  classical
  have hbox : ∀ j ∈ F.image box, ((∑ w, j w : ℕ) : ℝ) ≤ H := fun j hj => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
    exact (sum_box_le x).trans (hF x hx)
  have h2 : (2 : ℝ) ^ Fintype.card (InfinitePlace K) ≤ exp (finrank ℚ K) := by
    calc (2 : ℝ) ^ Fintype.card (InfinitePlace K) ≤ exp 1 ^ Fintype.card (InfinitePlace K) :=
          pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) _
      _ ≤ exp 1 ^ finrank ℚ K := pow_le_pow_right₀ (one_le_exp zero_le_one) card_place_le
      _ = _ := by rw [← exp_nat_mul, mul_one]
  calc (F.card : ℝ) = ∑ j ∈ F.image box, ((F.filter fun x => box x = j).card : ℝ) := by
        rw [card_eq_sum_card_image box F]; push_cast; rfl
    _ ≤ ∑ _j ∈ F.image box, exp (N * (2 * H + 6 * finrank ℚ K)) := sum_le_sum fun j hj =>
        card_box_le _ j (hbox j hj) fun x hx => (mem_filter.1 hx).2
    _ = (F.image box).card * exp (N * (2 * H + 6 * finrank ℚ K)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ exp (finrank ℚ K) * exp H * exp (N * (2 * H + 6 * finrank ℚ K)) := by
        gcongr
        exact (card_multiIndex_le _ hbox).trans (by gcongr)
    _ = _ := by rw [← exp_add, ← exp_add]; ring_nf

/-! ### Coefficients of `∏ (X - a i)` -/

/-- The sum of the moduli of the coefficients. -/
def l1 (p : Polynomial ℂ) : ℝ := p.sum fun _ c => ‖c‖

theorem norm_coeff_le_l1 (p : Polynomial ℂ) (i : ℕ) : ‖p.coeff i‖ ≤ l1 p := by
  by_cases h : i ∈ p.support
  · exact single_le_sum (f := fun i => ‖p.coeff i‖) (fun _ _ => norm_nonneg _) h
  · rw [Polynomial.notMem_support_iff.1 h, norm_zero]
    exact sum_nonneg fun _ _ => norm_nonneg _

theorem l1_nonneg (p : Polynomial ℂ) : 0 ≤ l1 p := sum_nonneg fun _ _ => norm_nonneg _

theorem l1_add_le (p q : Polynomial ℂ) : l1 (p + q) ≤ l1 p + l1 q := by
  classical
  have e : ∀ r : Polynomial ℂ, r.support ⊆ p.support ∪ q.support →
      l1 r = ∑ i ∈ p.support ∪ q.support, ‖r.coeff i‖ := fun r hr =>
    sum_subset hr fun i _ hi => by simp [Polynomial.notMem_support_iff.1 hi]
  rw [e _ Polynomial.support_add, e p subset_union_left, e q subset_union_right,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact norm_add_le _ _

theorem l1_mul_X_le (p : Polynomial ℂ) : l1 (p * Polynomial.X) ≤ l1 p := by
  have : (p * Polynomial.X).support = p.support.map ⟨(· + 1), add_left_injective 1⟩ := by
    ext i
    cases i <;> simp
  unfold l1 Polynomial.sum
  rw [this, sum_map]
  simp

theorem l1_C_mul_le (a : ℂ) (p : Polynomial ℂ) : l1 (Polynomial.C a * p) ≤ ‖a‖ * l1 p := by
  unfold l1 Polynomial.sum
  rw [mul_sum]
  refine (sum_le_sum_of_subset_of_nonneg (t := p.support) (fun i hi => ?_)
    fun _ _ _ => by positivity).trans (le_of_eq ?_)
  · rw [Polynomial.mem_support_iff] at hi ⊢
    exact fun h => hi (by simp [h])
  · simp

theorem l1_neg (p : Polynomial ℂ) : l1 (-p) = l1 p := by
  simp [l1, Polynomial.sum]

theorem l1_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    l1 (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))) ≤ ∏ i ∈ s, (1 + ‖a i‖) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, ← Polynomial.C_1, l1, Polynomial.sum_C_index (by simp)]
    simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sub_mul, sub_eq_add_neg, mul_comm Polynomial.X]
    refine (l1_add_le _ _).trans ?_
    rw [l1_neg, add_mul, one_mul]
    exact (add_le_add (l1_mul_X_le _) (l1_C_mul_le _ _)).trans (by gcongr)

end

end LieArith
