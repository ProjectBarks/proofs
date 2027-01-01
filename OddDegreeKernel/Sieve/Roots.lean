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

public import OddDegreeKernel.Inputs

/-! Location of the roots of polynomials in the region. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Finset Inputs

noncomputable section

variable {n : ℕ}

open Polynomial

lemma abs_mul_le {a b c d : ℝ} (h : |a| ≤ c) (h' : |b| ≤ d) : |a * b| ≤ c * d := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

/-- The model root. -/
def yr (i : Fin n) : ℝ := (yRoot i : ℝ)

lemma yr_gap {i j : Fin n} (h : i < j) : yr i + 1 ≤ yr j := by
  have : yRoot i + 1 ≤ yRoot j := by
    have : i.1 < j.1 := h
    unfold yRoot; split_ifs <;> omega
  unfold yr; exact_mod_cast this

lemma yr_bounds (i : Fin n) : -2 ≤ yr i ∧ yr i + 1 ≤ n := by
  have : -2 ≤ yRoot i ∧ yRoot i + 1 ≤ n := by
    have := i.2; unfold yRoot; split_ifs <;> omega
  unfold yr; exact_mod_cast this

lemma yr_two {i : Fin n} (h : i.1 = 2) : yr i = 0 := by simp [yr, yRoot, h]

lemma one_le_abs_yr {i : Fin n} (h : i.1 ≠ 2) : 1 ≤ |yr i| := by
  have : 1 ≤ |yRoot i| := by
    rw [le_abs]; unfold yRoot; split_ifs <;> omega
  unfold yr; exact_mod_cast this

/-- The roots lie within `τ X` of `X y_i`. -/
def Roots (τ X : ℝ) (r : Fin n → ℝ) : Prop := ∀ i, |r i - X * yr i| ≤ τ * X

lemma Roots.mono {τ τ' X : ℝ} {r : Fin n → ℝ} (h : Roots τ X r) (hX : 0 ≤ X) (hτ : τ ≤ τ') :
    Roots τ' X r := fun i => (h i).trans (mul_le_mul_of_nonneg_right hτ hX)

lemma Roots.sep {τ X : ℝ} {r : Fin n → ℝ} (h : Roots τ X r) (hX : 0 ≤ X) (hτ : τ ≤ 1 / 4)
    {i j : Fin n} (hij : i ≠ j) : X / 2 ≤ |r i - r j| := by
  have a := abs_le.1 (h i); have b := abs_le.1 (h j)
  have c : τ * X ≤ 1 / 4 * X := by gcongr
  rcases lt_or_gt_of_ne hij with l | l
  · have := mul_le_mul_of_nonneg_left (yr_gap l) hX
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left (yr_gap l) hX
    exact le_trans (by linarith) (le_abs_self _)

lemma Roots.inj {τ X : ℝ} {r : Fin n → ℝ} (h : Roots τ X r) (hX : 0 < X) (hτ : τ ≤ 1 / 4) :
    Function.Injective r := fun i j e => by
  by_contra hij
  have := h.sep hX.le hτ hij
  rw [e, sub_self, abs_zero] at this; linarith

lemma Roots.big {τ X : ℝ} {r : Fin n → ℝ} (h : Roots τ X r) (hX : 0 ≤ X) (hτ : τ ≤ 1 / 2)
    {i : Fin n} (hi : i.1 ≠ 2) : X / 2 ≤ |r i| := by
  have a := one_le_abs_yr hi
  have b : X ≤ |X * yr i| := by
    rw [abs_mul, abs_of_nonneg hX]; exact le_mul_of_one_le_right hX a
  have c : τ * X ≤ 1 / 2 * X := by gcongr
  have d := abs_sub_abs_le_abs_sub (X * yr i) (r i)
  rw [abs_sub_comm] at d
  linarith [h i]

lemma Roots.le {τ X : ℝ} {r : Fin n → ℝ} (h : Roots τ X r) (hX : 0 ≤ X) (hτ : τ ≤ 1)
    (hn : 3 ≤ n) (i : Fin n) : |r i| ≤ n * X := by
  obtain ⟨a, b⟩ := yr_bounds i
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have c : |yr i| ≤ n - 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have d : |X * yr i| ≤ X * (n - 1) := by
    rw [abs_mul, abs_of_nonneg hX]; gcongr
  have e : τ * X ≤ 1 * X := by gcongr
  have := abs_sub_abs_le_abs_sub (r i) (X * yr i)
  linarith [h i]

/-- The root near zero is of size `X^(1-n)`. -/
lemma Roots.small {τ X : ℝ} {r : Fin n → ℝ} (h : Roots τ X r) (hX : 0 < X) (hτ : τ ≤ 1 / 2)
    (hp : ∏ i, r i = 1) {i : Fin n} (hi : i.1 = 2) : |r i| * X ^ (n - 1) ≤ 2 ^ (n - 1) := by
  have e : |r i| * ∏ j ∈ univ.erase i, |r j| = 1 := by
    rw [← abs_prod, ← abs_mul, mul_prod_erase _ _ (mem_univ i), hp, abs_one]
  have c : (univ.erase i).card = n - 1 := by simp
  have b : (X / 2) ^ (n - 1) ≤ ∏ j ∈ univ.erase i, |r j| := by
    rw [← c, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun j hj =>
      h.big hX.le hτ fun e => ne_of_mem_erase hj (Fin.ext (e.trans hi.symm))
  rw [div_pow] at b
  have := mul_le_mul_of_nonneg_left b (abs_nonneg (r i))
  rw [e, ← mul_div_assoc, div_le_one (by positivity)] at this
  exact this

lemma sum_yRoot (n : ℕ) (hn : 5 ≤ n) : 3 ≤ ∑ i ∈ range n, yRoot i := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [sum_range_succ]
    have : 0 ≤ yRoot n := by unfold yRoot; rw [if_neg (by omega)]; omega
    omega

lemma sum_yr (hn : 5 ≤ n) : 3 ≤ ∑ i : Fin n, yr i := by
  unfold yr
  rw [← Int.cast_sum, Fin.sum_univ_eq_sum_range (fun i => yRoot i)]
  exact_mod_cast sum_yRoot n hn

lemma Roots.sum_ge {τ X : ℝ} {r : Fin n → ℝ} (h : Roots τ X r) (hX : 0 ≤ X) (hn : 5 ≤ n)
    (hτ : n * τ ≤ 2) : X ≤ ∑ i, r i := by
  have a : ∑ i : Fin n, (X * yr i - τ * X) ≤ ∑ i, r i :=
    sum_le_sum fun i _ => by linarith [(abs_le.1 (h i)).1]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  nlinarith [mul_le_mul_of_nonneg_left (sum_yr hn) hX, mul_le_mul_of_nonneg_right hτ hX]

lemma hPoly_eq (n : ℕ) : hPoly n = ∏ i : Fin n, (Polynomial.X - C (yRoot i)) :=
  (Fin.prod_univ_eq_prod_range (fun i => (Polynomial.X - C (yRoot i) : ℤ[X])) n).symm

lemma hPoly_monic (n : ℕ) : (hPoly n).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma hPoly_deg (n : ℕ) : (hPoly n).natDegree = n := by
  rw [hPoly_eq, natDegree_finsetProd_X_sub_C_eq_card]; simp

lemma eval_hPoly (n : ℕ) (y : ℝ) : (castP ℝ (hPoly n)).eval y = ∏ i : Fin n, (y - yr i) := by
  rw [hPoly_eq, castP, Polynomial.map_prod, eval_prod]; simp [yr]

lemma eval_castP {f : ℤ[X]} (hf : f.natDegree = n) (x : ℝ) :
    (castP ℝ f).eval x = ∑ k ∈ range (n + 1), (f.coeff k : ℝ) * x ^ k := by
  rw [eval_eq_sum_range' (n := n + 1) (by rw [castP]; exact Nat.lt_succ_of_le (natDegree_map_le.trans hf.le))]
  simp [castP]

/-- The rescaled polynomial is close to `h`. -/
lemma eval_close {η X : ℝ} {f : ℤ[X]} (hf : InRegion n η X f) (hn : 3 ≤ n) (hX : 1 ≤ X)
    (hη : 0 ≤ η) {y : ℝ} (hy : |y| ≤ n + 2) :
    |(castP ℝ f).eval (X * y) / X ^ n - (castP ℝ (hPoly n)).eval y| ≤
      (n + 1) * ((η + 1 / X) * (n + 2) ^ n) := by
  obtain ⟨hmon, hdeg, h0, hc⟩ := hf
  have hX0 : 0 < X := by linarith
  rw [eval_castP hdeg, eval_castP (hPoly_deg n), sum_div, ← sum_sub_distrib]
  have hB : (1 : ℝ) ≤ n + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have key : ∀ k ∈ range (n + 1),
      |(f.coeff k : ℝ) * (X * y) ^ k / X ^ n - (hPoly n).coeff k * y ^ k| ≤
        (η + 1 / X) * (n + 2) ^ n := fun k hk => by
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hpow : X ^ n = X ^ (n - k) * X ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
    have e : (f.coeff k : ℝ) * (X * y) ^ k / X ^ n - (hPoly n).coeff k * y ^ k =
        ((f.coeff k : ℝ) / X ^ (n - k) - (hPoly n).coeff k) * y ^ k := by
      rw [hpow, mul_pow]; field_simp
    rw [e]
    refine abs_mul_le ?_ ?_
    · have h1X : 0 ≤ 1 / X := by positivity
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have : (hPoly n).coeff 0 = 0 := by
          rw [coeff_zero_eq_eval_zero, hPoly, eval_prod]
          exact prod_eq_zero (i := 2) (mem_range.2 (by omega)) (by simp [yRoot])
        rw [h0, this, Nat.sub_zero]
        simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, sub_zero, abs_div, abs_neg, abs_one,
          abs_of_pos (pow_pos hX0 n)]
        have : 1 / X ^ n ≤ 1 / X :=
          one_div_le_one_div_of_le hX0 (le_self_pow₀ hX (by omega))
        linarith
      rcases eq_or_lt_of_le hk' with rfl | hkn
      · have a : f.coeff k = 1 := by rw [← hdeg]; exact hmon
        have b : (hPoly k).coeff k = 1 := by
          have := (hPoly_monic k).coeff_natDegree; rwa [hPoly_deg] at this
        simp [a, b]; positivity
      · have := hc (n - k) (by omega) (by omega)
        rw [Nat.sub_sub_self hk'] at this
        have hp : 0 < X ^ (n - k) := by positivity
        rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm (X ^ _)]
        nlinarith
    · rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hy k).trans (pow_le_pow_right₀ hB hk')
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans (le_of_eq ?_))
  simp

/-- Intermediate value theorem in product form. -/
lemma exists_root_of_mul_nonpos {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (h : g a * g b ≤ 0) : ∃ x ∈ Set.Icc a b, g x = 0 := by
  rcases le_total (g a) (g b) with l | l
  · refine intermediate_value_Icc hab hg.continuousOn ⟨?_, ?_⟩ <;> nlinarith
  · refine intermediate_value_Icc' hab hg.continuousOn ⟨?_, ?_⟩ <;> nlinarith

lemma prod_sign {r : Fin n → ℝ} (i : Fin n) {a b : ℝ} (ha : a < r i) (hb : r i < b)
    (h : ∀ j, j ≠ i → r j < a ∨ b < r j) :
    (∏ j, (a - r j)) * ∏ j, (b - r j) < 0 := by
  rw [← prod_mul_distrib, ← mul_prod_erase _ _ (mem_univ i)]
  refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    (prod_pos fun j hj => ?_)
  rcases h j (ne_of_mem_erase hj) with l | l
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

lemma abs_prod_ge {r : Fin n → ℝ} {a τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ j, τ ≤ |a - r j|) :
    τ ^ n ≤ |∏ j, (a - r j)| := by
  rw [abs_prod]
  calc τ ^ n = ∏ _j : Fin n, τ := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => hτ) fun j _ => h j

lemma mul_nonpos_of_close {a b a' b' : ℝ} (h : a * b < 0) (ha : |a' - a| ≤ |a|)
    (hb : |b' - b| ≤ |b|) : a' * b' ≤ 0 := by
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1] at ha; rw [abs_of_neg h2] at hb
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(abs_le.1 ha).1])
      (by linarith [(abs_le.1 hb).2])
  · rw [abs_of_neg h1] at ha; rw [abs_of_pos h2] at hb
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.1 ha).2])
      (by linarith [(abs_le.1 hb).1])

/-- A continuous function with sign changes near each `c i` has roots there. -/
lemma exists_roots_near {g : ℝ → ℝ} (hg : Continuous g) {c : Fin n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ i j, i < j → c i + 2 * τ < c j)
    (hsign : ∀ i, g (c i - τ) * g (c i + τ) ≤ 0) : ∃ r : Fin n → ℝ, ∀ i, |r i - c i| ≤ τ ∧ g (r i) = 0 := by
  choose r hr hr0 using fun i => exists_root_of_mul_nonpos hg (by linarith) (hsign i)
  exact ⟨r, fun i => ⟨abs_le.2 ⟨by linarith [(hr i).1], by linarith [(hr i).2]⟩, hr0 i⟩⟩

lemma prod_sign_near {c : Fin n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ i j, i < j → c i + 2 * τ < c j) (i : Fin n) :
    (∏ j, (c i - τ - c j)) * ∏ j, (c i + τ - c j) < 0 := by
  refine prod_sign i (by linarith) (by linarith) fun j hj => ?_
  rcases lt_or_gt_of_ne hj with l | l
  · left; linarith [hsep j i l]
  · right; linarith [hsep i j l]

lemma gap_near {c : Fin n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ i j, i < j → c i + 2 * τ < c j) (i j : Fin n) :
    τ ≤ |c i - τ - c j| ∧ τ ≤ |c i + τ - c j| := by
  rcases lt_trichotomy j i with l | rfl | l
  · have := hsep j i l
    exact ⟨le_trans (by linarith) (le_abs_self _), le_trans (by linarith) (le_abs_self _)⟩
  · constructor <;> simp [abs_of_pos hτ]
  · have := hsep i j l
    exact ⟨le_trans (by linarith) (neg_le_abs _), le_trans (by linarith) (neg_le_abs _)⟩

/-- A monic polynomial of degree `n` with `n` distinct roots splits. -/
lemma eq_prod_of_roots {f : ℝ[X]} (hm : f.Monic) (hd : f.natDegree = n) {r : Fin n → ℝ}
    (hr : Function.Injective r) (h : ∀ i, f.eval (r i) = 0) : f = ∏ i, (X - C (r i)) := by
  have hm' : (∏ i, (X - C (r i))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hd' : (∏ i, (X - C (r i))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp
  refine eq_of_dvd_of_natDegree_le_of_leadingCoeff (prod_dvd_of_coprime ?_ fun i _ =>
    dvd_iff_isRoot.2 (h i)) (by rw [hd, hd']) (by rw [hm.leadingCoeff, hm'.leadingCoeff]) |>.symm
  exact pairwise_coprime_X_sub_C hr |>.set_pairwise _

/-- Polynomials in a small region have roots near `X y_i`. -/
theorem exists_roots (hodd : Odd n) (hn : 5 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 4) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ≤ η₀, ∀ᶠ X in Filter.atTop, ∀ f, InRegion n η X f →
      ∃ r : Fin n → ℝ, Roots τ X r ∧ castP ℝ f = ∏ i, (Polynomial.X - C (r i)) ∧ ∏ i, r i = 1 := by
  set K : ℝ := (n + 1) * (n + 2) ^ n
  have hK : 0 < K := by positivity
  set η₀ := τ ^ n / (2 * K)
  have hη₀ : 0 < η₀ := by positivity
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 1 (1 / η₀))] with X hX f hf
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := by linarith
  have hf' : InRegion n η₀ X f := ⟨hf.1, hf.2.1, hf.2.2.1, fun i a b =>
    (hf.2.2.2 i a b).trans (by gcongr)⟩
  have hsmall : (n + 1) * ((η₀ + 1 / X) * (n + 2) ^ n) ≤ τ ^ n := by
    have : 1 / X ≤ η₀ := by
      rw [div_le_comm₀ hX0 hη₀]; exact le_trans (le_max_right _ _) hX
    calc _ ≤ (n + 1) * ((η₀ + η₀) * (n + 2) ^ n) := by gcongr
      _ = τ ^ n := by simp only [η₀, K]; field_simp; ring
  have hsep : ∀ i j : Fin n, i < j → yr i + 2 * τ < yr j := fun i j h => by linarith [yr_gap h]
  have hcl : ∀ (i : Fin n) y, |y - yr i| ≤ τ → (∀ j : Fin n, τ ≤ |y - yr j|) →
      |(castP ℝ f).eval (X * y) / X ^ n - ∏ j : Fin n, (y - yr j)| ≤ |∏ j : Fin n, (y - yr j)| := by
    intro i y hy hj
    have b1 := yr_bounds i; have b2 := abs_le.1 hy
    have b3 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have := eval_close hf' (by omega) hX1 hη₀.le (y := y) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [eval_hPoly] at this
    exact this.trans (hsmall.trans (abs_prod_ge hτ.le hj))
  obtain ⟨r, hr⟩ := exists_roots_near (g := fun y => (castP ℝ f).eval (X * y) / X ^ n)
    (by fun_prop) hτ hsep fun i => mul_nonpos_of_close (prod_sign_near hτ hsep i)
      (hcl i _ (by simp [abs_of_pos hτ]) fun j => (gap_near hτ hsep i j).1)
      (hcl i _ (by simp [abs_of_pos hτ]) fun j => (gap_near hτ hsep i j).2)
  have hR : Roots τ X fun i => X * r i := fun i => by
    simp only [← mul_sub, abs_mul, abs_of_pos hX0, mul_comm τ]
    exact mul_le_mul_of_nonneg_left (hr i).1 hX0.le
  have heq := eq_prod_of_roots (f := castP ℝ f) (hf.1.map _) (by rw [castP, hf.1.natDegree_map, hf.2.1])
    (hR.inj hX0 hτ') fun i => (div_eq_zero_iff.1 (hr i).2).resolve_right (by positivity)
  refine ⟨_, hR, heq, ?_⟩
  have := congrArg (eval 0) heq
  rw [eval_prod, ← coeff_zero_eq_eval_zero, castP, coeff_map, hf.2.2.1] at this
  simp only [zero_sub, eval_sub, eval_X, eval_C, prod_neg, card_univ, Fintype.card_fin,
    hodd.neg_one_pow] at this
  simp at this; linarith

end
end CountPart.Sv
