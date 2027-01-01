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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Fintype.BigOperators

/-!
# The radial chain of the tree walk and Lemma 11

`q ≥ 2` is the size of the residue field; the tree is regular of degree `q + 1`.
State `l` of the chain stands for the sphere of radius `2l` around a root.
`law q t l` is the probability `((1 + P)/2)^t (0, l)` of the source.
-/

@[expose] public section

namespace Crit.Walk

open Finset

/-- `n_i(l)`: the number of vertices at distance `2l` from a vertex of the `(q+1)`-regular tree. -/
def shellSize (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => (q + 1) * q ^ (2 * l + 1)

theorem shellSize_pos {q : ℕ} (hq : 1 ≤ q) (l : ℕ) : 0 < shellSize q l := by
  cases l with
  | zero => simp [shellSize]
  | succ l => simp only [shellSize]; positivity

theorem shellSize_le {q : ℕ} (hq : 1 ≤ q) (l : ℕ) : shellSize q l ≤ 2 * (q ^ l) ^ 2 := by
  cases l with
  | zero => simp [shellSize]
  | succ l =>
    simp only [shellSize]
    have : ((q ^ (l + 1)) ^ 2) = q * q ^ (2 * l + 1) := by ring
    rw [this, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Probability that one step of `(1+P)/2` moves from `l` to `l+1`. -/
noncomputable def up (q : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | _ + 1 => (q : ℝ) ^ 2 / (2 * (q * (q + 1)))

/-- Probability that one step of `(1+P)/2` stays at `l`. -/
noncomputable def stay (q : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | _ + 1 => 1 / 2 + ((q : ℝ) - 1) / (2 * (q * (q + 1)))

/-- Probability that one step of `(1+P)/2` moves from `l` to `l-1`. -/
noncomputable def down (q : ℕ) : ℕ → ℝ
  | 0 => 0
  | _ + 1 => 1 / (2 * (q * (q + 1)))

/-- One step of `(1+P)/2` acting on functions. -/
noncomputable def radialStep (q : ℕ) (f : ℕ → ℝ) (l : ℕ) : ℝ :=
  up q l * f (l + 1) + stay q l * f l + down q l * f (l - 1)

/-- The distribution `((1+P)/2)^t (0, ·)`. -/
noncomputable def law (q : ℕ) : ℕ → ℕ → ℝ
  | 0, l => if l = 0 then 1 else 0
  | t + 1, 0 => stay q 0 * law q t 0 + down q 1 * law q t 1
  | t + 1, l + 1 =>
    up q l * law q t l + stay q (l + 1) * law q t (l + 1) +
      down q (l + 2) * law q t (l + 2)

section
variable {q : ℕ}

theorem law_eq_zero {t l : ℕ} (h : t < l) : law q t l = 0 := by
  induction t generalizing l with
  | zero => simp [law, (Nat.pos_iff_ne_zero.mp h)]
  | succ t ih =>
    obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    simp [law, ih (show t < l by omega), ih (show t < l + 1 by omega),
      ih (show t < l + 2 by omega)]

/-- Duality between one step on distributions and one step on functions. -/
theorem sum_law_succ (t : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ range (t + 2), law q (t + 1) l * f l =
      ∑ l ∈ range (t + 1), law q t l * radialStep q f l := by
  have hz1 : law q t (t + 1) = 0 := law_eq_zero (by omega)
  have hz2 : law q t (t + 2) = 0 := law_eq_zero (by omega)
  have hsplit : ∑ l ∈ range (t + 1), law q t l * radialStep q f l =
      ∑ l ∈ range (t + 1), up q l * law q t l * f (l + 1) +
      ∑ l ∈ range (t + 1), stay q l * law q t l * f l +
      ∑ l ∈ range (t + 1), down q l * law q t l * f (l - 1) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by unfold radialStep; ring
  have hdown : ∑ l ∈ range (t + 1), down q l * law q t l * f (l - 1) =
      ∑ l ∈ range (t + 2), down q (l + 1) * law q t (l + 1) * f l := by
    rw [sum_range_succ' _ t, sum_range_succ _ (t + 1), sum_range_succ _ t, hz1, hz2]
    simp [down]
  have hstay : ∑ l ∈ range (t + 1), stay q l * law q t l * f l =
      ∑ l ∈ range (t + 2), stay q l * law q t l * f l := by
    rw [sum_range_succ _ (t + 1), hz1]; simp
  have hup : ∑ l ∈ range (t + 1), up q l * law q t l * f (l + 1) =
      ∑ l ∈ range (t + 2), (if l = 0 then 0 else up q (l - 1) * law q t (l - 1)) * f l := by
    rw [sum_range_succ' _ (t + 1)]; simp
  rw [hsplit, hdown, hstay, hup, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  cases l with
  | zero => simp [law]; ring
  | succ l => simp [law]; ring

variable (hq : 2 ≤ q)
include hq

theorem two_le_cast : (2 : ℝ) ≤ q := by exact_mod_cast hq

theorem radialStep_one (l : ℕ) : radialStep q (fun _ => 1) l = 1 := by
  have := two_le_cast hq
  cases l with
  | zero => simp [radialStep, up, stay, down]; norm_num
  | succ l => simp only [radialStep, up, stay, down]; field_simp; ring

theorem up_ge (l : ℕ) : 1 / 3 ≤ up q l := by
  have := two_le_cast hq
  cases l with
  | zero => simp [up]; norm_num
  | succ l => simp only [up]; rw [le_div_iff₀ (by positivity)]; nlinarith

theorem stay_ge (l : ℕ) : 1 / 2 ≤ stay q l := by
  have := two_le_cast hq
  cases l with
  | zero => simp [stay]
  | succ l =>
    simp only [stay]
    have : 0 ≤ ((q : ℝ) - 1) / (2 * (q * (q + 1))) := div_nonneg (by linarith) (by positivity)
    linarith

theorem down_nonneg (l : ℕ) : 0 ≤ down q l := by
  have := two_le_cast hq
  cases l with
  | zero => simp [down]
  | succ l => simp only [down]; positivity

theorem law_nonneg (t l : ℕ) : 0 ≤ law q t l := by
  have hu : ∀ l, 0 ≤ up q l := fun l => le_trans (by norm_num) (up_ge hq l)
  have hs : ∀ l, 0 ≤ stay q l := fun l => le_trans (by norm_num) (stay_ge hq l)
  have hd := down_nonneg hq
  induction t generalizing l with
  | zero => unfold law; split_ifs <;> norm_num
  | succ t ih =>
    cases l with
    | zero => have := ih 0; have := ih 1; have := hs 0; have := hd 1; simp only [law]; positivity
    | succ l =>
      have := ih l; have := ih (l + 1); have := ih (l + 2)
      have := hu l; have := hs (l + 1); have := hd (l + 2)
      simp only [law]; positivity

theorem sum_law (t : ℕ) : ∑ l ∈ range (t + 1), law q t l = 1 := by
  induction t with
  | zero => simp [law]
  | succ t ih =>
    have := sum_law_succ (q := q) t (fun _ => 1)
    simp only [mul_one, radialStep_one hq] at this
    rw [this, ih]

/-- The Lyapunov step: `(1+P)/2` contracts `q^(-l)` by the factor `11/12`. -/
theorem radialStep_lyap (l : ℕ) :
    radialStep q (fun k => (1 / (q : ℝ)) ^ k) l ≤ 11 / 12 * (1 / (q : ℝ)) ^ l := by
  have h2 := two_le_cast hq
  cases l with
  | zero =>
    simp only [radialStep, up, stay, down]
    have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    simp only [zero_add, pow_one, pow_zero]
    linarith
  | succ l =>
    simp only [radialStep, up, stay, down, Nat.add_sub_cancel]
    have key : (q : ℝ) ^ 2 / (2 * (q * (q + 1))) * (1 / q) +
        (1 / 2 + ((q : ℝ) - 1) / (2 * (q * (q + 1)))) + 1 / (2 * (q * (q + 1))) * q ≤ 11 / 12 := by
      have : (q : ℝ) ^ 2 / (2 * (q * (q + 1))) * (1 / q) +
        (1 / 2 + ((q : ℝ) - 1) / (2 * (q * (q + 1)))) + 1 / (2 * (q * (q + 1))) * q =
          1 / 2 + (3 * q - 1) / (2 * (q * (q + 1))) := by field_simp; ring
      rw [this]
      have : (3 * (q : ℝ) - 1) / (2 * (q * (q + 1))) ≤ 5 / 12 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hp : 0 ≤ (1 / (q : ℝ)) ^ (l + 1) := by positivity
    have e1 : (1 / (q : ℝ)) ^ l = (1 / (q : ℝ)) ^ (l + 1) * q := by
      rw [pow_succ]; field_simp
    rw [pow_succ _ (l + 1)]
    nth_rewrite 1 [e1]
    nlinarith [mul_le_mul_of_nonneg_left key hp]

theorem sum_law_lyap (t : ℕ) :
    ∑ l ∈ range (t + 1), law q t l * (1 / (q : ℝ)) ^ l ≤ (11 / 12) ^ t := by
  induction t with
  | zero => simp [law]
  | succ t ih =>
    rw [sum_law_succ]
    calc ∑ l ∈ range (t + 1), law q t l * radialStep q (fun k => (1 / (q : ℝ)) ^ k) l
        ≤ ∑ l ∈ range (t + 1), 11 / 12 * (law q t l * (1 / (q : ℝ)) ^ l) := by
          refine sum_le_sum fun l _ => ?_
          have := mul_le_mul_of_nonneg_left (radialStep_lyap hq l) (law_nonneg hq t l)
          linarith
      _ = 11 / 12 * ∑ l ∈ range (t + 1), law q t l * (1 / (q : ℝ)) ^ l := by rw [mul_sum]
      _ ≤ 11 / 12 * (11 / 12) ^ t := by gcongr
      _ = (11 / 12) ^ (t + 1) := by ring

/-- Markov's inequality and pigeonhole. -/
theorem exists_law_ge (t : ℕ) :
    ∃ l ≤ t, (12 / 11 : ℝ) ^ t / 4 ≤ (q : ℝ) ^ l ∧ 1 / (2 * (t + 1)) ≤ law q t l := by
  have h2 := two_le_cast hq
  set θ : ℝ := (12 / 11) ^ t / 4 with hθ
  have hθpos : 0 < θ := by positivity
  have hmass : 3 / 4 ≤ ∑ l ∈ range (t + 1), if θ ≤ (q : ℝ) ^ l then law q t l else 0 := by
    have hpt : ∀ l ∈ range (t + 1), law q t l ≤
        (if θ ≤ (q : ℝ) ^ l then law q t l else 0) + θ * (law q t l * (1 / (q : ℝ)) ^ l) := by
      intro l _
      have hr := law_nonneg hq t l
      split_ifs with h
      · have : 0 ≤ θ * (law q t l * (1 / (q : ℝ)) ^ l) := by positivity
        linarith
      · have hlt : (q : ℝ) ^ l ≤ θ := (not_le.mp h).le
        have h1 : 1 ≤ θ * (1 / (q : ℝ)) ^ l := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
        nlinarith
    have hsum := sum_le_sum hpt
    rw [sum_law hq, sum_add_distrib, ← mul_sum] at hsum
    have hly := mul_le_mul_of_nonneg_left (sum_law_lyap hq t) hθpos.le
    have : θ * (11 / 12) ^ t = 1 / 4 := by
      rw [hθ, div_mul_eq_mul_div, ← mul_pow]; norm_num
    linarith
  by_contra hcon
  push Not at hcon
  have hlt : ∑ l ∈ range (t + 1), (if θ ≤ (q : ℝ) ^ l then law q t l else 0) <
      ∑ _l ∈ range (t + 1), (1 / (2 * (t + 1)) : ℝ) := by
    refine sum_lt_sum_of_nonempty nonempty_range_add_one fun l hl => ?_
    split_ifs with h
    · exact hcon l (Nat.lt_succ_iff.mp (mem_range.mp hl)) h
    · positivity
  have : ∑ _l ∈ range (t + 1), (1 / (2 * (t + 1)) : ℝ) = 1 / 2 := by
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp
  linarith

theorem law_succ_ge_stay (t l : ℕ) : 1 / 3 * law q t l ≤ law q (t + 1) l := by
  have hr := law_nonneg hq t
  have hs : 1 / 3 ≤ stay q l := le_trans (by norm_num) (stay_ge hq l)
  have h := mul_le_mul_of_nonneg_right hs (hr l)
  have hd := mul_nonneg (down_nonneg hq (l + 1)) (hr (l + 1))
  cases l with
  | zero => simp only [law]; simp only [zero_add] at hd; linarith
  | succ l =>
    have hu := mul_nonneg (le_trans (by norm_num) (up_ge hq l)) (hr l)
    simp only [law]; simp only [Nat.add_assoc, Nat.reduceAdd] at hd; linarith

theorem law_succ_ge_up (t l : ℕ) : 1 / 3 * law q t l ≤ law q (t + 1) (l + 1) := by
  have hr := law_nonneg hq t
  have h := mul_le_mul_of_nonneg_right (up_ge hq l) (hr l)
  have hs := mul_nonneg (le_trans (by norm_num) (stay_ge hq (l + 1))) (hr (l + 1))
  have hd := mul_nonneg (down_nonneg hq (l + 2)) (hr (l + 2))
  simp only [law]; linarith

theorem law_add_ge (t l b c : ℕ) (hb : b ≤ c) :
    (1 / 3) ^ c * law q t l ≤ law q (t + c) (l + b) := by
  induction c generalizing b with
  | zero => obtain rfl : b = 0 := by omega
            simp
  | succ c ih =>
    rw [← add_assoc, pow_succ']
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · have := ih 0 (Nat.zero_le _)
      have := law_succ_ge_stay hq (t + c) (l + 0)
      linarith
    · obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      have := ih b (by omega)
      have := law_succ_ge_up hq (t + c) (l + b)
      rw [← add_assoc]; linarith

/-- Lemma 11 in one factor, with explicit constant and for every `T ≥ h`. -/
theorem lemma11_one {h : ℕ} (hh : 1 ≤ h) (e : ℕ) {T : ℕ} (hT : h ≤ T) :
    ∃ l ≤ T, (12 / 11 : ℝ) ^ (T - h) / 4 ≤ (q : ℝ) ^ l ∧ h ∣ l + 2 * e ∧
      1 / (2 * 3 ^ h) / (T + 1) ≤ law q T l := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hT
  obtain ⟨l, hl, hθ, hr⟩ := exists_law_ge hq t
  have h2 := two_le_cast hq
  set b := (h - (l + 2 * e) % h) % h with hbdef
  have hb : b < h := Nat.mod_lt _ hh
  have hdvd : h ∣ l + b + 2 * e := by
    apply Nat.dvd_of_mod_eq_zero
    have hm := Nat.mod_lt (l + 2 * e) hh
    rw [show l + b + 2 * e = l + 2 * e + b by ring, Nat.add_mod, hbdef, Nat.mod_mod_of_dvd _ (dvd_refl h), Nat.add_mod_mod,
      Nat.add_sub_cancel' hm.le, Nat.mod_self]
  refine ⟨l + b, by omega, ?_, hdvd, ?_⟩
  · rw [Nat.add_sub_cancel]
    exact hθ.trans (pow_le_pow_right₀ (by linarith) (by omega))
  · refine le_trans ?_ (law_add_ge hq t l b h hb.le)
    have : 1 / (2 * 3 ^ h) / ((t + h : ℕ) + 1 : ℝ) ≤ (1 / 3) ^ h * (1 / (2 * (t + 1))) := by
      have : (1 / 3 : ℝ) ^ h * (1 / (2 * (t + 1))) = 1 / (2 * 3 ^ h) / (t + 1) := by
        rw [one_div_pow]; field_simp
      rw [this]
      gcongr
      exact_mod_cast Nat.le_add_right t h
    exact this.trans (mul_le_mul_of_nonneg_left hr (by positivity))

/-- Lower bound for the law chain: every state `l ≤ t` has mass at least `3^(-t)`. -/
theorem law_ge {t l : ℕ} (hl : l ≤ t) : (1 / 3 : ℝ) ^ t ≤ law q t l := by
  simpa [law] using law_add_ge hq 0 0 l t hl

/-- `law q t l / n(l)`: the mass of one vertex of the sphere of radius `2l`. -/
noncomputable def density (q : ℕ) (t l : ℕ) : ℝ := law q t l / shellSize q l

/-- Detailed balance: the density evolves by the same operator `(1+P)/2`. -/
theorem radialStep_density (t l : ℕ) :
    radialStep q (density q t) l = density q (t + 1) l := by
  have := two_le_cast hq
  cases l with
  | zero =>
    simp only [radialStep, density, law, up, stay, down, shellSize]
    push_cast; field_simp; ring
  | succ l =>
    cases l with
    | zero =>
      simp only [radialStep, density, law, up, stay, down, shellSize, Nat.add_sub_cancel]
      push_cast; field_simp; ring
    | succ l =>
      simp only [radialStep, density, law, up, stay, down, shellSize, Nat.add_sub_cancel]
      push_cast; field_simp; ring

end

section Product
variable {ι : Type*} [Fintype ι]

/-- `w_T(j)`, the product of the law distributions. -/
noncomputable def weight (q : ι → ℕ) (T : ℕ) (j : ι → ℕ) : ℝ := ∏ i, law (q i) T (j i)

/-- `n(j)`, the number of points at distances `2 j_i`. -/
def prodSize (q : ι → ℕ) (j : ι → ℕ) : ℕ := ∏ i, shellSize (q i) (j i)

theorem prodSize_le (q : ι → ℕ) (hq : ∀ i, 1 ≤ q i) (j : ι → ℕ) :
    prodSize q j ≤ 2 ^ Fintype.card ι * (∏ i, q i ^ j i) ^ 2 := by
  unfold prodSize
  rw [← prod_pow, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod fun i _ => shellSize_le (hq i) _

/-- **Lemma 11** for any finite number of factors, with an explicit constant.
`h` is the class number and `e i` is `ord_{p_i}(2)`. -/
theorem lemma11 (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) {h : ℕ} (hh : 1 ≤ h) (e : ι → ℕ)
    {T : ℕ} (hT : h ≤ T) :
    ∃ j : ι → ℕ, (1 / (2 * 3 ^ h)) ^ Fintype.card ι / ((T : ℝ) + 1) ^ Fintype.card ι ≤
        weight q T j ∧
      ∀ i, j i ≤ T ∧ (12 / 11 : ℝ) ^ (T - h) / 4 ≤ (q i : ℝ) ^ j i ∧ h ∣ j i + 2 * e i := by
  choose j hj using fun i => lemma11_one (hq i) hh (e i) hT
  refine ⟨j, ?_, fun i => ⟨(hj i).1, (hj i).2.1, (hj i).2.2.1⟩⟩
  rw [← div_pow, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (hj i).2.2.2

end Product

end Crit.Walk
