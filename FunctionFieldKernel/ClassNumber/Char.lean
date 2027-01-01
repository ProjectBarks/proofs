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

/-! The quadratic character `g ↦ (F / g)` on monic polynomials over a finite field `k`,
computed through the roots of `g` in an algebraically closed extension `Ω`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace ClassNumber

open Polynomial Finset

noncomputable section

/-! ### Euler's criterion in an ambient field -/

section Sign

variable {Ω : Type} [Field Ω] [DecidableEq Ω]

/-- Euler's criterion for the subfield with `Q` elements. -/
def sgn (Q : ℕ) (y : Ω) : ℤ := if y = 0 then 0 else if y ^ (Q / 2) = 1 then 1 else -1

theorem sgn_cases (Q : ℕ) (y : Ω) : sgn Q y = 0 ∨ sgn Q y = 1 ∨ sgn Q y = -1 := by
  unfold sgn; split_ifs <;> simp

@[simp] theorem sgn_eq_zero {Q : ℕ} {y : Ω} : sgn Q y = 0 ↔ y = 0 := by
  unfold sgn; split_ifs <;> simp_all

theorem abs_sgn_le (Q : ℕ) (y : Ω) : |sgn Q y| ≤ 1 := by
  rcases sgn_cases Q y with h | h | h <;> simp [h]

theorem half_spec {Q : ℕ} (hQ : Odd Q) : 2 * (Q / 2) = Q - 1 := by
  obtain ⟨m, rfl⟩ := hQ; omega

theorem pow_sub_one_of_fix {Q : ℕ} (hQ : 1 < Q) {y : Ω} (hy : y ^ Q = y) (h0 : y ≠ 0) :
    y ^ (Q - 1) = 1 := by
  apply mul_right_cancel₀ h0
  rw [← pow_succ, Nat.sub_add_cancel hQ.le, hy, one_mul]

theorem cast_sgn {Q : ℕ} (hQ : Odd Q) (hQ1 : 1 < Q) {y : Ω} (hy : y ^ Q = y) :
    (sgn Q y : Ω) = y ^ (Q / 2) := by
  have hh := half_spec hQ
  unfold sgn
  split_ifs with h0 h1
  · subst h0; rw [zero_pow (by omega)]; simp
  · simp [h1]
  · have : (y ^ (Q / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hh, pow_sub_one_of_fix hQ1 hy h0]
    rcases sq_eq_one_iff.1 this with h | h
    · exact absurd h h1
    · simp [h]

theorem sgn_inj {a b : ℤ} (h2 : (2 : Ω) ≠ 0) (ha : a = 0 ∨ a = 1 ∨ a = -1)
    (hb : b = 0 ∨ b = 1 ∨ b = -1) (h : (a : Ω) = b) : a = b := by
  have hne : (1 : Ω) ≠ -1 := fun e => h2 (by linear_combination e)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all [eq_comm (a := (-1 : Ω))]

theorem sgn_mul {Q : ℕ} (hQ : Odd Q) (hQ1 : 1 < Q) (h2 : (2 : Ω) ≠ 0) {y z : Ω}
    (hy : y ^ Q = y) (hz : z ^ Q = z) : sgn Q (y * z) = sgn Q y * sgn Q z := by
  refine sgn_inj h2 (sgn_cases _ _) ?_ ?_
  · rcases sgn_cases Q y with h | h | h <;> rcases sgn_cases Q z with h' | h' | h' <;> simp [h, h']
  · rw [Int.cast_mul, cast_sgn hQ hQ1 hy, cast_sgn hQ hQ1 hz,
      cast_sgn hQ hQ1 (by rw [mul_pow, hy, hz]), mul_pow]

@[simp] theorem sgn_one (Q : ℕ) : sgn Q (1 : Ω) = 1 := by simp [sgn]

theorem sgn_pow {Q : ℕ} (hQ : Odd Q) (hQ1 : 1 < Q) (h2 : (2 : Ω) ≠ 0) {y : Ω}
    (hy : y ^ Q = y) (n : ℕ) : sgn Q (y ^ n) = sgn Q y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, sgn_mul hQ hQ1 h2 (by rw [← pow_mul, mul_comm, pow_mul, hy]) hy, ih]

theorem sgn_eq_of_pow_eq {Q Q' : ℕ} (hQ : Odd Q) (hQ1 : 1 < Q) (hQ' : Odd Q') (hQ1' : 1 < Q')
    (h2 : (2 : Ω) ≠ 0) {y z : Ω} (hy : y ^ Q = y) (hz : z ^ Q' = z) (i : ℕ)
    (h : z ^ (Q' / 2) = (y ^ (Q / 2)) ^ i) : sgn Q' z = sgn Q y ^ i := by
  refine sgn_inj h2 (sgn_cases _ _) ?_ ?_
  · rcases sgn_cases Q y with h | h | h <;> rw [h]
    · rcases i with _ | i <;> simp
    · simp
    · rcases neg_one_pow_eq_or ℤ i with e | e <;> simp [e]
  · rw [Int.cast_pow, cast_sgn hQ hQ1 hy, cast_sgn hQ' hQ1' hz, h]

end Sign

/-! ### Finite sets of polynomials -/

section Sets

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

variable (k) in
/-- Polynomials of degree `< n`. -/
def low (n : ℕ) : Finset k[X] :=
  univ.image fun v : Fin n → k => ∑ i : Fin n, C (v i) * X ^ (i : ℕ)

theorem coeff_sum_fin {n : ℕ} (v : Fin n → k) (m : ℕ) :
    (∑ i : Fin n, C (v i) * X ^ (i : ℕ)).coeff m = if h : m < n then v ⟨m, h⟩ else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single ⟨m, h⟩ (fun i _ hi => if_neg fun e => hi (Fin.ext e.symm)) (by simp)]
    simp
  · exact sum_eq_zero fun i _ => if_neg (by omega)

theorem mem_low {n : ℕ} {g : k[X]} : g ∈ low k n ↔ g.degree < n := by
  rw [degree_lt_iff_coeff_zero]
  simp only [low, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩ m hm
    rw [coeff_sum_fin, dif_neg (by omega)]
  · intro h
    refine ⟨fun i => g.coeff i, ?_⟩
    ext m
    rw [coeff_sum_fin]
    split_ifs with hm
    · rfl
    · exact (h m (by omega)).symm

theorem card_low (n : ℕ) : (low k n).card = Fintype.card k ^ n := by
  rw [low, card_image_of_injective]
  · simp
  · intro v w h
    funext i
    have := congrArg (fun p : k[X] => p.coeff i) h
    simp only [coeff_sum_fin] at this
    simpa using this

theorem add_low {n : ℕ} {g r : k[X]} (hg : g.Monic) (hn : g.natDegree = n) (hr : r.degree < n) :
    (g + r).Monic ∧ (g + r).natDegree = n := by
  have hlt : r.degree < g.degree := by rwa [degree_eq_natDegree hg.ne_zero, hn]
  exact ⟨hg.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hn]⟩

variable (k) in
/-- Monic polynomials of degree `n`. -/
def monics (n : ℕ) : Finset k[X] := (low k n).image (X ^ n + ·)

theorem mem_monics {n : ℕ} {g : k[X]} : g ∈ monics k n ↔ g.Monic ∧ g.natDegree = n := by
  simp only [monics, mem_image, mem_low]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact add_low (monic_X_pow n) (natDegree_X_pow n) hr
  · rintro ⟨hg, rfl⟩
    refine ⟨g - X ^ g.natDegree, ?_, by ring⟩
    have := degree_sub_lt_left (p := g) (q := X ^ g.natDegree)
      (by rw [degree_X_pow, degree_eq_natDegree hg.ne_zero]) hg.ne_zero
      (by rw [hg.leadingCoeff, leadingCoeff_X_pow])
    rwa [degree_eq_natDegree hg.ne_zero] at this

theorem card_monics (n : ℕ) : (monics k n).card = Fintype.card k ^ n := by
  rw [monics, card_image_of_injective _ (add_right_injective _), card_low]

/-- Summing over multiples of a fixed monic polynomial. -/
theorem sum_monics_dvd {h : k[X]} (hh : h.Monic) {n : ℕ} (hn : h.natDegree ≤ n)
    (f : k[X] → ℝ) [DecidablePred (h ∣ ·)] :
    ∑ g ∈ (monics k n).filter (h ∣ ·), f g = ∑ g ∈ monics k (n - h.natDegree), f (h * g) := by
  have : (monics k n).filter (h ∣ ·) = (monics k (n - h.natDegree)).image (h * ·) := by
    ext g
    simp only [mem_filter, mem_monics, mem_image]
    constructor
    · rintro ⟨⟨hg, rfl⟩, g', rfl⟩
      rw [hh.natDegree_mul' (right_ne_zero_of_mul hg.ne_zero)]
      exact ⟨g', ⟨hh.of_mul_monic_left hg, by omega⟩, rfl⟩
    · rintro ⟨g', ⟨hg', e⟩, rfl⟩
      exact ⟨⟨hh.mul hg', by rw [hh.natDegree_mul hg']; omega⟩, dvd_mul_right _ _⟩
  rw [this, sum_image fun _ _ _ _ e => mul_left_cancel₀ hh.ne_zero e]

end Sets

end

end ClassNumber
