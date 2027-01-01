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
# A negative moment bound from four rotated samples

If four positive numbers `c i` in `[e^{-L}, e^L]` have product at least `m ^ 2 ≥ 1`, then for
small `s > 0` the mean of `c i ^ (-s)` is below `1` by an amount proportional to `s (1 - 1/m)`.
This replaces the nonamenability argument in the proof of Lemma 12.
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open Real Finset

/-- `exp (-s ℓ) ≤ 1 - s ℓ + s² L²` when `|ℓ| ≤ L` and `s L ≤ 1`. -/
theorem exp_neg_mul_le {s ℓ L : ℝ} (hs : 0 ≤ s) (hℓ : |ℓ| ≤ L) (hsL : s * L ≤ 1) :
    exp (-(s * ℓ)) ≤ 1 - s * ℓ + s ^ 2 * L ^ 2 := by
  have h1 : |-(s * ℓ)| ≤ s * L := by
    rw [abs_neg, abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hℓ hs
  have h2 := (abs_le.1 (abs_exp_sub_one_sub_id_le (h1.trans hsL))).2
  have h3 : (-(s * ℓ)) ^ 2 ≤ (s * L) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  nlinarith

/-- The four-point moment bound. -/
theorem mean_rpow_le {c : Fin 4 → ℝ} {m s L : ℝ} (hc : ∀ i, 0 < c i)
    (hL : ∀ i, |log (c i)| ≤ L) (hm : 1 ≤ m) (hprod : m ^ 2 ≤ ∏ i, c i)
    (hs : 0 ≤ s) (hsL : s * L ≤ 1) :
    (∑ i, c i ^ (-s)) / 4 + s / 2 * (1 - 1 / m) ≤ 1 + s ^ 2 * L ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hsum : ∑ i, c i ^ (-s) ≤ ∑ i, (1 - s * log (c i) + s ^ 2 * L ^ 2) := by
    refine sum_le_sum fun i _ => ?_
    rw [rpow_def_of_pos (hc i), show log (c i) * -s = -(s * log (c i)) by ring]
    exact exp_neg_mul_le hs (hL i) hsL
  have hlog : 2 * log m ≤ ∑ i, log (c i) := by
    rw [← log_prod (fun i _ => (hc i).ne')]
    have := log_le_log (by positivity) hprod
    rwa [log_pow] at this
  have hgain : 1 - 1 / m ≤ log m := by
    rw [one_div]; exact one_sub_inv_le_log_of_pos hm0
  have hexp : ∑ i, (1 - s * log (c i) + s ^ 2 * L ^ 2) =
      4 * (1 + s ^ 2 * L ^ 2) - s * ∑ i, log (c i) := by
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]; simp; ring
  have : s * (2 * (1 - 1 / m)) ≤ s * ∑ i, log (c i) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  linarith

/-- Choice of the exponent: if `β > 0` is the mean gain and `L` bounds the logarithms, some
`s ∈ (0, 1]` makes `1 + s² L² - (s/2) β` smaller than `1`. -/
theorem exists_exponent {β L : ℝ} (hβ : 0 < β) (hL : 0 ≤ L) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * L ≤ 1 ∧ 1 + s ^ 2 * L ^ 2 - s / 2 * β < 1 := by
  set s := min (1 / (L + 1)) (β / (4 * (L ^ 2 + 1))) with hsdef
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have h1 : s ≤ 1 / (L + 1) := min_le_left _ _
  have h2 : s ≤ β / (4 * (L ^ 2 + 1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h1 h2
  refine ⟨s, hs, by nlinarith, by nlinarith, ?_⟩
  have h3 : s * L ^ 2 ≤ β / 4 := by nlinarith
  nlinarith

end QuaternionKernel.Kernel
