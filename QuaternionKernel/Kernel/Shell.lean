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
# Choosing a heavy shell far from the origin

`mass T n` is the mass of the `T`-step law on the shell `[n, n+1)`. If the mass on the first
`N` shells is at most `A λ^T e^{a N}` and all mass lies in the first `L (T+1)` shells, then for
large `T` some shell at linear distance carries mass of order `1/T`.
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open Real Finset

/-- For `λ < 1` there is a slope `q` such that `A λ^T e^{a (T/q)} ≤ 1/2` for large `T`. -/
theorem exists_slope {lam a A : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1) (ha : 0 ≤ a) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ T₀ : ℕ, ∀ T, T₀ ≤ T → A * lam ^ T * exp (a * ((T / q : ℕ) : ℝ)) ≤ 1 / 2 := by
  -- choose `q` with `lam ^ q * exp a ≤ 1/2`
  have h1 : Filter.Tendsto (fun q : ℕ => lam ^ q * exp a) Filter.atTop (nhds (0 * exp a)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam).mul_const _
  rw [zero_mul] at h1
  obtain ⟨q, hq, hq1⟩ := ((h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨q, hq1, ?_⟩
  have h2 : Filter.Tendsto (fun j : ℕ => |A| * exp a * (1 / 2 : ℝ) ^ j) Filter.atTop
      (nhds (|A| * exp a * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h2
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1
    (h2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨q * J, fun T hT => ?_⟩
  set j := T / q
  have hj : J ≤ j := (Nat.le_div_iff_mul_le hq1).2 (by rwa [mul_comm])
  have hT' : lam ^ T ≤ (lam ^ q) ^ j := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hlam0 hlam.le (Nat.mul_div_le T q)
  have he : exp (a * j) = exp a ^ j := by rw [← exp_nat_mul, mul_comm]
  have hpos : 0 ≤ lam ^ T * exp (a * j) := by positivity
  calc A * lam ^ T * exp (a * j) = A * (lam ^ T * exp (a * j)) := by ring
    _ ≤ |A| * (lam ^ T * exp (a * j)) :=
        mul_le_mul_of_nonneg_right (le_abs_self A) hpos
    _ ≤ |A| * ((lam ^ q) ^ j * exp (a * j)) := by gcongr
    _ = |A| * 1 * (lam ^ q * exp a) ^ j := by rw [he, mul_pow]; ring
    _ ≤ |A| * exp a * (lam ^ q * exp a) ^ j := by gcongr; exact one_le_exp ha
    _ ≤ |A| * exp a * (1 / 2 : ℝ) ^ j := by gcongr
    _ ≤ 1 / 2 := hJ j hj

/-- Pigeonhole on the far shells. -/
theorem exists_shell {mass : ℕ → ℕ → ℝ} {lam a A : ℝ} {L : ℕ} (hlam0 : 0 ≤ lam) (hlam : lam < 1)
    (ha : 0 ≤ a) (hL : 1 ≤ L)
    (htot : ∀ T, 1 ≤ ∑ n ∈ range (L * (T + 1)), mass T n)
    (hnear : ∀ T N, ∑ n ∈ range N, mass T n ≤ A * lam ^ T * exp (a * N)) :
    ∃ c₂ c₃ : ℝ, ∃ T₀ : ℕ, 0 < c₂ ∧ 0 < c₃ ∧ ∀ T, T₀ ≤ T → ∃ R : ℕ,
      1 ≤ R ∧ c₂ * T ≤ R ∧ R ≤ 2 * L * T ∧ c₃ / T ≤ mass T R := by
  obtain ⟨q, hq, T₀, hT₀⟩ := exists_slope (A := A) hlam0 hlam ha
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨1 / (2 * q), 1 / (4 * L), max T₀ (2 * q), by positivity, by positivity,
    fun T hT => ?_⟩
  have hTa : T₀ ≤ T := le_of_max_le_left hT
  have hTb : 2 * q ≤ T := le_of_max_le_right hT
  set N := T / q with hN
  have hN2 : 2 ≤ N := (Nat.le_div_iff_mul_le hq).2 hTb
  have hNT : N ≤ T := Nat.div_le_self T q
  have hNM : N ≤ L * (T + 1) := by nlinarith
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hnear' : ∑ n ∈ range N, mass T n ≤ 1 / 2 := (hnear T N).trans (hT₀ T hTa)
  have hsplit := sum_range_add_sum_Ico (mass T) hNM
  have hfar : 1 / 2 ≤ ∑ n ∈ Ico N (L * (T + 1)), mass T n := by linarith [htot T]
  have hne : (Ico N (L * (T + 1))).Nonempty := ⟨N, mem_Ico.2 ⟨le_rfl, by nlinarith⟩⟩
  have hcard : ((Ico N (L * (T + 1))).card : ℝ) ≤ 2 * L * T := by
    rw [Nat.card_Ico]
    have : L * (T + 1) - N ≤ 2 * L * T := by
      have : L * (T + 1) ≤ 2 * L * T := by nlinarith
      omega
    exact_mod_cast this
  obtain ⟨R, hR, hRm⟩ := exists_le_of_sum_le hne (f := fun _ => (1 / (4 * L) / T : ℝ))
    (g := mass T) (by
      rw [sum_const, nsmul_eq_mul]
      refine le_trans ?_ hfar
      calc _ ≤ (2 * L * T * (1 / (4 * L) / T) : ℝ) := by gcongr
        _ = 1 / 2 := by field_simp; ring)
  obtain ⟨hR1, hR2⟩ := mem_Ico.1 hR
  refine ⟨R, by omega, ?_, ?_, hRm⟩
  · have : T < q * (N + 1) := Nat.lt_mul_div_succ T hq
    have h4 : (T : ℝ) ≤ 2 * q * R := by
      have : T ≤ 2 * q * R := by nlinarith
      exact_mod_cast this
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  · have : L * (T + 1) ≤ 2 * L * T := by nlinarith
    omega

end QuaternionKernel.Kernel
