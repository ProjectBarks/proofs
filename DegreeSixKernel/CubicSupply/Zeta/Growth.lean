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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CubicSupply.Zeta.Count
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# From the mass of prime ideals to the residue of the Dedekind zeta function
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Zeta

open NumberField Module Finset Ideal Real

variable {L : Type*} [Field L] [NumberField L]

theorem A_mono {x y : ℝ} (h : x ≤ y) : A L x ≤ A L y :=
  sum_le_sum_of_subset_of_nonneg (ideals_mono h) fun I _ _ => div_nonneg zero_le_one (N_nonneg I)

open Classical in
theorem sum_log_dvd_le (P : Finset (Ideal (𝓞 L))) (hP : ∀ q ∈ P, Prime q) {I : Ideal (𝓞 L)}
    (hI : I ≠ ⊥) : ∑ q ∈ P, (if q ∣ I then log (N q) else 0) ≤ log (N I) := by
  rw [← sum_filter, log_N_eq_sum hI]
  have hsub : P.filter (· ∣ I) ⊆ (fac I).toFinset := fun q hq => by
    rw [mem_filter] at hq; exact Multiset.mem_toFinset.2 (mem_fac.2 ⟨hP q hq.1, hq.2, hI⟩)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => log_N_nonneg q).trans ?_
  rw [sum_multiset_map_count]
  refine sum_le_sum fun q hq => ?_
  have : (1 : ℝ) ≤ (fac I).count q := by
    exact_mod_cast Multiset.count_pos.2 (Multiset.mem_toFinset.1 hq)
  rw [nsmul_eq_mul]
  exact le_mul_of_one_le_left (log_N_nonneg q) this

theorem Bsum_ge (P : Finset (Ideal (𝓞 L))) {y x : ℝ}
    (hP : ∀ q ∈ P, Prime q ∧ N q * y ≤ x) : mass L P * A L y ≤ Bsum L x := by
  classical
  calc mass L P * A L y ≤ ∑ q ∈ P, ∑ I ∈ (ideals L x).filter (q ∣ ·), log (N q) / N I := by
        rw [mass, sum_mul]
        refine sum_le_sum fun q hq => ?_
        have h0 := (hP q hq).1.ne_zero
        rw [sum_multiples h0]
        refine (mul_le_mul_of_nonneg_left (A_mono ((le_div_iff₀' (N_pos h0)).2 (hP q hq).2))
          (div_nonneg (log_N_nonneg q) (N_nonneg q))).trans (le_of_eq ?_)
        rw [A, mul_sum]
        exact sum_congr rfl fun I _ => by rw [N_mul]; ring
    _ = ∑ I ∈ ideals L x, (∑ q ∈ P, if q ∣ I then log (N q) else 0) / N I := by
        simp_rw [sum_filter, sum_div, ite_div, zero_div]
        rw [sum_comm]
    _ ≤ Bsum L x := sum_le_sum fun I hI => div_le_div_of_nonneg_right
        (sum_log_dvd_le P (fun q hq => (hP q hq).1) (mem_ideals.1 hI).1) (N_nonneg I)

theorem sum_log_div_le (F : Finset (Ideal (𝓞 L))) {z : ℝ} (hF : F ⊆ ideals L z) :
    ∑ I ∈ F, log (N I) / N I ≤ log z * ∑ I ∈ F, 1 / N I := by
  rw [mul_sum]
  refine sum_le_sum fun I hI => ?_
  obtain ⟨h0, hz⟩ := mem_ideals.1 (hF hI)
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (log_le_log (N_pos h0) hz) (N_nonneg I)

theorem Bsum_le {y x : ℝ} (h : y ≤ x) : Bsum L x ≤ log y * A L y + log x * (A L x - A L y) := by
  classical
  unfold A Bsum
  rw [← sum_sdiff (ideals_mono (L := L) h), ← sum_sdiff (f := fun I => 1 / N I) (ideals_mono h),
    add_sub_cancel_right, add_comm]
  exact add_le_add (sum_log_div_le _ subset_rfl) (sum_log_div_le _ sdiff_subset)

theorem thr_pos : 0 < thr (finrank ℚ L) (dsc L) := by
  have := one_le_dsc (L := L)
  have : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  unfold thr primB; positivity

theorem A_double_le {y : ℝ} (hy : thr (finrank ℚ L) (dsc L) ≤ y) :
    A L (2 * y) - A L y ≤ cntC (finrank ℚ L) * dedekindZeta_residue L := by
  classical
  have hy0 : 0 < y := thr_pos.trans_le hy
  unfold A
  rw [← sum_sdiff (ideals_mono (L := L) (show y ≤ 2 * y by linarith)), add_sub_cancel_right]
  have hF : ∀ I ∈ ideals L (2 * y) \ ideals L y, I ≠ ⊥ ∧ y < N I ∧ N I ≤ 2 * y := fun I hI => by
    rw [mem_sdiff, mem_ideals, mem_ideals] at hI
    exact ⟨hI.1.1, not_le.1 fun h => hI.2 ⟨hI.1.1, h⟩, hI.1.2⟩
  calc _ ≤ ∑ _I ∈ ideals L (2 * y) \ ideals L y, 1 / y := sum_le_sum fun I hI =>
        one_div_le_one_div_of_le hy0 (hF I hI).2.1.le
    _ = ((ideals L (2 * y) \ ideals L y).card : ℝ) / y := by simp [div_eq_mul_inv]
    _ ≤ _ := by rw [div_le_iff₀ hy0]; exact (card_block_le hy _ hF).trans (le_of_eq (by ring))

theorem A_diff_le {y : ℝ} (hy : thr (finrank ℚ L) (dsc L) ≤ y) (k : ℕ) :
    A L (2 ^ k * y) - A L y ≤ k * (cntC (finrank ℚ L) * dedekindZeta_residue L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy0 : 0 < y := thr_pos.trans_le hy
    have h := A_double_le (L := L) (y := 2 ^ k * y)
      (hy.trans (le_mul_of_one_le_left hy0.le (one_le_pow₀ one_le_two)))
    rw [pow_succ', mul_assoc]; push_cast; linarith

/-- **Passage.** If primes of norm at most `2^k` carry mass `M`, then the residue is large. -/
theorem residue_ge (P : Finset (Ideal (𝓞 L))) {y : ℝ} (hy : thr (finrank ℚ L) (dsc L) ≤ y)
    (hy1 : 1 ≤ y) (k : ℕ) (hP : ∀ q ∈ P, Prime q ∧ N q ≤ 2 ^ k) (hM : log y ≤ mass L P) :
    mass L P - log y ≤
      (log y + k * log 2) * (k * (cntC (finrank ℚ L) * dedekindZeta_residue L)) := by
  have hy0 : 0 < y := by linarith
  have h1 := Bsum_ge P (y := y) (x := 2 ^ k * y) fun q hq =>
    ⟨(hP q hq).1, mul_le_mul_of_nonneg_right (hP q hq).2 hy0.le⟩
  have h2 := Bsum_le (L := L) (le_mul_of_one_le_left hy0.le (one_le_pow₀ (n := k) one_le_two))
  rw [log_mul (by positivity) hy0.ne', log_pow, add_comm (k * log 2)] at h2
  have h3 := A_diff_le hy k
  have h4 := one_le_A (L := L) hy1
  have h5 : 0 ≤ log y + k * log 2 := by
    have := log_nonneg hy1; positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h5]

end CubicSupply.Zeta
end
