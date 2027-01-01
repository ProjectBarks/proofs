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

public import QuaternionKernel.Ideals.Detector

/-!
# Lemma 9 in explicit form
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped Finset Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The decay `y^(-1/d)` of the relative error. -/
def decay (K : Type*) [Field K] [NumberField K] (y : ℝ) : ℝ := y ^ (-(1 / deg K : ℝ))

lemma decay_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ decay K y := rpow_nonneg hy _

lemma decay_anti {y z : ℝ} (hy : 0 < y) (h : y ≤ z) : decay K z ≤ decay K y :=
  rpow_le_rpow_of_nonpos hy h (neg_nonpos.2 (by positivity))

/-- Dyadic summation. -/
lemma dyadic {y Y : ℕ} (hy : 1 ≤ y) (hyY : y ≤ Y) {B : ℝ} (hB : 0 ≤ B)
    (F : Finset (Ideal (𝓞 K))) (hF : ∀ n ∈ F, y ≤ absNorm n ∧ absNorm n ≤ Y)
    (h : ∀ j : ℕ, rsum {n ∈ F | 2 ^ j * y ≤ absNorm n ∧ absNorm n < 2 * (2 ^ j * y)} ≤ B) :
    rsum F ≤ 2 * (log (Y / y) + 1) * B := by
  set k := Nat.log 2 (Y / y)
  have hq : Y / y ≠ 0 := (Nat.div_pos hyY hy).ne'
  have hmap : ∀ n ∈ F, Nat.log 2 (absNorm n / y) ∈ range (k + 1) := fun n hn =>
    mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_div_right (hF n hn).2)))
  have hk : (k : ℝ) + 1 ≤ 2 * (log (Y / y) + 1) := by
    have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
    have h1 : (2 : ℝ) ^ k ≤ Y / y := by
      rw [le_div_iff₀ hy0]
      exact_mod_cast (Nat.le_div_iff_mul_le hy).1 (Nat.pow_log_le_self 2 hq)
    have h2 := log_le_log (by positivity) h1
    rw [log_pow] at h2
    have := log_two_gt_d9
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk hB)
  rw [rsum, ← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_card_nsmul _ _ B fun j _ => (rsum_mono fun n hn => ?_).trans (h j)).trans_eq
    (by simp)
  rw [mem_filter] at hn ⊢
  obtain ⟨hn, rfl⟩ := hn
  have h0 : absNorm n / y ≠ 0 := (Nat.div_pos (hF n hn).1 hy).ne'
  refine ⟨hn, (Nat.le_div_iff_mul_le hy).1 (Nat.pow_log_le_self 2 h0), ?_⟩
  have := (Nat.div_lt_iff_lt_mul hy).1 (Nat.lt_pow_succ_log_self one_lt_two (absNorm n / y))
  rw [pow_succ] at this
  linarith

variable (K) in
/-- Summing the block bound over `[y, Y]`. -/
lemma range_bound : ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ (V : Ideal (𝓞 K)) (θ : ℝ), V ≠ 0 → 0 ≤ θ →
    ∀ v w y Y : ℕ, 5 ≤ v → v ≤ w → 1 ≤ y → y ≤ Y → ∀ F : Finset (Ideal (𝓞 K)), Cut V θ F →
      (∀ n ∈ F, Rough w n ∧ y ≤ absNorm n ∧ absNorm n ≤ Y) →
      rsum F ≤ (log (Y / y) + 1) * (C * θ / log v + C' * nm V ^ deg K * (v : ℝ) ^ kap K *
        decay K y) := by
  obtain ⟨C, C', hC, hC', h⟩ := block_bound K
  refine ⟨2 * C, 2 * C', by positivity, by positivity,
    fun V θ hV hθ v w y Y hv hvw hy hyY F hcut hF => ?_⟩
  have hlv := (log_pred_ge hv).2
  have hlv0 : 0 < log v := by linarith
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have := nm_nonneg V
  have := decay_nonneg (K := K) hy0.le
  refine (dyadic hy hyY (B := C * θ / log v + C' * nm V ^ deg K * (v : ℝ) ^ kap K * decay K y)
    (by positivity) F (fun n hn => (hF n hn).2) fun j => ?_).trans_eq (by ring)
  have hj : y ≤ 2 ^ j * y := Nat.le_mul_of_pos_left y (by positivity)
  refine (h V θ hV hθ v w (2 ^ j * y) hv hvw (hy.trans hj) _ (hcut.mono (filter_subset _ _))
    fun n hn => ?_).trans ?_
  · rw [mem_filter] at hn; exact ⟨(hF n hn.1).1, hn.2⟩
  · have := decay_anti (K := K) hy0 (Nat.cast_le.2 hj)
    unfold decay at this ⊢
    gcongr

variable (K) in
/-- **Lemma 9(b)**, explicit form. -/
theorem rsum_rough_range_le : ∃ C : ℝ, 0 < C ∧ ∀ v w y Y : ℕ, 5 ≤ v → v ≤ w → 1 ≤ y → y ≤ Y →
    ∀ F : Finset (Ideal (𝓞 K)), (∀ n ∈ F, Rough w n ∧ y ≤ absNorm n ∧ absNorm n ≤ Y) →
      rsum F ≤ (log (Y / y) + 1) * (C / log v + C * (v : ℝ) ^ kap K * decay K y) := by
  obtain ⟨C, C', hC, hC', h⟩ := range_bound K
  refine ⟨C + C', by positivity, fun v w y Y hv hvw hy hyY F hF => ?_⟩
  refine (h 1 1 one_ne_zero zero_le_one v w y Y hv hvw hy hyY F (cut_one F) hF).trans ?_
  have hlv := (log_pred_ge hv).2
  have hlv0 : 0 < log v := by linarith
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : 0 ≤ log (Y / y) := log_nonneg ((one_le_div hy0).2 (by exact_mod_cast hyY))
  have := decay_nonneg (K := K) hy0.le
  rw [nm_one]
  simp only [mul_one, one_pow]
  gcongr <;> linarith

variable (K) in
/-- **Lemma 9(c)**, explicit form. The constant `C` and the exponent `kap K` do not depend on
the detector or on its group of values; only `E` does. -/
theorem rsum_rough_class_le : ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type*) [AddCommGroup G] [Fintype G] (D : Detector K G), ∃ E : ℝ, 0 ≤ E ∧
    ∀ v w Y : ℕ, 5 ≤ v → v ≤ w → w ≤ Y → ∀ (ξ : G) (F : Finset (Ideal (𝓞 K))),
      (∀ n ∈ F, Rough w n ∧ n ≠ 1 ∧ absNorm n ≤ Y ∧ D.Good n ∧ D.det n = ξ) →
      rsum F ≤ (log (Y / w) + 1) *
        (C / (Fintype.card G * log v) + E * (v : ℝ) ^ kap K * decay K w) := by
  obtain ⟨C, C', hC, hC', h⟩ := range_bound K
  refine ⟨C, hC, fun G _ _ D => ⟨C' * nm D.V ^ deg K,
    mul_nonneg hC'.le (pow_nonneg (nm_nonneg _) _), fun v w Y hv hvw hwY ξ F hF => ?_⟩⟩
  refine (h D.V _ D.V_ne_zero (by positivity) v w w Y hv hvw (by omega) hwY F
    (D.cut ξ F fun n hn => (hF n hn).2.2.2) fun n hn => ?_).trans_eq (by ring)
  obtain ⟨h1, h2, h3, _⟩ := hF n hn
  have := h1.le h2
  exact ⟨h1, by unfold nm at this; exact_mod_cast this, h3⟩

end

end QuaternionKernel.Ideals
