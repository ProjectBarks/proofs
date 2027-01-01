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

public import QuaternionKernel.Ideals.Bounds

/-!
# Lemma 9(b) and (c) with one shared constant
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped Finset Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

lemma decay_eq (y : ℝ) : decay K y = y ^ (-(1 / (Module.finrank ℚ K : ℝ))) := by
  rw [decay, deg, RingOfIntegers.rank]

lemma win_le {v y Y : ℕ} (hv : 5 ≤ v) (hy : 1 ≤ y) (hyY : y ≤ Y) {a b e : ℝ} (hab : a ≤ b) :
    (log ((Y : ℝ) / y) + 1) * (a / log v + e * (v : ℝ) ^ kap K * decay K y) ≤
      (log ((Y : ℝ) / y) + 1) * (b / log v + e * (v : ℝ) ^ kap K * decay K y) := by
  have hlv := (log_pred_ge hv).2
  have hlv0 : 0 < log v := by linarith
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : 0 ≤ log ((Y : ℝ) / y) := log_nonneg ((one_le_div hy0).2 (by exact_mod_cast hyY))
  gcongr

/-- Restricting a detector to the ideals prime to a multiple `M` of `W`. -/
def Detector.restrict {G : Type*} [AddCommGroup G] (D : Detector K G) (M : Ideal (𝓞 K))
    (hM : M ≠ 0) (hWM : D.W ∣ M) : Detector K G :=
  { D with
    W := M
    W_ne_zero := hM
    cop_of_cop := fun n h => D.cop_of_cop n (h.symm.of_dvd_left hWM).symm
    det_mul := fun a b ha hb h1 h2 => D.det_mul a b ha hb (h1.symm.of_dvd_left hWM).symm
      (h2.symm.of_dvd_left hWM).symm
    det_span := fun a ha h => D.det_span a ha (h.symm.of_dvd_left hWM).symm }

variable (K) in
/-- **Lemma 9(b), (c)** with one constant `C` and the exponent `kap K`, both independent of
the detector. -/
theorem lemma9_explicit : ∃ C : ℝ, 0 < C ∧
    (∀ v w y Y : ℕ, 5 ≤ v → v ≤ w → w ≤ y → y ≤ Y → ∀ F : Finset (Ideal (𝓞 K)),
      (∀ n ∈ F, Rough w n ∧ y ≤ absNorm n ∧ absNorm n < Y) →
      rsum F ≤ (log ((Y : ℝ) / y) + 1) *
        (C / log v + C * (v : ℝ) ^ kap K * (y : ℝ) ^ (-(1 / (Module.finrank ℚ K : ℝ))))) ∧
    ∀ (G : Type*) [AddCommGroup G] [Fintype G] (D : Detector K G), ∃ E : ℝ, 0 ≤ E ∧
      ∀ v w Y : ℕ, 5 ≤ v → v ≤ w → w ≤ Y → ∀ (x : G) (F : Finset (Ideal (𝓞 K))),
        (∀ n ∈ F, Rough w n ∧ Cop n D.W ∧ n ≠ 1 ∧ D.det n = x ∧ absNorm n < Y) →
        rsum F ≤ (log ((Y : ℝ) / w) + 1) *
          (C * (1 / Fintype.card G) / log v +
            E * (v : ℝ) ^ kap K * (w : ℝ) ^ (-(1 / (Module.finrank ℚ K : ℝ)))) := by
  obtain ⟨C, C', hC, hC', h⟩ := range_bound K
  refine ⟨C + C', by positivity, fun v w y Y hv hvw hwy hyY F hF => ?_, fun G _ _ D => ?_⟩
  · have hy : 1 ≤ y := by omega
    rw [← decay_eq]
    refine (h 1 1 one_ne_zero zero_le_one v w y Y hv hvw hy hyY F (cut_one F) fun n hn =>
      ⟨(hF n hn).1, (hF n hn).2.1, (hF n hn).2.2.le⟩).trans ?_
    have hlv := (log_pred_ge hv).2
    have hlv0 : 0 < log v := by linarith
    have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
    have : 0 ≤ log ((Y : ℝ) / y) := log_nonneg ((one_le_div hy0).2 (by exact_mod_cast hyY))
    have := decay_nonneg (K := K) hy0.le
    rw [nm_one]
    simp only [mul_one, one_pow]
    gcongr <;> linarith
  · refine ⟨C' * nm D.V ^ deg K, mul_nonneg hC'.le (pow_nonneg (nm_nonneg _) _),
      fun v w Y hv hvw hwY x F hF => ?_⟩
    rw [← decay_eq]
    refine (h D.V (1 / Fintype.card G) D.V_ne_zero (by positivity) v w w Y hv hvw (by omega) hwY
      F (D.cut x F fun n hn => ⟨⟨(hF n hn).1.1, (hF n hn).2.1⟩, (hF n hn).2.2.2.1⟩)
      fun n hn => ?_).trans (win_le hv (by omega) hwY
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    obtain ⟨h1, _, h2, _, h3⟩ := hF n hn
    have := h1.le h2
    exact ⟨h1, by unfold nm at this; exact_mod_cast this, h3.le⟩

end

end QuaternionKernel.Ideals
