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

public import CubicKernel.Base
public import CubicKernel.Shell.Meas

@[expose] public section

/-! # Equidistribution of the measure -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open MeasureTheory Filter Topology Finset

theorem equi_arith {A V N E m s B k : ℝ} (hA : 0 < A) (hV : 0 < V) (hN : 0 < N) (hs : 0 < s)
    (hm : s / 2 ≤ m) (hB : 0 ≤ B)
    (hk : k ≤ A * (E * A) / (N * V) + (N * B + N * B) / m) :
    V / A ^ 2 * k ≤ E / N + (4 * (V / A ^ 2) * B + 1) * N ^ 1 * s⁻¹ := by
  have hκ : 0 < V / A ^ 2 := by positivity
  have hm0 : 0 < m := by linarith
  refine (mul_le_mul_of_nonneg_left hk hκ.le).trans ?_
  rw [mul_add, show V / A ^ 2 * (A * (E * A) / (N * V)) = E / N by field_simp]
  refine add_le_add le_rfl ?_
  calc _ ≤ V / A ^ 2 * ((N * B + N * B) / (s / 2)) := by gcongr
    _ = 4 * (V / A ^ 2) * B * N * s⁻¹ := by field_simp; ring
    _ ≤ _ := by rw [pow_one]; gcongr; linarith

theorem Lat.equidistributes {Γ : Type} [Group Γ] (Λ : Lat Γ) {a : GR → ℝ} (ha : Cc a)
    (ha0 : ∀ x, 0 ≤ a x) (hA : 0 < ∫ x, a x ∂haar) : Equidistributes (Λ.mu ha) := by
  set B := ∫ y, a y * Λ.per a y ∂haar
  have hB : 0 ≤ B := integral_nonneg fun y ↦ mul_nonneg (ha0 y) (Λ.per_nonneg ha0 y)
  have hV := Λ.vol_pos
  refine ⟨4 * (Λ.I (fun _ ↦ 1) / (∫ x, a x ∂haar) ^ 2) * B + 1, 1 / 2, 1, by positivity,
    by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with X hX Q _ _ pr hpr Ev
  have := Fintype.ofFinite Q
  have h := Lat.sum_kavg (Λ := Λ) ha hX hpr Ev
  have h1 := Lat.sip_psec_le (Λ := Λ) (pr := pr) ha ha0 (ind_nonneg {1}) (ind_le _)
  have h2 := Lat.sip_psec_le (Λ := Λ) (pr := pr) ha ha0 (ind_nonneg Ev) (ind_le _)
  rw [mass_eq (Λ.mu ha X) _ (T := Λ.suppX ha X) Finsupp.support_onFinset_subset]
  have e : ∑ g ∈ Λ.suppX ha X, ind (pr ⁻¹' Ev) g * Λ.mu ha X g =
      Λ.kap a * ∑ γ ∈ Λ.suppX ha X, ind Ev (pr γ) * kavg a X (Λ.ι γ) := by
    rw [mul_sum]
    exact sum_congr rfl fun γ _ ↦ mul_left_comm _ _ _
  rw [e, Real.rpow_neg (by linarith), Nat.card_eq_fintype_card (α := Q)]
  refine equi_arith hA hV (by exact_mod_cast Fintype.card_pos) (by positivity) (mX_spec hX).2.1 hB
    (h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity))))

end

end CubicKernel.Core.Sh
