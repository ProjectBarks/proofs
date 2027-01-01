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
public import CubicKernel.KernelCount.Mix
public import CubicKernel.KernelCount.Bump

@[expose] public section

/-! # From the kernel sum to a count -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open MeasureTheory Filter Topology Finset CubicKernel.Core.Sh

theorem cnt_arith {A V N E m M k n c Y : ℝ} (hV : 0 < V) (hN : 0 < N) (hc : 0 < c) (hY : 0 < Y)
    (hn : n * (c / Y) ≤ k) (hk : k ≤ A * (E * A) / (N * V) + (N * M * A + N * M * A) / m) :
    n ≤ (A ^ 2 / (V * c) * (E / N) + 2 * N * M * A / c / m) * Y := by
  rw [← mul_div_assoc, div_le_iff₀ hY] at hn
  refine le_of_mul_le_mul_right ((hn.trans (mul_le_mul_of_nonneg_right hk hY.le)).trans
    (le_of_eq ?_)) hc
  field_simp; ring

theorem card_le_of_kavg {a : GR → ℝ} (ha : Cc a) (ha0 : ∀ x, 0 ≤ a x) {Q : Type} [Group Q]
    [Fintype Q] {pr : GZ →* Q} (hpr : Function.Surjective pr) (Ev : Set Q) {X : ℝ} (hX : 16 ≤ X)
    {M c Y : ℝ} (hM : ∀ y, a y ≠ 0 → lat.per a y ≤ M) (hc : 0 < c) (hY : 0 < Y)
    (S : Finset GZ) (hS : ∀ γ ∈ S, pr γ ∈ Ev ∧ c / Y ≤ kavg a X (lat.ι γ)) :
    (S.card : ℝ) ≤ ((∫ x, a x ∂haar) ^ 2 / ((lat.I fun _ ↦ 1) * c) *
      (Nat.card Ev / Fintype.card Q) +
      2 * Fintype.card Q * M * (∫ x, a x ∂haar) / c / mX X) * Y := by
  classical
  obtain ⟨T, hT⟩ := Lat.exists_suppX ha X
  have h := Lat.sum_kavg ha hX hpr Ev (T := S ∪ T) fun i hi j hj γ hγ ↦
    hT i hi j hj γ fun h ↦ hγ (mem_union_right _ h)
  have h1 := Lat.sip_psec_le (pr := pr) ha ha0 (ind_nonneg {1}) (ind_le _) hM
  have h2 := Lat.sip_psec_le (pr := pr) ha ha0 (ind_nonneg Ev) (ind_le _) hM
  refine cnt_arith lat.vol_pos (by exact_mod_cast Fintype.card_pos) hc hY ?_
    (h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity))))
  calc (S.card : ℝ) * (c / Y) = ∑ _γ ∈ S, c / Y := by simp
    _ ≤ ∑ γ ∈ S, ind Ev (pr γ) * kavg a X (lat.ι γ) := sum_le_sum fun γ hγ ↦ by
        rw [ind_mem (hS γ hγ).1, one_mul]; exact (hS γ hγ).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_left fun γ _ _ ↦
        mul_nonneg (ind_nonneg _ _) (kavg_nonneg ha0 _ _)

/-- Overlap bound for the translated bump. -/
theorem per_bmp_le {r t : ℝ} (hr : 0 ≤ r) (ht : 1 ≤ t) {p₁ p₂ : GR} (h1 : Bnd t (mt p₁))
    (h2 : Bnd t (mt p₂)) {y : GR} (hy : bmp (plat r) p₁ p₂ y ≠ 0) :
    lat.per (bmp (plat r) p₁ p₂) y ≤ 2 * (13 * (6 * (r + 2) + 1) ^ 3) ^ 9 * t ^ 54 := by
  set N := ⌈6 * (r + 2) * t ^ 2⌉₊
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have hN : (N : ℝ) ≤ (6 * (r + 2) + 1) * t ^ 2 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have := per_le_of_bnd (N := N) (cc_bmp p₁ p₂ (cc_plat r))
    (fun x ↦ by unfold bmp; linarith [plat_le r (p₁⁻¹ * x), plat_le r (p₂ * x)])
    (fun x hx ↦ (bnd_bmp p₁ p₂ ht (fun x hx ↦ bnd_of_nrm (r := r + 1)
      (tent_supp fun h0 ↦ hx (by simp [plat, h0]))) h1 h2 hx).mono
      ((le_of_eq (by ring)).trans (Nat.le_ceil _))) hy
  refine this.trans ?_
  have h3 : 1 ≤ ((6 * (r + 2) + 1) * t ^ 2) ^ 3 := one_le_pow₀ (by nlinarith)
  have h4 : (N : ℝ) ^ 3 ≤ ((6 * (r + 2) + 1) * t ^ 2) ^ 3 := by gcongr
  calc _ ≤ 2 * (13 * ((6 * (r + 2) + 1) * t ^ 2) ^ 3) ^ 9 := by gcongr; linarith
    _ = _ := by ring

end

end CubicKernel.Core.BB
