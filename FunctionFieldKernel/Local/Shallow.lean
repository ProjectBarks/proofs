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

public import FunctionFieldKernel.Local.Sphere
public import FunctionFieldKernel.Local.Sqrt

/-!
# Shallow elements

An element of `SL₂(O)` with trace `t` is shallow iff `t² - 4` is a unit
square in `O`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace LocalGroup

variable {F : Type} [Field F] [LField F]

/-- The trace. -/
def trc (g : G F) : F := g 0 0 + g 1 1

theorem trc_conj (k g : G F) : trc (k * g * k⁻¹) = trc g := by
  simp only [trc, mul_apply, inv_00, inv_01, inv_10, inv_11]
  linear_combination (g 0 0 + g 1 1) * det_eq k

theorem trc_dg (w : Fˣ) : trc (dg w) = w + (w : F)⁻¹ := by simp [trc]

theorem disc_eq (w : Fˣ) : ((w : F) + (w : F)⁻¹) ^ 2 - 4 = (w - (w : F)⁻¹) ^ 2 := by
  field_simp; ring

theorem Shal.mem_K {g : G F} (h : Shal g) : g ∈ K F := by
  obtain ⟨k, hk, w, hw, -, rfl⟩ := h
  exact mul_mem (mul_mem hk (dg_mem_K hw)) (inv_mem hk)

theorem Shal.disc {g : G F} (h : Shal g) : vl (trc g ^ 2 - 4) = 1 ∧ ∃ z : F, z ^ 2 = trc g ^ 2 - 4 := by
  obtain ⟨k, -, w, hw, h, rfl⟩ := h
  rw [trc_conj, trc_dg, disc_eq]
  exact ⟨unit_pow (unit_sub_inv hw h) 2, _, rfl⟩

/-- A primitive integral vector is the first column of an element of `K`. -/
theorem exists_col {x y : F} (hx : Sm 0 x) (hy : Sm 0 y) (h : ¬ Sm 1 x ∨ ¬ Sm 1 y) :
    ∃ k ∈ K F, k 0 0 = x ∧ k 1 0 = y := by
  by_cases h1 : Sm 1 x
  · have h2 := h.resolve_left (not_not.2 h1)
    have := ne_zero_of_not_sm h2
    exact ⟨mk2 x (-y⁻¹) y 0 (by field_simp; ring),
      mem_K'.2 ⟨hx, (sm_inv h2).neg, hy, Sm.zero _⟩, rfl, rfl⟩
  · have := ne_zero_of_not_sm h1
    exact ⟨mk2 x 0 y x⁻¹ (by field_simp; ring),
      mem_K'.2 ⟨hx, Sm.zero _, hy, sm_inv h1⟩, rfl, rfl⟩

/-- A primitive integral eigenvector. -/
theorem exists_eigvec {g : G F} (hg : g ∈ K F) {w v : F} (hv : Sm 0 v)
    (hwv : w * v = 1) (hδ : vl (w - v) = 1) (ht : trc g = w + v) :
    ∃ x y : F, Sm 0 x ∧ Sm 0 y ∧ (¬ Sm 1 x ∨ ¬ Sm 1 y) ∧
      g 0 0 * x + g 0 1 * y = w * x ∧ g 1 0 * x + g 1 1 * y = w * y := by
  obtain ⟨g0, g1, g2, g3⟩ := mem_K'.1 hg
  have hd := det_eq g
  unfold trc at ht
  by_cases h : Sm 1 (g 0 0 - v)
  · refine ⟨g 0 1, g 1 1 - v, g1, g3.sub hv, Or.inr fun h' => ?_, ?_, ?_⟩
    · apply not_sm_of_unit hδ
      convert h.add h' using 1
      linear_combination -ht
    · linear_combination g 0 1 * ht
    · linear_combination -hd + g 1 1 * ht + hwv
  · refine ⟨g 0 0 - v, g 1 0, g0.sub hv, g2, Or.inl h, ?_, ?_⟩
    · linear_combination -hd + g 0 0 * ht + hwv
    · linear_combination g 1 0 * ht

/-- An element of `K` with trace `w + w⁻¹`, `w² ≢ 1 mod ϖ`, is shallow. -/
theorem shal_of_trc {g : G F} (hg : g ∈ K F) {w : Fˣ} (hw : vl ((w : F)) = 1)
    (h : vl ((w : F) ^ 2 - 1) = 1) (ht : trc g = w + (w : F)⁻¹) : Shal g := by
  have hδ := unit_sub_inv hw h
  have hv : vl ((w : F)⁻¹) = 1 := unit_inv hw
  have hwv : (w : F) * (w : F)⁻¹ = 1 := mul_inv_cancel₀ w.ne_zero
  obtain ⟨x, y, hx, hy, hxy, e1, e2⟩ := exists_eigvec hg
    (sm_of_unit hv) hwv hδ ht
  obtain ⟨k, hk, rfl, rfl⟩ := exists_col hx hy hxy
  set t := k⁻¹ * g * k with htdef
  have htk : t ∈ K F := mul_mem (mul_mem (inv_mem hk) hg) hk
  have t00 : t 0 0 = w := by
    simp only [htdef, mul_apply, inv_00, inv_01]
    linear_combination k 1 1 * e1 - k 0 1 * e2 + (w : F) * det_eq k
  have t10 : t 1 0 = 0 := by
    simp only [htdef, mul_apply, inv_10, inv_11]
    linear_combination -k 1 0 * e1 + k 0 0 * e2
  have t11 : t 1 1 = (w : F)⁻¹ := by
    have := det_eq t
    rw [t00, t10, mul_zero, sub_zero] at this
    exact eq_inv_of_mul_eq_one_right this
  have hδ0 : (w : F) - (w : F)⁻¹ ≠ 0 := ne_zero_of_unit hδ
  set z := -(t 0 1) * ((w : F) - (w : F)⁻¹)⁻¹ with hzdef
  have hz : Sm 0 z := (sm_unit_mul_iff (unit_inv hδ)).2 (mem_K.1 htk 0 1).neg
  have hz' : z * ((w : F) - (w : F)⁻¹) = -(t 0 1) := by
    rw [hzdef, inv_mul_cancel_right₀ hδ0]
  have et : t = un z * dg w * (un z)⁻¹ := by
    apply ext2
    · simp [t00]
    · simp; linear_combination hz'
    · simp [t10]
    · simp [t11]
  refine ⟨k * un z, mul_mem hk (un_mem_cong.2 hz), w, hw, h, ?_⟩
  calc g = k * t * k⁻¹ := by rw [htdef]; group
    _ = _ := by rw [et]; group

theorem shal_iff (h20 : (2 : F) ≠ 0) {g : G F} (hg : g ∈ K F) :
    Shal g ↔ vl (trc g ^ 2 - 4) = 1 ∧ ∃ z : F, z ^ 2 = trc g ^ 2 - 4 := by
  refine ⟨Shal.disc, ?_⟩
  rintro ⟨hn, z, hz⟩
  have hz1 : vl (z) = 1 := unit_of_sq (hz ▸ hn)
  obtain ⟨g0, -, -, g3⟩ := mem_K'.1 hg
  have ht : Sm 0 (trc g) := g0.add g3
  set a := (trc g + z) / 2 with ha
  set c := (trc g - z) / 2 with hc
  have hac : a * c = 1 := by rw [ha, hc]; field_simp; linear_combination -hz
  have hsum : a + c = trc g := by rw [ha, hc]; field_simp; ring
  have hdiff : a - c = z := by rw [ha, hc]; field_simp; ring
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hac
  have hc' : c = a⁻¹ := eq_inv_of_mul_eq_one_right hac
  have unit : ∀ {a c : F}, a * c = 1 → a + c = trc g → Sm 0 a := by
    intro a c hac hsum
    by_contra hna
    have hc1 : Sm 1 c := by
      rw [eq_inv_of_mul_eq_one_right hac]; simpa using sm_inv_of_not hna
    apply hna
    rw [eq_sub_of_add_eq hsum]
    exact ht.sub (hc1.mono zero_le_one)
  have ha1 : vl (a) = 1 := vl_eq_one_of (unit hac hsum) fun h => by
    have := h.mul' (unit (by rw [mul_comm, hac]) (by rw [add_comm, hsum])) (m := 1) (by omega)
    rw [hac] at this; exact not_sm_one_one this
  refine shal_of_trc hg (w := Units.mk0 a ha0) ha1 ?_ ?_
  · change vl (a ^ 2 - 1) = 1
    have : a ^ 2 - 1 = z * a := by rw [← hdiff]; linear_combination hac
    rw [this]; exact unit_mul hz1 ha1
  · change trc g = a + a⁻¹
    rw [← hc', hsum]

theorem sm_disc {g : G F} (hg : g ∈ K F) : Sm 0 (trc g ^ 2 - 4) := by
  obtain ⟨g0, -, -, g3⟩ := mem_K'.1 hg
  have h4 : Sm 0 (4 : F) := by simpa using Sm.natCast (F := F) 4
  have h2 : Sm 0 (trc g ^ 2) := ((g0.add g3).pow 2).mono (by simp)
  exact h2.sub h4

/-- An element of `K` whose trace is `w + w⁻¹` with `w² ≢ 1 mod ϖ` is shallow. -/
theorem shal_iff_root (h20 : (2 : F) ≠ 0) {g : G F} (hg : g ∈ K F) :
    Shal g ↔ ∃ w : F, trc g = w + w⁻¹ ∧ ¬ Sm 1 (w ^ 2 - 1) ∧ w ≠ 0 := by
  constructor
  · rintro ⟨k, -, w, hw, h, rfl⟩
    exact ⟨w, by rw [trc_conj, trc_dg], not_sm_of_unit h, w.ne_zero⟩
  · rintro ⟨w, ht, h, hw⟩
    have hd : trc g ^ 2 - 4 = (w - w⁻¹) ^ 2 := by rw [ht]; field_simp; ring
    have hsm := sm_disc hg
    have hδ : ¬ Sm 1 (w - w⁻¹) := fun H => by
      by_cases hw0 : Sm 0 w
      · apply h
        have : w ^ 2 - 1 = (w - w⁻¹) * w := by field_simp
        rw [this]; exact H.mul' hw0 (by omega)
      · have : Sm 1 w⁻¹ := by simpa using sm_inv_of_not hw0
        exact hw0 (((sm_congr H).2 this).mono zero_le_one)
    refine (shal_iff h20 hg).2 ⟨vl_eq_one_of hsm fun H => hδ ?_, _, hd.symm⟩
    rw [hd] at H
    have h0 : w - w⁻¹ ≠ 0 := ne_zero_of_not_sm hδ
    rw [sm_iff (pow_ne_zero _ h0), ord_pow] at H
    rw [sm_iff h0] at hδ
    push_cast at H; omega

/-- In odd residue characteristic, shallowness is read off the residue of `t² - 4`. -/
theorem shal_iff_red (hp : rc F ≠ 2) {g : G F} (hg : g ∈ K F) :
    Shal g ↔ red (trc g ^ 2 - 4) ≠ 0 ∧ IsSquare (red (trc g ^ 2 - 4)) := by
  rw [shal_iff (two_ne_zero' hp) hg, ← unit_iff_red (sm_disc hg)]
  exact and_congr_right fun h => exists_sqrt_iff hp h

end LocalGroup

end
