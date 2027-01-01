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
public import DegreeSixKernel.LayerExclusion.Ar.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # A norm preimage close to `1` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.Ar

noncomputable section
open NumberField IsDedekindDomain WithZero DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ob

/-! Work in coordinates of `L[√r]`. For `α = a + b√r` and `s = 1 + c√r` put `u = s + α s̄` and
take `α ū / u = 1 + (N α - 1) s ū / N u`. -/

section Alg
variable {K : Type*} [Field K] (r a b c : K)

/-- The norm of `s + α s̄`. -/
def qM : K := (1 + (a ^ 2 - r * b ^ 2) + 2 * a) + (-4 * r * b) * c +
  (-r * (1 + (a ^ 2 - r * b ^ 2) - 2 * a)) * c ^ 2

/-- Real part of `s ū`. -/
def qP : K := (1 - r * c ^ 2) + a * (1 + r * c ^ 2) - 2 * r * c * b

/-- Imaginary part of `s ū`. -/
def qQ : K := 2 * c * a - (1 + r * c ^ 2) * b

theorem q_id (h : qM r a b c ≠ 0) :
    a ^ 2 - r * b ^ 2 = (1 + (a ^ 2 - r * b ^ 2 - 1) * (qP r a b c / qM r a b c)) ^ 2 -
      r * ((a ^ 2 - r * b ^ 2 - 1) * (qQ r a b c / qM r a b c)) ^ 2 := by
  have e : (qM r a b c + (a ^ 2 - r * b ^ 2 - 1) * qP r a b c) ^ 2 -
      r * ((a ^ 2 - r * b ^ 2 - 1) * qQ r a b c) ^ 2 = (a ^ 2 - r * b ^ 2) * qM r a b c ^ 2 := by
    unfold qM qP qQ; ring
  generalize qM r a b c = M at h e
  generalize qP r a b c = P at e
  generalize qQ r a b c = Q at e
  generalize a ^ 2 - r * b ^ 2 = N at e ⊢
  field_simp
  linear_combination -e

theorem q_comb1 : 32 * r * a = 8 * r * qM r a b 0 +
    4 * (qM r a b 1 + qM r a b (-1) - 2 * qM r a b 0) := by unfold qM; ring

theorem q_comb2 : 32 * r * b = 4 * (qM r a b (-1) - qM r a b 1) := by unfold qM; ring

theorem q_comb3 : 16 * r * (1 + (a ^ 2 - r * b ^ 2)) = 8 * r * qM r a b 0 -
    4 * (qM r a b 1 + qM r a b (-1) - 2 * qM r a b 0) := by unfold qM; ring

end Alg

section Val
variable {K : Type} [Field K] [NumberField K] (v : Pl K) (G : ℤᵐ⁰)

/-- The elements of valuation at most `G`. -/
structure Bd (x : K) : Prop where
  le : vl v x ≤ G

variable {v G}
variable {x y : K}

theorem Bd.add (hx : Bd v G x) (hy : Bd v G y) : Bd v G (x + y) := ⟨Valuation.map_add_le _ hx.le hy.le⟩
theorem Bd.sub (hx : Bd v G x) (hy : Bd v G y) : Bd v G (x - y) := ⟨Valuation.map_sub_le _ hx.le hy.le⟩
theorem Bd.neg (hx : Bd v G x) : Bd v G (-x) := ⟨by rw [Valuation.map_neg]; exact hx.le⟩
theorem Bd.mulL (hx : vl v x ≤ 1) (hy : Bd v G y) : Bd v G (x * y) :=
  ⟨by rw [map_mul]; exact (mul_le_of_le_one_left' hx).trans hy.le⟩
theorem Bd.mulR (hx : Bd v G x) (hy : vl v y ≤ 1) : Bd v G (x * y) :=
  ⟨by rw [map_mul]; exact (mul_le_of_le_one_right' hy).trans hx.le⟩
theorem Bd.of_eq (hx : Bd v G x) (e : y = x) : Bd v G y := e ▸ hx

theorem le_add (hx : vl v x ≤ 1) (hy : vl v y ≤ 1) : vl v (x + y) ≤ 1 := (Bd.add ⟨hx⟩ ⟨hy⟩).le
theorem le_sub (hx : vl v x ≤ 1) (hy : vl v y ≤ 1) : vl v (x - y) ≤ 1 := (Bd.sub ⟨hx⟩ ⟨hy⟩).le
theorem le_mul (hx : vl v x ≤ 1) (hy : vl v y ≤ 1) : vl v (x * y) ≤ 1 := (Bd.mulR ⟨hx⟩ hy).le
theorem le_sq (hx : vl v x ≤ 1) : vl v (x ^ 2) ≤ 1 := by rw [pow_two]; exact le_mul hx hx
theorem le_one' : vl v (1 : K) ≤ 1 := by simp

/-- One of `0, 1, -1` makes `N u` large compared with `32 r`, `32 r a`, `32 r b`. -/
theorem exists_cand {r a b : K} (hr : vl v r ≤ 1) (hN : vl v (a ^ 2 - r * b ^ 2 - 1) < vl v 2) :
    ∃ c : K, vl v c ≤ 1 ∧ Bd v (vl v (qM r a b c)) (32 * r) ∧
      Bd v (vl v (qM r a b c)) (32 * r * a) ∧ Bd v (vl v (qM r a b c)) (32 * r * b) := by
  obtain ⟨c, hc, h0, h1, h2⟩ : ∃ c : K, vl v c ≤ 1 ∧ Bd v (vl v (qM r a b c)) (qM r a b 0) ∧
      Bd v (vl v (qM r a b c)) (qM r a b 1) ∧ Bd v (vl v (qM r a b c)) (qM r a b (-1)) := by
    have hc1 : vl v (-1 : K) ≤ 1 := by simp
    rcases le_total (vl v (qM r a b 0)) (vl v (qM r a b 1)) with h | h
    · rcases le_total (vl v (qM r a b 1)) (vl v (qM r a b (-1))) with h' | h'
      · exact ⟨-1, hc1, ⟨h.trans h'⟩, ⟨h'⟩, ⟨le_rfl⟩⟩
      · exact ⟨1, le_one', ⟨h⟩, ⟨le_rfl⟩, ⟨h'⟩⟩
    · rcases le_total (vl v (qM r a b 0)) (vl v (qM r a b (-1))) with h' | h'
      · exact ⟨-1, hc1, ⟨h'⟩, ⟨h.trans h'⟩, ⟨le_rfl⟩⟩
      · exact ⟨0, by simp, ⟨le_rfl⟩, ⟨h⟩, ⟨h'⟩⟩
  have hD := (h1.add h2).sub (h0.mulL (vl_ofNat_le v 2))
  have hD4 := hD.mulL (vl_ofNat_le v 4)
  have hA := h0.mulL (le_mul (vl_ofNat_le v 8) hr)
  refine ⟨c, hc, ?_, (hA.add hD4).of_eq (q_comb1 r a b),
    ((h2.sub h1).mulL (vl_ofNat_le v 4)).of_eq (q_comb2 r a b)⟩
  have h3 := (hA.sub hD4).of_eq (q_comb3 r a b)
  have e : vl v (1 + (a ^ 2 - r * b ^ 2)) = vl v 2 := by
    rw [show 1 + (a ^ 2 - r * b ^ 2) = 2 + (a ^ 2 - r * b ^ 2 - 1) by ring]
    exact Valuation.map_add_eq_of_lt_left _ hN
  refine ⟨?_⟩
  have := h3.le
  rw [map_mul, e, ← map_mul] at this
  rwa [show 32 * r = 16 * r * 2 by ring]

theorem bd_qP {r a b c : K} (hr : vl v r ≤ 1) (hc : vl v c ≤ 1) (h0 : Bd v G (32 * r))
    (h1 : Bd v G (32 * r * a)) (h2 : Bd v G (32 * r * b)) : Bd v G (32 * r * qP r a b c) :=
  (((h0.mulR (le_sub le_one' (le_mul hr (le_sq hc)))).add
    (h1.mulR (le_add le_one' (le_mul hr (le_sq hc))))).sub
    (h2.mulL (le_mul (le_mul (vl_ofNat_le v 2) hr) hc))).of_eq (by unfold qP; ring)

theorem bd_qQ {r a b c : K} (hr : vl v r ≤ 1) (hc : vl v c ≤ 1)
    (h1 : Bd v G (32 * r * a)) (h2 : Bd v G (32 * r * b)) : Bd v G (32 * r * qQ r a b c) :=
  ((h1.mulL (le_mul (vl_ofNat_le v 2) hc)).sub
    (h2.mulL (le_add le_one' (le_mul hr (le_sq hc))))).of_eq (by unfold qQ; ring)

/-- Nearby parameters give the same size of `N u`. -/
theorem vl_qM_eq {r a b c c' : K} (hr : vl v r ≤ 1) (hc : vl v c ≤ 1)
    (h0 : Bd v (vl v (qM r a b c)) (32 * r)) (h1 : Bd v (vl v (qM r a b c)) (32 * r * a))
    (h2 : Bd v (vl v (qM r a b c)) (32 * r * b)) (hN : vl v (a ^ 2 - r * b ^ 2) ≤ 1)
    (hE : 32 * r ≠ 0) (hd : vl v (c' - c) < vl v (32 * r)) (hE1 : vl v (32 * r) ≤ 1) :
    vl v c' ≤ 1 ∧ vl v (qM r a b c') = vl v (qM r a b c) := by
  have hc' : vl v c' ≤ 1 := by
    simpa using le_add (hd.le.trans hE1) hc
  refine ⟨hc', Valuation.map_eq_of_sub_lt _ ?_⟩
  set G := vl v (qM r a b c)
  have hB : Bd v G (32 * r * (-4 * r * b)) :=
    (h2.mulL (le_mul (vl_ofNat_le v 4) hr)).neg.of_eq (by ring)
  have hC : Bd v G (32 * r * (-r * (1 + (a ^ 2 - r * b ^ 2) - 2 * a))) :=
    (((h0.mulR (le_add le_one' hN)).sub (h1.mulL (vl_ofNat_le v 2))).mulL hr).neg.of_eq
      (by ring)
  have hS := (hB.add (hC.mulR (le_add hc' hc))).le
  have hG : G ≠ 0 := fun h ↦ vl_ne_zero v hE (le_zero_iff.1 (h ▸ h0.le))
  set T := -4 * r * b + -r * (1 + (a ^ 2 - r * b ^ 2) - 2 * a) * (c' + c) with hT
  have e : qM r a b c' - qM r a b c = (c' - c) * T := by rw [hT]; unfold qM; ring
  rw [show 32 * r * (-4 * r * b) + 32 * r * (-r * (1 + (a ^ 2 - r * b ^ 2) - 2 * a)) * (c' + c) =
    32 * r * T by rw [hT]; ring, map_mul] at hS
  rw [e, map_mul]
  by_cases hT0 : T = 0
  · rw [hT0, map_zero, mul_zero]; exact zero_lt_iff.2 hG
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hd (zero_lt_iff.2 (vl_ne_zero v hT0))) hS

theorem vl_div_le {e z M d : K} (he : e ≠ 0) (hM : M ≠ 0) (h : Bd v (vl v M) (e * z)) :
    vl v (d * (z / M)) ≤ vl v d * vl v e⁻¹ := by
  rw [show d * (z / M) = d * e⁻¹ * (e * z / M) by field_simp, map_mul, map_mul]
  refine mul_le_of_le_one_right' ?_
  rw [map_div₀]; exact div_le_one_of_le₀ h.le zero_le

end Val

theorem exists_adj (S : Md) (r : ℤ) (hr : r < 0) : ∃ b : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L = 3 →
    ∀ (k : ℕ) (d : L), Nr S.m (k + b) d → IsN (r : L) d →
    ∃ x y : L, d = x ^ 2 - r * y ^ 2 ∧ Nr2 S.m k x y := by
  classical
  obtain ⟨b₀, hb₀⟩ := exists_deepen2 S
  obtain ⟨j, hj⟩ := exists_sm_mul S.hm ((32 * r : ℚ)⁻¹)
  refine ⟨b₀, fun L _ _ _ k d hd ⟨a, b, hab⟩ ↦ ?_⟩
  obtain ⟨q, hq0, hq, hN⟩ := hb₀ L k d hd (k + j + 1)
  have hj' : Sm S.m 0 ((S.m : L) ^ j * (32 * r : L)⁻¹) := by
    have := (sm_algebraMap_iff (L := L)).2 hj
    simpa using this
  have hE : (32 * r : L) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.2 hr.ne)
  have hN' : (a * q) ^ 2 - r * (b * q) ^ 2 = d * q ^ 2 := by rw [hab]; ring
  rw [← hN'] at hN
  set A := a * q
  set B := b * q
  have hsm : ∀ z : L, (∀ v : Pl L, Abv S.m v →
      vl v z ≤ vl v (A ^ 2 - r * B ^ 2 - 1) * vl v (32 * r : L)⁻¹) → Sm S.m (k + 1) z :=
    fun z hz v hv ↦ (hz v hv).trans (by
      rw [← map_mul]
      exact Sm.mul_bd S.hm (k := k + 1) (Sm.mono hN (by omega)) hj' v hv)
  have hlt : ∀ v : Pl L, Abv S.m v → vl v (A ^ 2 - r * B ^ 2 - 1) < vl v (32 * r) := fun v hv ↦ by
    have h1 := hsm ((A ^ 2 - r * B ^ 2 - 1) * (32 * r : L)⁻¹) (fun v _ ↦ (map_mul _ _ _).le) v hv
    have h2 := h1.trans_lt (pow_lt_one' hv (Nat.succ_ne_zero k))
    rwa [map_mul, map_inv₀, ← div_eq_mul_inv, div_lt_one₀ (zero_lt_iff.2 (vl_ne_zero v hE))] at h2
  have hE1 : ∀ v : Pl L, vl v (32 * r : L) ≤ 1 := fun v ↦
    le_mul (vl_ofNat_le v 32) (vl_intCast_le v r)
  have h2le : ∀ v : Pl L, vl v (32 * r : L) ≤ vl v 2 := fun v ↦ by
    rw [show (32 * r : L) = 2 * (16 * r) by ring, map_mul]
    exact mul_le_of_le_one_right' (le_mul (vl_ofNat_le v 16) (vl_intCast_le v r))
  have hloc : ∀ v : Pl L, ∃ c : L, Abv S.m v → vl v c ≤ 1 ∧
      Bd v (vl v (qM (r : L) A B c)) (32 * r) ∧ Bd v (vl v (qM (r : L) A B c)) (32 * r * A) ∧
      Bd v (vl v (qM (r : L) A B c)) (32 * r * B) := fun v ↦ by
    by_cases hv : Abv S.m v
    · obtain ⟨c, hc⟩ := exists_cand (vl_intCast_le v r) ((hlt v hv).trans_le (h2le v))
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hv⟩
  choose c hc using hloc
  obtain ⟨c', -, hc'⟩ := exists_approx (abvSet L S.m) c (fun v ↦ vl v (32 * r : L))
    fun v _ ↦ vl_ne_zero v hE
  have key : ∀ v : Pl L, Abv S.m v → qM (r : L) A B c' ≠ 0 ∧
      Bd v (vl v (qM (r : L) A B c')) (32 * r * qP (r : L) A B c') ∧
      Bd v (vl v (qM (r : L) A B c')) (32 * r * qQ (r : L) A B c') := fun v hv ↦ by
    obtain ⟨h3, h0, h1, h2⟩ := hc v hv
    obtain ⟨h4, h5⟩ := vl_qM_eq (vl_intCast_le v r) h3 h0 h1 h2 (hN.sm.le_one hv) hE
      (hc' v ((mem_abvSet S.hm).2 hv)) (hE1 v)
    rw [h5]
    refine ⟨fun h ↦ vl_ne_zero v hE (le_zero_iff.1 ?_), bd_qP (vl_intCast_le v r) h4 h0 h1 h2,
      bd_qQ (vl_intCast_le v r) h4 h1 h2⟩
    rw [h, map_zero] at h5; exact h5 ▸ h0.le
  obtain ⟨v₀, hv₀⟩ := S.ex (K := L)
  have hid := q_id (r : L) A B c' (key v₀ hv₀).1
  have hx : Nr S.m (k + 1) (1 + (A ^ 2 - r * B ^ 2 - 1) * (qP (r : L) A B c' / qM (r : L) A B c')) := by
    rw [Nr, add_sub_cancel_left]
    exact hsm _ fun v hv ↦ vl_div_le hE (key v hv).1 (key v hv).2.1
  have hy : Sm S.m (k + 1) ((A ^ 2 - r * B ^ 2 - 1) * (qQ (r : L) A B c' / qM (r : L) A B c')) :=
    hsm _ fun v hv ↦ vl_div_le hE (key v hv).1 (key v hv).2.2
  refine ⟨_, _, ?_, (hx.div hq (Nat.succ_ne_zero k)).mono (Nat.le_succ k),
    (hy.mul_right (sm_inv_of_unit fun v hv ↦ hq.unit (Nat.succ_ne_zero k) hv)).mono
      (Nat.le_succ k)⟩
  rw [div_eq_mul_inv]
  generalize (1 + (A ^ 2 - r * B ^ 2 - 1) * (qP (r : L) A B c' / qM (r : L) A B c')) = X at hid ⊢
  generalize ((A ^ 2 - r * B ^ 2 - 1) * (qQ (r : L) A B c' / qM (r : L) A B c')) = Y at hid ⊢
  rw [hN'] at hid
  field_simp
  linear_combination hid

end

end LayerExclusion.Ar
end
