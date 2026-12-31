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

public import Fried.Contracts
public import Fried.Yazdi.Bound
public import Fried.Yazdi.Roots

/-! The algebra of Corollary D: bi-Perron numbers of degree six, without conjugates on the
unit circle, of arbitrarily large Perron–Frobenius degree. The numbers come from Yazdi's
family (arXiv:1711.06885, Corollary 1.3) with parameters divisible by 5. -/

@[expose] public section

namespace Fried.Yazdi

open Polynomial Complex

lemma not_isSquare_of_dvd {a b c : ℤ} (ha : 5 ∣ a) (hb : 5 ∣ b) (hc : 5 ∣ c) :
    ¬ IsSquare (cub a b c 2 * cub a b c (-2)) := by
  rintro ⟨k, hk⟩
  have e : ∀ {x : ℤ}, 5 ∣ x → (x : ZMod 5) = 0 := fun h =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 h
  have h := congrArg (fun x : ℤ => (x : ZMod 5)) hk
  simp only [cub, Int.cast_id] at h
  push_cast [e ha, e hb, e hc] at h
  have key : ∀ t : ZMod 5, ((2 - 0) * ((2 - 0) ^ 2 + 0 ^ 2) - 1) *
      ((-2 - 0) * ((-2 - 0) ^ 2 + 0 ^ 2) - 1) ≠ t * t := by decide
  exact key _ h

/-- The roots of the sextic other than `α` and `1/α` lie strictly inside the annulus and off
the unit circle. -/
lemma classify {a b c : ℤ} (P : Params a b c) (R : Roots a b c) {α : ℝ} (hα : 1 < α)
    (hαw : α + α⁻¹ = R.w) {z : ℂ} (hz : sext a b c z = 0) :
    z = α ∨ z = ((α⁻¹ : ℝ) : ℂ) ∨ (α⁻¹ < ‖z‖ ∧ ‖z‖ < α ∧ ‖z‖ ≠ 1) := by
  have hz0 := ne_zero_of_sext hz
  have h0 : 0 < α := by linarith
  have hi1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  rcases R.cases (cub_of_sext hz) with e | ⟨hre, him⟩
  · rw [← hαw] at e
    have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have : (z - α) * (z - (α : ℂ)⁻¹) = 0 := by
      push_cast at e
      field_simp at e ⊢
      linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (Or.inl (by push_cast; exact sub_eq_zero.1 h))
  right; right
  have h2 : 2 < ‖z + z⁻¹‖ := by
    have := re_le_norm (z + z⁻¹); linarith [R.hu1, P.ha]
  have h3 : ‖z + z⁻¹‖ < α + α⁻¹ - 2 := by
    rw [hαw]
    have hsq : ‖z + z⁻¹‖ ^ 2 = R.u ^ 2 + R.v ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, hre]
      rcases him with h | h <;> rw [h] <;> ring
    have : 0 < R.w - 2 := by linarith [R.hw1, P.ha, P.hd]
    exact lt_of_pow_lt_pow_left₀ 2 this.le (hsq ▸ R.hnorm)
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  rcases le_total 1 ‖z‖ with hle | hle
  · obtain ⟨x, y⟩ := outer_bound hle h2 h3 hi1
    exact ⟨by linarith, y, x.ne'⟩
  · have hle' : 1 ≤ ‖z⁻¹‖ := by rw [norm_inv]; exact (one_le_inv₀ hp).2 hle
    rw [add_comm] at h2 h3
    obtain ⟨x, y⟩ := outer_bound (θ := z⁻¹) hle' (by rwa [inv_inv]) (by rwa [inv_inv]) hi1
    rw [norm_inv] at x y
    exact ⟨(inv_lt_comm₀ hp h0).1 y, by linarith, ((one_lt_inv₀ hp).1 x).ne⟩

lemma good_of_conj {α : ℝ} (hα : 1 < α) (hi : IsIntegral ℤ α) (hii : IsIntegral ℤ α⁻¹)
    (hc : ∀ z, IsConj α z → z = α ∨ z = ((α⁻¹ : ℝ) : ℂ) ∨ (α⁻¹ < ‖z‖ ∧ ‖z‖ < α ∧ ‖z‖ ≠ 1)) :
    IsBiPerron α ∧ OffCircle α ∧ mu α = α := by
  have h0 : 0 < α := by linarith
  have hi0 : 0 < α⁻¹ := inv_pos.2 h0
  have hi1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  refine ⟨⟨hα, hi, hii, fun z hz hne => ?_⟩, fun z hz => ?_, ?_⟩
  · rcases hc z hz with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h.1, h.2.1⟩)
  · rcases hc _ hz with rfl | rfl | h
    · rw [norm_real, Real.norm_of_nonneg h0.le]; exact hα.ne'
    · rw [norm_real, Real.norm_of_nonneg hi0.le]; exact hi1.ne
    · exact h.2.2
  · have hn : ¬ IsConj α ((-α⁻¹ : ℝ) : ℂ) := by
      intro hz
      rcases hc _ hz with h | h | h
      · have := ofReal_injective h; linarith
      · have := ofReal_injective h; linarith
      · rw [ofReal_neg, norm_neg, norm_real, Real.norm_of_nonneg hi0.le] at h
        exact lt_irrefl _ h.1
    unfold mu
    rw [ite_eq_right hn]

/-- The conclusion of the contract for one admissible choice of parameters. -/
lemma of_params {a b c : ℤ} (P : Params a b c) (h5 : 5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c) {N : ℕ}
    {η : ℝ} (hη0 : 0 < η) (hηN : 4 * η * N < 3)
    (hη : (c : ℝ) - a + 3 ≤ η * (b - 1)) :
    ∃ α : ℝ, IsBiPerron α ∧ OffCircle α ∧ mu α = α ∧ degree α = 6 ∧ PFDegreeGt α N := by
  obtain ⟨R⟩ := nonempty_roots P
  have := P.ha; have := P.hb; have := P.hd; have := R.hw1; have := R.hw2
  have := R.hu1; have := R.hv
  obtain ⟨α, hα, hαw⟩ := exists_real_outer (w := R.w) (by linarith)
  have h0 : 0 < α := by linarith
  have hi0 : 0 < α⁻¹ := inv_pos.2 h0
  have hroot : cub a b c R.w = 0 := by
    have : cub a b c (R.w : ℂ) = 0 := by rw [R.fac]; simp
    have e : ((cub a b c R.w : ℝ) : ℂ) = cub a b c (R.w : ℂ) := by simp [cub]
    exact_mod_cast e.trans this
  have hs : sext a b c α = 0 := sext_of_cub h0.ne' (hαw ▸ hroot)
  have hsi : sext a b c α⁻¹ = 0 := sext_of_cub hi0.ne' (by rwa [inv_inv, add_comm, hαw])
  have hmin := minpoly_sext hs (R.no_int_root P) (not_isSquare_of_dvd h5.1 h5.2.1 h5.2.2)
  have hconj : ∀ z : ℂ, IsConj α z ↔ sext a b c z = 0 := fun z => by
    rw [IsConj, hmin, aeval_map_algebraMap, aeval_sextP]
  obtain ⟨g1, g2, g3⟩ := good_of_conj hα (isIntegral_of_sext hs) (isIntegral_of_sext hsi)
    fun z hz => classify P R hα hαw ((hconj z).1 hz)
  refine ⟨α, g1, g2, g3, ?_, fun n hn hM => ?_⟩
  · rw [degree, hmin, (sextP_monic a b c).1.natDegree_map, (sextP_monic a b c).2]
  obtain ⟨z, hz1, hzy⟩ := exists_outer ⟨R.u, R.v⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hzc : IsConj α z := (hconj z).2 (sext_of_cub hz0 (hzy ▸ R.cub_upper))
  have hinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz1
  have hre : z.re + (z⁻¹).re = R.u := congrArg re hzy
  have him : z.im + (z⁻¹).im = R.v := congrArg im hzy
  have b1 := (abs_le.1 ((abs_re_le_norm z⁻¹).trans hinv)).2
  have b2 := (abs_le.1 ((abs_im_le_norm z⁻¹).trans hinv)).2
  have hbd := pf_bound h0 g1.2.1.tower_top hzc (by linarith) hη0
    ((mul_le_mul_of_nonneg_left (show (b : ℝ) - 1 ≤ z.im by linarith) hη0.le).trans' (by
      linarith)) hM
  have : (n : ℝ) ≤ N := by exact_mod_cast hn
  nlinarith

/-- The family of parameters: `a = 100 m^3`, `b = 100 m^2`, `c = a + 100 m`. -/
lemma family (m : ℤ) (hm : 10 ≤ m) :
    Params (100 * m ^ 3) (100 * m ^ 2) (100 * m ^ 3 + 100 * m) := by
  have h : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) * 10 ≤ m ^ 2 := by nlinarith
  have h3 : (m : ℝ) ^ 2 * 10 ≤ m ^ 3 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast
  · linarith
  · linarith
  · linarith
  · have : (m : ℝ) ^ 3 * 10 ≤ m ^ 4 := by nlinarith
    nlinarith

theorem yazdi : Fried.Contract.Yazdi := by
  intro N
  set m : ℤ := 10 * (N + 1) with hm
  have hm10 : 10 ≤ m := by omega
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmr : (m : ℝ) = 10 * (N + 1) := by rw [hm]; push_cast; ring
  refine of_params (family m hm10) ⟨⟨20 * m ^ 3, by ring⟩, ⟨20 * m ^ 2, by ring⟩,
    ⟨20 * m ^ 3 + 20 * m, by ring⟩⟩ (η := 1 / (2 * (N + 1))) (by positivity) ?_ ?_
  · rw [mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
  · push_cast
    rw [hmr, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith

end Fried.Yazdi
