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

public import CriticalFPP.Exploration

/-!
# The two-variable potential

The potential `psi z a b = z b^(1-z) + (1-z) a b^(-z)` satisfies the criterion of the layered
exploration up to a slack that is quadratic in the probability that an edge is closed.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real
open Classical

noncomputable section

/-- The two-variable potential. -/
def psi (z a b : ℝ) : ℝ := z * b ^ (1 - z) + (1 - z) * a * b ^ (-z)

lemma pw_eq (z : ℝ) {b : ℝ} (hb : 0 < b) : b ^ (1 - z) = b * b ^ (-z) := by
  rw [sub_eq_add_neg, add_comm, rpow_add_one hb.ne', mul_comm]

lemma psi_self (z : ℝ) {b : ℝ} (hb : 0 < b) : psi z b b = b ^ (1 - z) := by
  unfold psi; rw [pw_eq z hb]; ring

lemma psi_zero (z b : ℝ) : psi z 0 b = z * b ^ (1 - z) := by simp [psi]

lemma psi_ge {z a b : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    min 1 z * b ^ (1 - z) ≤ psi z a b := by
  unfold psi; rw [pw_eq z hb]
  have hw : 0 < b ^ (-z) := rpow_pos_of_pos hb _
  rw [mul_assoc]
  have : min 1 z * b ≤ z * b + (1 - z) * a := by
    rcases le_total 1 z with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this hw.le]

lemma psi_nonneg {z a b : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    0 ≤ psi z a b :=
  le_trans (mul_nonneg (le_min zero_le_one hz.le) (rpow_nonneg hb.le _)) (psi_ge hz ha hab hb)

lemma psi_aff (z r a1 a0 b : ℝ) :
    psi z (r * a1 + (1 - r) * a0) b = r * psi z a1 b + (1 - r) * psi z a0 b := by
  unfold psi; ring

lemma psi_deriv (z a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (psi z a) (z * (1 - z) * y ^ (-z - 1) * (y - a)) y := by
  have h1 := ((hasDerivAt_id' y).rpow_const (p := 1 - z) (Or.inl hy.ne')).const_mul z
  have h2 := ((hasDerivAt_id' y).rpow_const (p := -z) (Or.inl hy.ne')).const_mul ((1 - z) * a)
  convert h1.add h2 using 1
  · rfl
  · rw [show 1 - z - 1 = -z - 1 + 1 by ring, rpow_add_one hy.ne']; ring

/-- Sign: `1` above `z = 1`, `-1` below. -/
def sgn (z : ℝ) : ℝ := if 1 < z then 1 else -1

lemma sgn_mul (z : ℝ) : sgn z * (z - 1) = |z - 1| := by
  unfold sgn; split_ifs with h
  · rw [abs_of_pos (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)]; ring

lemma sgn_pw {z b b' : ℝ} (hb : 0 < b) (h : b ≤ b') :
    sgn z * b' ^ (1 - z) ≤ sgn z * b ^ (1 - z) := by
  have hb' := hb.trans_le h
  unfold sgn; split_ifs with hz
  · have := rpow_le_rpow hb.le h (show 0 ≤ z - 1 by linarith)
    rw [show 1 - z = -(z - 1) by ring, rpow_neg hb.le, rpow_neg hb'.le, one_mul, one_mul]
    exact inv_anti₀ (rpow_pos_of_pos hb _) this
  · have := rpow_le_rpow hb.le h (show 0 ≤ 1 - z by linarith)
    linarith

/-- Drift constant. -/
def dlt (z r : ℝ) : ℝ := (1 + z) ^ 2 * ((1 - r) ^ 2 / r)

lemma drift {z r a1 a0 b b1 : ℝ} (hz : 0 < z) (hr : 0 < r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a0)
    (ha1 : 0 ≤ a1) (hb : 0 < b) (hb1 : b ≤ b1) (hab : r * a1 + (1 - r) * a0 ≤ b)
    (hrb : r * b1 ≤ b) :
    sgn z * (r * psi z a1 b1 + (1 - r) * psi z a0 b) ≤
      sgn z * psi z (r * a1 + (1 - r) * a0) b + dlt z r * psi z (r * a1 + (1 - r) * a0) b := by
  have hq : 0 ≤ 1 - r := by linarith
  have ha : 0 ≤ r * a1 + (1 - r) * a0 := by positivity
  have hmin : 0 < min 1 z := lt_min one_pos hz
  have hge := psi_ge hz ha hab hb
  have hd : 0 ≤ dlt z r := by unfold dlt; positivity
  have hnn := psi_nonneg hz ha hab hb
  rw [psi_aff]
  rw [psi_aff] at hge hnn
  rcases hb1.eq_or_lt with rfl | hlt
  · nlinarith [mul_nonneg hd hnn]
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := exists_hasDerivAt_eq_slope (psi z a1)
    (fun y => z * (1 - z) * y ^ (-z - 1) * (y - a1)) hlt
    (fun y hy => (psi_deriv z a1 (hb.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => psi_deriv z a1 (hb.trans hy.1))
  have hy0 := hb.trans hy1
  rw [eq_div_iff (sub_pos.2 hlt).ne'] at hy
  -- bounds
  set t := (1 - r) / r * b with ht
  have htr : r * t = (1 - r) * b := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have hA : a1 - y ≤ t := by
    refine le_of_mul_le_mul_left ?_ hr
    rw [htr]; nlinarith [mul_nonneg hq ha0]
  have hB : b1 - b ≤ t := by
    refine le_of_mul_le_mul_left ?_ hr
    rw [htr]; nlinarith
  have hW : y ^ (-z - 1) ≤ b ^ (1 - z) / b ^ 2 := by
    rw [show b ^ (1 - z) / b ^ 2 = b ^ (-z - 1) by
      rw [show -z - 1 = (1 - z) - 2 by ring, rpow_sub hb (1 - z) 2, rpow_two]]
    rw [show -z - 1 = -(z + 1) by ring, rpow_neg hb.le, rpow_neg hy0.le]
    exact inv_anti₀ (rpow_pos_of_pos hb _) (rpow_le_rpow hb.le hy1.le (by linarith))
  have hW0 : 0 ≤ y ^ (-z - 1) := rpow_nonneg hy0.le _
  have hK : |z - 1| * z ≤ (1 + z) ^ 2 * min 1 z := by
    rcases le_total 1 z with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]; nlinarith
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hz.le
  have hdiff : sgn z * (r * psi z a1 b1 + (1 - r) * psi z a0 b) -
      sgn z * (r * psi z a1 b + (1 - r) * psi z a0 b) =
      |z - 1| * z * (y ^ (-z - 1) * ((a1 - y) * (r * (b1 - b)))) := by
    rw [← sgn_mul]; linear_combination (-(sgn z) * r) * hy
  have hrb' : 0 ≤ r * (b1 - b) := mul_nonneg hr.le (by linarith)
  have h1 : (a1 - y) * (r * (b1 - b)) ≤ t * ((1 - r) * b) := by
    rw [← htr]
    exact mul_le_mul hA (mul_le_mul_of_nonneg_left hB hr.le) hrb' ht0
  have h2 : y ^ (-z - 1) * ((a1 - y) * (r * (b1 - b))) ≤
      b ^ (1 - z) * ((1 - r) ^ 2 / r) := by
    calc _ ≤ y ^ (-z - 1) * (t * ((1 - r) * b)) := mul_le_mul_of_nonneg_left h1 hW0
      _ ≤ b ^ (1 - z) / b ^ 2 * (t * ((1 - r) * b)) :=
        mul_le_mul_of_nonneg_right hW (by positivity)
      _ = _ := by rw [ht]; field_simp
  have h3 : |z - 1| * z * (y ^ (-z - 1) * ((a1 - y) * (r * (b1 - b)))) ≤
      dlt z r * (r * psi z a1 b + (1 - r) * psi z a0 b) := by
    have hP : 0 ≤ b ^ (1 - z) := rpow_nonneg hb.le _
    calc _ ≤ |z - 1| * z * (b ^ (1 - z) * ((1 - r) ^ 2 / r)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (1 + z) ^ 2 * min 1 z * (b ^ (1 - z) * ((1 - r) ^ 2 / r)) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = dlt z r * (min 1 z * b ^ (1 - z)) := by unfold dlt; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hge hd
  linarith

/-- Signed slack factor. -/
def fac (z σ : ℝ) : ℝ := sgn z * exp (sgn z * σ)

lemma fac_mono (z : ℝ) {σ σ' : ℝ} (h : σ' ≤ σ) : fac z σ' ≤ fac z σ := by
  unfold fac sgn; split_ifs
  · simpa using h
  · simpa using h

lemma fac_step (z : ℝ) {σ σ' δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (h : σ' + 2 * δ ≤ σ) :
    fac z σ' + δ * exp (sgn z * σ') ≤ fac z σ := by
  unfold fac sgn; split_ifs
  · simp only [one_mul]
    calc exp σ' + δ * exp σ' = (δ + 1) * exp σ' := by ring
      _ ≤ exp (2 * δ) * exp σ' := by
        gcongr; linarith [add_one_le_exp (2 * δ)]
      _ = exp (σ' + 2 * δ) := by rw [← exp_add, add_comm]
      _ ≤ exp σ := exp_le_exp.2 h
  · simp only [neg_mul, one_mul]
    have h1 : exp (-(2 * δ)) ≤ 1 - δ := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
      refine le_trans ?_ (add_one_le_exp _)
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    have h2 : exp (-σ) ≤ exp (-(2 * δ)) * exp (-σ') := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 (exp_pos (-σ')).le]

lemma fac_combine (z : ℝ) {σ' δ X D : ℝ} (hD : sgn z * D ≤ sgn z * X + δ * X) :
    fac z σ' * D ≤ (fac z σ' + δ * exp (sgn z * σ')) * X := by
  unfold fac
  nlinarith [mul_le_mul_of_nonneg_left hD (exp_pos (sgn z * σ')).le]

lemma fac_one (z : ℝ) {σ : ℝ} (h : 0 ≤ σ) : sgn z ≤ fac z σ := by
  simpa [fac] using fac_mono z h

lemma fac_le (z : ℝ) {σ : ℝ} {u v : ℝ} (h : sgn z * u ≤ sgn z * v) : fac z σ * u ≤ fac z σ * v := by
  unfold fac
  nlinarith [mul_le_mul_of_nonneg_left h (exp_pos (sgn z * σ)).le]

def genPot {E : Type*} (z : ℝ) (hz : 0 < z) (r : E → ℝ) (hr : ∀ e, 0 < r e ∧ r e ≤ 1)
    (hd : ∀ e, dlt z (r e) ≤ 1 / 2) : Pot r where
  z := z
  φ k := sgn z * z ^ k
  hφ k := by ring
  η e := 2 * dlt z (r e)
  ηnn e := by have := (hr e).1; unfold dlt; positivity
  Good q a b σ := q ≤ fac z σ * psi z a b
  one σ h := by simpa [psi_self z one_pos] using fac_one z h
  exh m b b' σ σ' hb hbb _ _ hσ h := by
    rw [psi_self z (hb.trans_le hbb)] at h
    rw [psi_zero]
    have hP : 0 ≤ b ^ (1 - z) := rpow_nonneg hb.le _
    calc z * m ≤ z * (fac z σ' * b' ^ (1 - z)) := mul_le_mul_of_nonneg_left h hz.le
      _ ≤ z * (fac z σ' * b ^ (1 - z)) := mul_le_mul_of_nonneg_left (fac_le z (sgn_pw hb hbb)) hz.le
      _ ≤ z * (fac z σ * b ^ (1 - z)) := by gcongr; exact fac_mono z hσ
      _ = _ := by ring
  step e q1 q0 a1 a0 b b1 c σ σ1 σ0 ha0 ha0b ha1 hab1 hb hb1 _ hab hc hbc _ h1 _ h0 g1 g0 := by
    obtain ⟨hr0, hr1⟩ := hr e
    have hq : 0 ≤ 1 - r e := by linarith
    have hδ : 0 ≤ dlt z (r e) := by unfold dlt; positivity
    have n1 := psi_nonneg hz ha1 hab1 (hb.trans_le hb1)
    have n0 := psi_nonneg hz ha0 ha0b hb
    have n := psi_nonneg hz (by positivity) hab hb
    have g1' := g1.trans (mul_le_mul_of_nonneg_right (fac_mono z (le_sub_iff_add_le.2 h1)) n1)
    have g0' := g0.trans (mul_le_mul_of_nonneg_right (fac_mono z (le_sub_iff_add_le.2 h0)) n0)
    have hD := drift hz hr0 hr1 ha0 ha1 hb hb1 hab (by rw [hbc]; nlinarith [mul_nonneg hq hc])
    calc _ ≤ r e * (fac z (σ - 2 * dlt z (r e)) * psi z a1 b1) +
          (1 - r e) * (fac z (σ - 2 * dlt z (r e)) * psi z a0 b) :=
          add_le_add (mul_le_mul_of_nonneg_left g1' hr0.le) (mul_le_mul_of_nonneg_left g0' hq)
      _ = fac z (σ - 2 * dlt z (r e)) * (r e * psi z a1 b1 + (1 - r e) * psi z a0 b) := by ring
      _ ≤ _ := fac_combine z hD
      _ ≤ _ := mul_le_mul_of_nonneg_right (fac_step z hδ (hd e) (by linarith)) n

/-- Total slack. -/
def tot {E : Type*} [Fintype E] (z : ℝ) (r : E → ℝ) : ℝ := ∑ e, 2 * dlt z (r e)

lemma gen_bound {V E : Type*} [Fintype E] {G : Multigraph V E} {S A : Set V} {z : ℝ} (hz : 0 < z)
    {r : E → ℝ} (hr : ∀ e, 0 < r e ∧ r e ≤ 1) (hd : ∀ e, dlt z (r e) ≤ 1 / 2)
    (h : Conn G A S) (hg : 0 < pa G A r S ∅) :
    sgn z * ex r (fun ω => z ^ T G A ω S) ≤ fac z (tot z r) * pa G A r S ∅ ^ (1 - z) := by
  obtain ⟨σ, _, hσ, hG⟩ := core hr (genPot z hz r hr hd) h hg
  change ex r (fun ω => sgn z * z ^ T G A ω S) ≤ fac z σ * psi z _ _ at hG
  rw [ex_mul_left, psi_self z hg] at hG
  exact hG.trans (mul_le_mul_of_nonneg_right (fac_mono z hσ) (rpow_nonneg hg.le _))

end
end CriticalFPP.Proof

