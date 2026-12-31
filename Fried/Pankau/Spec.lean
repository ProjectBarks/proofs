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

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option linter.all false

namespace Fried.Pankau

open Finset Matrix Filter Topology

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

/-- The matrix acting by `c i` on `u i` and by `c0` on the complement. -/
noncomputable def specMat (u : I → W → ℝ) (c0 : ℝ) (c : I → ℝ) : Matrix W W ℝ :=
  Matrix.of fun a b => (if a = b then c0 else 0) + ∑ i, (c i - c0) * u i a * u i b

def Ortho (u : I → W → ℝ) : Prop := ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0

lemma specMat_mulVec {u : I → W → ℝ} (hu : Ortho u) (c0 : ℝ) (c : I → ℝ) (o : I) (a : W) :
    ∑ b, specMat u c0 c a b * u o b = c o * u o a := by
  simp only [specMat, of_apply, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, if_true, sum_mul]
  rw [sum_comm]
  have : ∀ i, ∑ b, (c i - c0) * u i a * u i b * u o b = (c i - c0) * u i a * (u i ⬝ᵥ u o) := by
    intro i; rw [dotProduct, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp only [this, hu _ o, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  ring

/-! ### Reflection -/

def refl {K : Type*} [Field K] (w : W → K) : Matrix W W K :=
  Matrix.of fun a b => (if a = b then 1 else 0) - 2 / (w ⬝ᵥ w) * w a * w b

lemma refl_mulVec {K : Type*} [Field K] (w x : W → K) :
    refl w *ᵥ x = x - (2 / (w ⬝ᵥ w) * (w ⬝ᵥ x)) • w := by
  ext a
  simp only [mulVec, refl, of_apply, dotProduct, sub_mul, sum_sub_distrib, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
    sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma refl_dot {K : Type*} [Field K] (w x y : W → K) : (refl w *ᵥ x) ⬝ᵥ (refl w *ᵥ y) = x ⬝ᵥ y := by
  rw [refl_mulVec, refl_mulVec]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x w]
  by_cases h : w ⬝ᵥ w = 0
  · simp [h]
  · field_simp; ring

lemma refl_conj (w : W → ℝ) (u : I → W → ℝ) (c0 : ℝ) (c : I → ℝ) :
    refl w * specMat u c0 c * refl w = specMat (fun i => refl w *ᵥ u i) c0 c := by
  have dec : ∀ u : I → W → ℝ, specMat u c0 c = c0 • (1 : Matrix W W ℝ) +
      ∑ i, (c i - c0) • vecMulVec (u i) (u i) := by
    intro u; ext a b
    simp [specMat, Matrix.sum_apply, Matrix.one_apply, vecMulVec_apply, mul_assoc]
  have hT : (refl w)ᵀ = refl w := by
    ext a b; simp only [refl, transpose_apply, of_apply, eq_comm (a := b)]; ring
  have hsq : refl w * refl w = 1 := by
    ext a b
    have := refl_dot w (Pi.single a 1) (Pi.single b 1)
    rw [mulVec_single_one, mulVec_single_one] at this
    rw [Matrix.mul_apply]
    have e : ∑ j, refl w a j * refl w j b = (refl w).col a ⬝ᵥ (refl w).col b := by
      refine sum_congr rfl fun j _ => ?_
      rw [col_apply, col_apply, ← transpose_apply (refl w) j a, hT]
    rw [e, this]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [dec, dec, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hsq, mul_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hT]

lemma refl_self {v t : W → ℝ} (hv : v ⬝ᵥ v = 1) (ht : t ⬝ᵥ t = 1) (hvt : v ⬝ᵥ t ≤ 0) :
    refl (v - t) *ᵥ v = t ∧ (v - t) ⬝ᵥ (v - t) ≠ 0 := by
  have e1 : (v - t) ⬝ᵥ (v - t) = 2 * (1 - v ⬝ᵥ t) := by
    simp only [sub_dotProduct, dotProduct_sub, hv, ht, dotProduct_comm t v]; ring
  have e2 : (v - t) ⬝ᵥ v = 1 - v ⬝ᵥ t := by
    rw [sub_dotProduct, hv, dotProduct_comm t v]
  have hne : 1 - v ⬝ᵥ t ≠ 0 := by linarith
  rw [refl_mulVec, e1, e2]
  refine ⟨?_, by positivity⟩
  rw [show 2 / (2 * (1 - v ⬝ᵥ t)) * (1 - v ⬝ᵥ t) = 1 by field_simp, one_smul, sub_sub_cancel]

/-- A rational reflection making a unit vector have entries all of one sign. -/
lemma exists_refl {v : W → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ w : W → ℚ, ∀ a b, 0 < (refl (fun a => (w a : ℝ)) *ᵥ v) a *
      (refl (fun a => (w a : ℝ)) *ᵥ v) b := by
  have hne : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [dotProduct] at hv
  let N : ℝ := Fintype.card W
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  let s := (Real.sqrt N)⁻¹
  have hs : 0 < s := by positivity
  have hss : N * (s * s) = 1 := by
    simp only [s]; rw [← mul_inv, Real.mul_self_sqrt hN.le, mul_inv_cancel₀ hN.ne']
  obtain ⟨e, he, hvt⟩ : ∃ e : ℝ, e * e = s * s ∧ v ⬝ᵥ (fun _ => e) ≤ 0 := by
    by_cases h : v ⬝ᵥ (fun _ => s) ≤ 0
    · exact ⟨s, rfl, h⟩
    · refine ⟨-s, by ring, ?_⟩
      have : v ⬝ᵥ (fun _ => -s) = -(v ⬝ᵥ fun _ => s) := by simp [dotProduct]
      rw [this]; linarith
  let t : W → ℝ := fun _ => e
  have ht : t ⬝ᵥ t = 1 := by
    simp only [t, dotProduct, he, sum_const, card_univ, nsmul_eq_mul]; exact hss
  obtain ⟨hr, hw0⟩ := refl_self hv ht hvt
  let F : (W → ℝ) → W → ℝ := fun w => v - (2 / (w ⬝ᵥ w) * (w ⬝ᵥ v)) • w
  have hcont : ContinuousAt F (v - t) := by
    have c1 : Continuous fun w : W → ℝ => w ⬝ᵥ w := by unfold dotProduct; fun_prop
    have c2 : Continuous fun w : W → ℝ => w ⬝ᵥ v := by unfold dotProduct; fun_prop
    exact continuousAt_const.sub (((continuousAt_const.div c1.continuousAt hw0).mul
      c2.continuousAt).smul continuousAt_id)
  have hev : ∀ᶠ w in 𝓝 (v - t), ∀ a b, 0 < F w a * F w b := by
    simp only [eventually_all]
    intro a b
    have g : ContinuousAt (fun w => F w a * F w b) (v - t) :=
      ((continuous_apply a).continuousAt.comp hcont).mul ((continuous_apply b).continuousAt.comp hcont)
    refine g.eventually (lt_mem_nhds ?_)
    simp only [F, ← refl_mulVec, hr, t, he]; positivity
  have hd : DenseRange (fun (w : W → ℚ) a => (w a : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨w, hw⟩ := hd.mem_nhds hev
  exact ⟨w, by rw [refl_mulVec]; exact hw⟩

/-! ### Positivity for large exponents -/

lemma eventually_pos_specMat (u : I → W → ℝ) (o : I) (ho : ∀ a b, 0 < u o a * u o b)
    (c0 : ℕ → ℝ) (c : I → ℕ → ℝ) {μ ρ : ℝ} (hρ : 1 ≤ ρ) (hμ : ρ < μ)
    (hc0 : ∀ k, |c0 k| ≤ 2) (hco : ∀ k, μ ^ k ≤ c o k) (hc : ∀ i, i ≠ o → ∀ k, |c i k| ≤ 2 * ρ ^ k) :
    ∀ᶠ k in atTop, ∀ a b, 2 ≤ specMat u (c0 k) (fun i => c i k) a b := by
  simp only [eventually_all]
  intro a b
  set p := u o a * u o b with hp
  have hp0 : 0 < p := ho a b
  set B : ℝ := 4 + 2 * p + ∑ i, 4 * |u i a * u i b| with hB
  have hρ0 : 0 < ρ := by linarith
  have hq : 1 < μ / ρ := (one_lt_div hρ0).2 hμ
  have := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop (B / p)
  filter_upwards [this] with k hk
  have hk' : B * ρ ^ k ≤ μ ^ k * p := by
    rw [div_pow, div_le_div_iff₀ hp0 (by positivity)] at hk; linarith
  have h1 : 1 ≤ ρ ^ k := one_le_pow₀ hρ
  have hck := abs_le.1 (hc0 k)
  have hterm : ∀ i, -(4 * |u i a * u i b| * ρ ^ k) + (if i = o then (c o k - c0 k) * p else 0) ≤
      (c i k - c0 k) * u i a * u i b := by
    intro i
    rw [mul_assoc]
    by_cases hi : i = o
    · subst hi
      rw [if_pos rfl, ← hp]
      have : 0 ≤ 4 * |p| * ρ ^ k := by positivity
      linarith
    · rw [if_neg hi, add_zero]
      have hb : |c i k - c0 k| ≤ 4 * ρ ^ k := (abs_sub _ _).trans (by linarith [hc i hi k, hc0 k])
      have : |(c i k - c0 k) * (u i a * u i b)| ≤ 4 * ρ ^ k * |u i a * u i b| := by
        rw [abs_mul]; gcongr
      linarith [neg_abs_le ((c i k - c0 k) * (u i a * u i b))]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hterm i
  rw [sum_add_distrib, sum_neg_distrib, ← sum_mul] at hsum
  simp only [sum_ite_eq', mem_univ, if_true] at hsum
  have hd : -2 ≤ (if a = b then c0 k else 0) := by split_ifs <;> linarith
  simp only [specMat, of_apply]
  have hB0 : 0 ≤ ∑ i, 4 * |u i a * u i b| := by positivity
  have : μ ^ k * p - 2 * p ≤ (c o k - c0 k) * p := by nlinarith [hco k]
  rw [hB] at hk'
  nlinarith

end Fried.Pankau
