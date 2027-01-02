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

public import SuperApproximation.Shared.Definitions

/-!
# Gowers' mixing lemma

`nsq_avg_of_quasirandom`: if every nonzero right-invariant space of mean zero functions has
dimension at least `m`, then `m ‖a * f‖² ≤ |G| ‖a‖² ‖f‖²` for `f` of mean zero.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset Module

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section
variable {G : Type*} [Fintype G] [Group G]

/-- Functions of mean zero. -/
def meanZero (G : Type*) [Fintype G] : Submodule ℝ (G → ℝ) where
  carrier := {f | ∑ x, f x = 0}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, sum_add_distrib] at *
    rw [hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← mul_sum] at *
    rw [hf, mul_zero]

theorem mem_meanZero {f : G → ℝ} : f ∈ meanZero G ↔ ∑ x, f x = 0 := Iff.rfl

theorem ip_corr (a f : G → ℝ) : ip (avg (avg (flp a) a) f) f = nsq (avg a f) := by
  rw [avg_assoc, ← ip_self, ip_comm (avg a f), ip_avg, ip_avg, ← sum_inv']
  refine sum_congr rfl fun s _ => ?_
  simp only [flp, inv_inv]
  congr 1
  rw [← sum_mul_left' s⁻¹]
  exact sum_congr rfl fun x _ => by rw [mul_inv_cancel_left, mul_comm]

variable [DecidableEq G]

/-- The operator norm of convolution in a quasirandom group. -/
theorem nsq_avg_of_quasirandom {m : ℝ} (hm : 0 < m) (H : Shared.Quasirandom G m)
    (a : G → ℝ) {f : G → ℝ} (hf : ∑ x, f x = 0) :
    m * nsq (avg a f) ≤ Fintype.card G * nsq a * nsq f := by
  by_cases hne : meanZero G = ⊥
  · have : f = 0 := (Submodule.mem_bot ℝ).1 (hne ▸ mem_meanZero.2 hf)
    subst this; simp [avg_zero, nsq]
  obtain ⟨f₀, hfV, l, hf1, hfl, hb⟩ := exists_max_eigen (isSymm_corr a) (V := meanZero G)
    (fun g hg => by rw [mem_meanZero, sum_avg, mem_meanZero.1 hg, mul_zero]) hne
  have hl0 : 0 ≤ l := by
    have := nsq_nonneg (avg a f₀)
    rwa [← ip_corr, hfl, show ip (l • f₀) f₀ = l * ip f₀ f₀ from ip_smul_left _ _ _, ip_self,
      hf1, mul_one] at this
  let E : Submodule ℝ (G → ℝ) :=
    meanZero G ⊓ LinearMap.ker (avgL (avg (flp a) a) - l • LinearMap.id)
  have hE : ∀ g, g ∈ E ↔ g ∈ meanZero G ∧ avg (avg (flp a) a) g = l • g := fun g => by
    simp [E, sub_eq_zero]
  have hfE : f₀ ∈ E := (hE f₀).2 ⟨hfV, hfl⟩
  have hEne : E ≠ ⊥ := fun h => by
    rw [h, Submodule.mem_bot] at hfE; subst hfE; simp [nsq] at hf1
  have hdim := H E hEne (fun g hg => ((hE g).1 hg).1) fun g hg s => by
    rw [hE] at hg ⊢
    refine ⟨(sum_mul_right' s g).trans hg.1, ?_⟩
    change avg _ (rtr s g) = l • rtr s g
    rw [avg_rtr, hg.2]; rfl
  obtain ⟨e, heE, he⟩ := exists_orthonormal E
  have h1 := sum_nsq_avg_le he a
  have h2 : ∀ i, nsq (avg a (e i)) = l := fun i => by
    rw [← ip_corr, ((hE _).1 (heE i)).2,
      show ip (l • e i) (e i) = l * ip (e i) (e i) from ip_smul_left _ _ _, he]
    simp
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h3 : m * l ≤ Fintype.card G * nsq a := (mul_le_mul_of_nonneg_right hdim hl0).trans h1
  have h4 := hb f hf
  rw [ip_corr] at h4
  calc m * nsq (avg a f) ≤ m * (l * nsq f) := mul_le_mul_of_nonneg_left h4 hm.le
    _ = m * l * nsq f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (nsq_nonneg f)

theorem nsq_center_le (A : Finset G) :
    nsq (fun x => chi A x - #A / Fintype.card G) ≤ #A := by
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have e : ∀ x, (chi A x - #A / Fintype.card G) ^ 2 =
      chi A x ^ 2 - 2 * (#A / Fintype.card G) * chi A x + (#A / Fintype.card G) ^ 2 :=
    fun x => by ring
  unfold nsq
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_chi, sum_const, card_univ,
    nsmul_eq_mul]
  rw [show ∑ x, chi A x ^ 2 = #A from nsq_chi A]
  have : (Fintype.card G : ℝ) * (#A / Fintype.card G) ^ 2 = #A / Fintype.card G * #A := by
    field_simp
  have : 0 ≤ (#A : ℝ) / Fintype.card G * #A := by positivity
  linarith

theorem sum_center (A : Finset G) : ∑ x, (chi A x - #A / Fintype.card G) = 0 := by
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  rw [sum_sub_distrib, sum_chi, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne',
    sub_self]

theorem avg_const_right (a : G → ℝ) (c : ℝ) : avg a (fun _ => c) = fun _ => (∑ s, a s) * c :=
  funext (avg_const a c)

theorem avg_const_left' (c : ℝ) (a : G → ℝ) : avg (fun _ => c) a = fun _ => c * ∑ s, a s :=
  funext (avg_const_left c a)

/-- Gowers' lemma for finsets. -/
theorem exists_triple {m : ℝ} (hm : 0 < m) (H : Shared.Quasirandom G m) (X Y Z : Finset G)
    (h : 8 * (Fintype.card G : ℝ) ^ 3 ≤ m * #X * #Y * #Z) (g : G) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, x * y * z = g := by
  by_contra hno
  set N : ℝ := (Fintype.card G : ℝ) with hNdef
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set c : G → ℝ := fun y => chi Z (y⁻¹ * g) with hc
  have hc1 : ∑ y, c y = #Z := by
    rw [← sum_chi Z]
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight g)) _ _ fun _ => rfl
  have hc2 : nsq c = #Z := by
    rw [← nsq_chi Z]
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight g)) _ _ fun _ => rfl
  have h0 : ip (avg (chi X) (chi Y)) c = 0 := by
    refine sum_eq_zero fun w _ => ?_
    rw [avg, sum_mul]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ X
    · by_cases hy : x⁻¹ * w ∈ Y
      · by_cases hz : w⁻¹ * g ∈ Z
        · exact absurd ⟨x, hx, _, hy, _, hz, by group⟩ hno
        · simp [hc, chi_of_notMem hz]
      · simp [chi_of_notMem hy]
    · simp [chi_of_notMem hx]
  set a : G → ℝ := fun x => chi X x - #X / N with ha
  set b : G → ℝ := fun x => chi Y x - #Y / N with hb
  have hdec : avg a b = fun w => avg (chi X) (chi Y) w - #X * #Y / N := by
    rw [ha, avg_sub_left, hb, avg_sub, avg_sub, avg_const_right, avg_const_left',
      avg_const_right, sum_chi, sum_chi]
    funext w
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← hNdef]; field_simp; ring
  have hip : ip (avg a b) c = -(#X * #Y / N * #Z) := by
    rw [hdec, ip_sub_left, h0, ip, ← mul_sum, hc1, zero_sub]
  have h1 := ip_sq_le (avg a b) c
  rw [hip, hc2, neg_sq] at h1
  have h2 := nsq_avg_of_quasirandom hm H a (sum_center Y)
  have h3 : nsq a * nsq b ≤ #X * #Y :=
    mul_le_mul (nsq_center_le X) (nsq_center_le Y) (nsq_nonneg _) (Nat.cast_nonneg _)
  set P : ℝ := #X * #Y * #Z with hP
  have hP8 : 8 * N ^ 3 ≤ m * P := by rw [hP]; linarith
  have hP0 : 0 < P := by
    by_contra hP0
    have := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.1 hP0)
    have : 0 < N ^ 3 := by positivity
    linarith
  have h4 : m * (P / N) ^ 2 ≤ N * P := by
    rw [show P / N = #X * #Y / N * #Z by rw [hP]; ring]
    calc _ ≤ m * (nsq (avg a b) * #Z) := mul_le_mul_of_nonneg_left h1 hm.le
      _ = m * nsq (avg a b) * #Z := by ring
      _ ≤ N * nsq a * nsq b * #Z := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = N * (nsq a * nsq b) * #Z := by ring
      _ ≤ N * (#X * #Y) * #Z := by gcongr
      _ = _ := by rw [hP]; ring
  have h5 : m * P * P ≤ N ^ 3 * P := by
    have : m * (P / N) ^ 2 * N ^ 2 ≤ N * P * N ^ 2 :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    rw [show m * (P / N) ^ 2 * N ^ 2 = m * P * P by field_simp] at this
    linarith
  have h6 := le_of_mul_le_mul_right h5 hP0
  have : 0 < N ^ 3 := by positivity
  linarith

end

/-- Gowers' mixing lemma. -/
theorem gowers : Shared.GowersC := by
  intro G _ _ m hm H X Y Z h g
  classical
  simp only [Set.ncard_eq_toFinset_card'] at h
  simpa using exists_triple hm H X.toFinset Y.toFinset Z.toFinset h g

end

end Expansion
