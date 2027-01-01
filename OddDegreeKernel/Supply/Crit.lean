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

public import OddDegreeKernel.Inputs

/-! # The mass criterion -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sup

noncomputable section

open Finset Real Filter Inputs

section Mass

variable {Γ : Type} {μ : Γ →₀ ℝ}

theorem mass_nonneg (hμ : ∀ g, 0 ≤ μ g) (A : Set Γ) : 0 ≤ mass μ A :=
  sum_nonneg fun g _ => by split_ifs; exacts [hμ g, le_rfl]

theorem mass_mono (hμ : ∀ g, 0 ≤ μ g) {A B : Set Γ} (h : A ⊆ B) : mass μ A ≤ mass μ B :=
  sum_le_sum fun g _ => by
    by_cases hg : g ∈ A
    · simp [hg, h hg]
    · simp only [hg, ↓reduceIte]; split_ifs; exacts [hμ g, le_rfl]

/-- Masses of pairwise disjoint subsets add up to at most the mass of the ambient set. -/
theorem sum_mass_le {ι : Type} (hμ : ∀ g, 0 ≤ μ g) (S : Finset ι) (A : ι → Set Γ) {B : Set Γ}
    (hsub : ∀ i ∈ S, A i ⊆ B)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, ∀ g, g ∈ A i → g ∈ A j → i = j) :
    ∑ i ∈ S, mass μ (A i) ≤ mass μ B := by
  classical
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  by_cases h : ∃ i ∈ S, g ∈ A i
  · obtain ⟨i, hi, hg⟩ := h
    rw [sum_eq_single_of_mem i hi fun j hj hji => by
      simp [show g ∉ A j from fun h => hji (hdisj j hj i hi g h hg)]]
    simp [hg, hsub i hi hg]
  · push Not at h
    rw [sum_eq_zero fun i hi => by simp [h i hi]]
    split_ifs; exacts [hμ g, le_rfl]

end Mass

/-- `K T^k < c exp T` for large `T`. -/
theorem eventually_pow_lt_exp (K : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, K * T ^ k < c * exp T := by
  filter_upwards [(tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul K |>.eventually_lt_const
    (show K * 0 < c by simpa using hc)] with T hT
  rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos T)] at hT
  exact hT

/-- The criterion: an equidistributing measure giving the sets `good v` total mass
`≫ (log X)^(-k)` yields `NoCover`. -/
theorem noCover_of_mass {Γ ι : Type} [Group Γ] {s : Finset ι} (hs : s.Nonempty)
    {good : ι → Set Γ} {μ : ℝ → Γ →₀ ℝ} (hμ : ∀ X g, 0 ≤ μ X g) (heq : Equidistributes μ)
    {c : ℝ} {k : ℕ} (hc : 0 < c)
    (hmass : ∀ᶠ X in atTop, c / log X ^ k ≤ ∑ v ∈ s, mass (μ X) (good v)) :
    NoCover s good := by
  intro C₅ hC₅
  obtain ⟨C₃, c₃, a, hC₃, hc₃, heq⟩ := heq
  set n : ℕ := ⌈C₅⌉₊ with hn
  set K : ℝ := (a + 1) / c₃ with hK
  have hK0 : 0 < K := by positivity
  have hm : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have htend : Tendsto (fun T : ℝ => exp (K * T ^ (n + 1))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_pow_atTop n.succ_ne_zero).const_mul_atTop hK0)
  filter_upwards [htend.eventually (heq.and hmass), eventually_ge_atTop (1 : ℝ),
    eventually_pow_lt_exp (s.card * (1 + C₃) * K ^ k) ((n + 1) * k) hc] with T ⟨hE, hM⟩ hT hlt
  rw [log_exp] at hM
  have hT0 : 0 < T := by linarith
  obtain ⟨v, hv, hmax⟩ := exists_max_image s (fun v => mass (μ (exp (K * T ^ (n + 1)))) (good v)) hs
  refine ⟨v, hv, fun Q _ _ pr hpr Inv hQ hInv hsub => ?_⟩
  have h1 := hE Q pr hpr Inv
  have h2 := mass_mono (hμ (exp (K * T ^ (n + 1)))) hsub
  have h3 : ∑ w ∈ s, mass (μ (exp (K * T ^ (n + 1)))) (good w) ≤
      s.card * mass (μ (exp (K * T ^ (n + 1)))) (good v) := by
    simpa using sum_le_card_nsmul s _ _ hmax
  have hQ0 : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos
  have h4 : (Nat.card Inv : ℝ) / Nat.card Q ≤ exp (-T) := by rwa [div_le_iff₀ hQ0]
  have hTn : T ^ C₅ ≤ T ^ n := by
    rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hT (Nat.le_ceil C₅)
  have h5 : (Nat.card Q : ℝ) ^ a * exp (K * T ^ (n + 1)) ^ (-c₃) ≤ exp (-T) := by
    rw [← exp_log hQ0, ← exp_nat_mul, ← exp_mul, ← exp_add, exp_le_exp]
    have e1 : K * T ^ (n + 1) * -c₃ = -((a + 1) * (T ^ n * T)) := by
      rw [hK, pow_succ]; field_simp
    have e2 : T ^ n ≤ T ^ n * T := le_mul_of_one_le_right (by positivity) hT
    have e3 : T ≤ T ^ n * T := le_mul_of_one_le_left hT0.le (one_le_pow₀ hT)
    have e4 : (a : ℝ) * log (Nat.card Q) ≤ a * (T ^ n * T) :=
      mul_le_mul_of_nonneg_left (hQ.trans (hTn.trans e2)) (by positivity)
    rw [e1]; linarith
  have h6 : mass (μ (exp (K * T ^ (n + 1)))) (good v) ≤ (1 + C₃) * exp (-T) := by
    have := mul_le_mul_of_nonneg_left h5 hC₃.le
    rw [mul_assoc] at h1
    linarith
  have h7 : c / (K * T ^ (n + 1)) ^ k ≤ s.card * ((1 + C₃) * exp (-T)) :=
    hM.trans (h3.trans (mul_le_mul_of_nonneg_left h6 hm.le))
  rw [div_le_iff₀ (by positivity), exp_neg] at h7
  have h8 : c * exp T ≤ s.card * (1 + C₃) * K ^ k * T ^ ((n + 1) * k) := by
    calc c * exp T ≤ _ * exp T := mul_le_mul_of_nonneg_right h7 (exp_pos T).le
      _ = s.card * (1 + C₃) * K ^ k * T ^ ((n + 1) * k) * ((exp T)⁻¹ * exp T) := by
        rw [mul_pow, ← pow_mul]; ring
      _ = _ := by rw [inv_mul_cancel₀ (exp_pos T).ne', mul_one]
  linarith
/-! ## Conjugacy classes -/

/-- The conjugacy class of `g`. -/
def cls {Γ : Type} [Group Γ] (g : Γ) : Set Γ := {h | ∃ k : Γ, k * g * k⁻¹ = h}

section Abstract

variable {Γ ι κ : Type} [Group Γ] {μ : Γ →₀ ℝ}

theorem cls_meet {g g' h : Γ} (h1 : h ∈ cls g) (h2 : h ∈ cls g') :
    ∃ k : Γ, k * g * k⁻¹ = g' := by
  obtain ⟨k, rfl⟩ := h1
  obtain ⟨k', e⟩ := h2
  refine ⟨k'⁻¹ * k, ?_⟩
  rw [show k'⁻¹ * k * g * (k'⁻¹ * k)⁻¹ = k'⁻¹ * (k * g * k⁻¹) * k' by group, ← e]; group

theorem mass_union_le (hμ : ∀ g, 0 ≤ μ g) (s : Finset κ) (A : κ → Set Γ) :
    mass μ {h | ∃ v ∈ s, h ∈ A v} ≤ ∑ v ∈ s, mass μ (A v) := by
  classical
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  by_cases h : ∃ v ∈ s, g ∈ A v
  · have h' : g ∈ {h | ∃ v ∈ s, h ∈ A v} := h
    obtain ⟨v, hv, hg⟩ := h
    rw [ite_eq_left h']
    refine le_trans ?_ (single_le_sum (f := fun v => if g ∈ A v then μ g else 0)
      (fun w _ => by split_ifs; exacts [hμ g, le_rfl]) hv)
    simp [hg]
  · rw [ite_eq_right (show g ∉ {h | ∃ v ∈ s, h ∈ A v} from h)]
    exact sum_nonneg fun w _ => by split_ifs; exacts [hμ g, le_rfl]

theorem sum_cls_le (hμ : ∀ g, 0 ≤ μ g) (F : Finset ι) (T : ι → Finset Γ) (s : Finset κ)
    (A : κ → Set Γ) (hconj : ∀ v ∈ s, ∀ t ∈ A v, ∀ k : Γ, k * t * k⁻¹ ∈ A v)
    (hmem : ∀ i ∈ F, ∀ t ∈ T i, ∃ v ∈ s, t ∈ A v)
    (hdisj : ∀ i ∈ F, ∀ t ∈ T i, ∀ j ∈ F, ∀ t' ∈ T j, ∀ k : Γ, k * t * k⁻¹ = t' → i = j ∧ t = t') :
    ∑ i ∈ F, ∑ t ∈ T i, mass μ (cls t) ≤ ∑ v ∈ s, mass μ (A v) := by
  have h1 : ∀ i ∈ F, ∑ t ∈ T i, mass μ (cls t) ≤ mass μ {h | ∃ t ∈ T i, h ∈ cls t} :=
    fun i hi => sum_mass_le hμ (T i) cls (fun t ht h hh => ⟨t, ht, hh⟩) fun t ht t' ht' h a b =>
      let ⟨k, e⟩ := cls_meet a b; (hdisj i hi t ht i hi t' ht' k e).2
  refine (sum_le_sum h1).trans ((sum_mass_le hμ F (fun i => {h | ∃ t ∈ T i, h ∈ cls t})
    (B := {h | ∃ v ∈ s, h ∈ A v}) ?_ ?_).trans (mass_union_le hμ s A))
  · rintro i hi _ ⟨t, ht, k, rfl⟩
    obtain ⟨v, hv, h⟩ := hmem i hi t ht
    exact ⟨v, hv, hconj v hv t h k⟩
  · rintro i hi j hj h ⟨t, ht, a⟩ ⟨t', ht', b⟩
    obtain ⟨k, e⟩ := cls_meet a b
    exact (hdisj i hi t ht j hj t' ht' k e).1

end Abstract

end

end LayerPart.Sup
