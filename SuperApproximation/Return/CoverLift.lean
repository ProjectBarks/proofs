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

public import SuperApproximation.Shared.Lift

/-!
# From exact covers to growth

An exact cover of `K e` modulo `K q'`, where `q'` is an exact divisor of `q`, gives growth
modulo `J q` up to a loss polynomial in `e q / q'`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Shared
open Real (exp log)

noncomputable section

variable {Γ : Type} [Group Γ] {F : Set ℕ} {K J : ℕ → Subgroup Γ} {N N' : ℕ} {Ω : Finset Γ}

/-- Exact covers over `K` give growth over `J` when a cover with loss `L = e q / q'` fills
`Γ ⧸ J q` up to a factor `c L ^ k`. -/
theorem kgrowth_of_cover (hF : KFam F K N) (hJ : KFam F J N') {c k W : ℕ} (hc : 0 < c)
    (H : ∀ q ∈ F, ∀ q' e : ℕ, ExactDvd q' q → e ∣ q' → ∀ Y : Set Γ, CoversIn (K e) (K q') Y →
      ((J q).index : ℝ) * (q' : ℝ) ^ k ≤ c * ((e : ℝ) * q) ^ k * kcard (J q) (ball Y W))
    (hG : CoverGrowth Ω F K) : KGrowth Ω F J := by
  intro τ hτ
  set t := τ / 2 / (k + 1) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨ε, hε, C, N₀, hG⟩ := hG t ht0
  obtain ⟨N₁, hN₁⟩ := exists_le_mul_log (log c) (half_pos hτ)
  refine ⟨ε, hε, W * C + C, max N₀ N₁, fun q hq hN A hA => ?_⟩
  have hq0 := hF.pos q hq
  obtain ⟨q', e, h1, h2, h3, h4⟩ := hG q hq (le_of_max_le_left hN) A
    (hA.mono hq0 le_rfl (Nat.le_add_left _ _))
  have hq' := hF.mem_of_dvd hq h1.1
  have hq'0 : (0 : ℝ) < q' := Nat.cast_pos.2 (hF.pos _ hq')
  have := hJ.fin q hq
  have h5 := H q hq q' e h1 h2 _ h4
  rw [rpow_exp hq0] at h3 ⊢
  set x := kcard (J q) (ball (ball (A : Set Γ) C) W)
  have hx : x ≤ kcard (J q) (ball (A : Set Γ) (W * C + C)) :=
    kcard_mono (ball_ball.trans (ball_le (Nat.le_add_right _ _)))
  have hx0 : 0 ≤ x := kcard_nonneg
  have hc' : (c : ℝ) ≤ exp (τ / 2 * log q) := by
    rw [← Real.exp_log (Nat.cast_pos.2 hc)]; exact Real.exp_le_exp.2 (hN₁ q (le_of_max_le_right hN))
  have h6 : ((J q).index : ℝ) ≤ exp (τ * log q) * x := by
    refine le_of_mul_le_mul_right (h5.trans ?_) (pow_pos hq'0 k)
    rw [mul_right_comm (exp (τ * log q))]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    calc (c : ℝ) * (e * q) ^ k ≤ exp (τ / 2 * log q) * (exp (t * log q) * q') ^ k := by
          gcongr
      _ = exp (τ / 2 * log q) * exp (t * log q) ^ k * (q' : ℝ) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        gcongr
        rw [show exp (τ * log q) = exp ((τ / 2 + τ / 2) * log q) by congr 2; ring, exp_add']
        refine mul_le_mul_of_nonneg_left ((exp_pow_le (Real.exp_pos _).le le_rfl k).trans
          (exp_mono' ?_)) (Real.exp_pos _).le
        rw [ht, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  calc exp (-τ * log q) * (J q).index ≤ exp (-τ * log q) * (exp (τ * log q) * x) := by gcongr
    _ = x := by rw [← mul_assoc, ← exp_add', neg_add_cancel, zero_mul, Real.exp_zero, one_mul]
    _ ≤ _ := hx

/-- The number of cosets of `K` inside `E`. -/
theorem index_le_mul_kcard {E K : Subgroup Γ} [E.FiniteIndex] [K.FiniteIndex] :
    (K.index : ℝ) ≤ E.index * kcard K (E : Set Γ) := by
  rw [← kcard_univ (K := K), ← kcard_univ (K := E)]
  unfold kcard
  rw [← Nat.cast_mul, ← Set.ncard_prod]
  refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn
    (fun x : Γ ⧸ K => ((QuotientGroup.mk x.out : Γ ⧸ E),
      (QuotientGroup.mk ((QuotientGroup.mk x.out : Γ ⧸ E).out⁻¹ * x.out) : Γ ⧸ K))) ?_ ?_
    ((Set.toFinite _).prod (Set.toFinite _)))
  · exact fun x _ => ⟨⟨_, trivial, rfl⟩, ⟨_, mk_eq_mk.1 (QuotientGroup.out_eq' _), rfl⟩⟩
  · intro x _ y _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1] at h2
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, mk_eq_mk]
    simpa [mul_assoc] using mk_eq_mk.1 h2

/-- A cover of `E` modulo `K` meets every coset of `K` inside `E`. -/
theorem kcard_le_of_covers {E K : Subgroup Γ} [K.FiniteIndex] {Y : Set Γ}
    (h : CoversIn E K Y) : kcard K (E : Set Γ) ≤ kcard K Y := by
  unfold kcard
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨y, hy, h'⟩ := h g hg
  exact ⟨y, hy, mk_eq_mk.2 h'⟩

/-- Exact covers give growth over the same family of kernels. -/
theorem kgrowth_of_cover' (hF : KFam F K N) (hG : CoverGrowth Ω F K) : KGrowth Ω F K := by
  refine kgrowth_of_cover hF hF (c := 1) (k := N) (W := 1) one_pos (fun q hq q' e h1 h2 Y hY => ?_) hG
  have hq0 := hF.pos q hq
  obtain ⟨⟨r, rfl⟩, hc⟩ := h1
  have hq'0 : 0 < q' := Nat.pos_of_ne_zero fun h => by simp [h] at hq0
  rw [Nat.mul_div_cancel_left _ hq'0] at hc
  have hf := hF.mem_of_dvd hq (dvd_mul_right q' r)
  have hr := hF.mem_of_dvd hq (dvd_mul_left r q')
  have he := hF.mem_of_dvd hf h2
  have := hF.fin _ hf
  have := hF.fin _ he
  have h3 : ((K (q' * r)).index : ℝ) ≤ ((e : ℝ) * r) ^ N * kcard (K (q' * r)) (ball Y 1) := by
    have := hF.fin _ hq
    calc ((K (q' * r)).index : ℝ) ≤ (K q').index * (K r).index := hF.index_mul_le hq hc
      _ ≤ ((e : ℝ) ^ N * kcard (K q') Y) * (r : ℝ) ^ N := by
        refine mul_le_mul (index_le_mul_kcard.trans (mul_le_mul (hF.index_le he)
          (kcard_le_of_covers hY) kcard_nonneg (by positivity))) (hF.index_le hr)
          (by positivity) (mul_nonneg (by positivity) kcard_nonneg)
      _ ≤ ((e : ℝ) ^ N * kcard (K (q' * r)) (ball Y 1)) * (r : ℝ) ^ N := by
        gcongr
        exact (kcard_mono fun y hy => mem_ball hy le_rfl).trans
          (kcard_le_kcard_of_le (hF.anti _ hq _ (dvd_mul_right _ _)))
      _ = _ := by rw [mul_pow]; ring
  push_cast
  calc _ ≤ ((e : ℝ) * r) ^ N * kcard (K (q' * r)) (ball Y 1) * (q' : ℝ) ^ N := by gcongr
    _ = _ := by ring

end

end ProductTheory.Ret
