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
public import SuperApproximation.Return.Propagation

/-!
# From exact covers to growth through a nilpotent radical

The deduction: covers are taken at a thickened modulus `θ q`, the
Levi part and the unipotent part are counted separately and multiplied.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Shared
open Real (exp log)

variable {Γ : Type} [Group Γ]

/-- The word length used by the return trip. -/
def retLen (r t W : ℕ) : ℕ := W + propLen r t * W

/-- The count for one instance. -/
theorem RetInst.le {Jq : Subgroup Γ} [Jq.FiniteIndex] {r s t c k W θ q' e : ℕ} {D : ℕ → ℕ}
    {Y : Set Γ} (hs : 0 < s) (I : RetInst Jq r D s t c k W θ q' e Y) :
    (Jq.index : ℝ) * (q' : ℝ) ^ k ≤
      c * (s : ℝ) ^ propExp r D * ((e : ℝ) * θ) ^ k * kcard Jq (ball Y (retLen r t W)) := by
  have : I.J₀.FiniteIndex := Subgroup.finiteIndex_of_le I.le_J₀
  have : I.H.FiniteIndex := Subgroup.finiteIndex_of_le ((I.T.ker_le (Nat.zero_le r)).trans I.le_H)
  have h1 := NilTower.prop I.Q_pos I.e₁_pos hs I.X_mem I.fills
  have h2 : kcard I.H (ball Y W) * kcard I.J₀ (ball I.X (propLen r t) ∩ I.T.U 0) ≤
      kcard Jq (ball Y (retLen r t W)) :=
    (kcard_mul_kcard_le ((I.T.ker_le (Nat.zero_le r)).trans I.le_H)
      (Y := ball Y W) (Z := ball I.X (propLen r t) ∩ I.T.U 0) (W := ball Y (retLen r t W))
      (fun z hz => I.le_H hz.2) fun y hy z hz =>
        mul_mem_ball hy (ball_ball (ball_mono I.X_sub le_rfl hz.1))).trans
      (kcard_le_kcard_of_le I.le_J₀)
  have he : (0 : ℝ) < (I.e₁ : ℝ) ^ propExp r D := pow_pos (Nat.cast_pos.2 I.e₁_pos) _
  have hH := kcard_nonneg (K := I.H) (A := ball Y W)
  have hZ := kcard_nonneg (K := I.J₀) (A := ball I.X (propLen r t) ∩ I.T.U 0)
  refine le_of_mul_le_mul_right (I.count.trans ?_) he
  calc _ ≤ c * ((e : ℝ) * θ) ^ k * (kcard I.H (ball Y W) * (((I.e₁ : ℝ) * s) ^ propExp r D *
        kcard I.J₀ (ball I.X (propLen r t) ∩ I.T.U 0))) := by gcongr
    _ = c * (s : ℝ) ^ propExp r D * ((e : ℝ) * θ) ^ k * (kcard I.H (ball Y W) *
        kcard I.J₀ (ball I.X (propLen r t) ∩ I.T.U 0)) * (I.e₁ : ℝ) ^ propExp r D := by ring
    _ ≤ _ := by gcongr

/-- A way to check `RetInst.count`: separately bound the Levi loss and the scale `e₁`, and
bound the index of `Jq` by the product of the two parts. -/
theorem count_of_parts {I Lh U L : ℝ} {c₁ c₂ c₃ k₁ k₂ k₃ m : ℕ} {e₁ : ℝ}
    (hL : 0 ≤ L) (hLh : 0 ≤ Lh) (hU : 0 ≤ U) (he : 0 ≤ e₁)
    (h1 : I ≤ c₁ * L ^ k₁ * (Lh * U)) (h2 : e₁ ≤ c₂ * L ^ k₂) (h3 : c₁ * c₂ ^ m ≤ c₃)
    (h4 : k₁ + k₂ * m ≤ k₃) (hL1 : 1 ≤ L) : I * e₁ ^ m ≤ c₃ * L ^ k₃ * (Lh * U) := by
  calc I * e₁ ^ m ≤ c₁ * L ^ k₁ * (Lh * U) * (c₂ * L ^ k₂) ^ m := by gcongr
    _ = ((c₁ * c₂ ^ m : ℕ) : ℝ) * L ^ (k₁ + k₂ * m) * (Lh * U) := by
      push_cast; rw [pow_add, pow_mul]; ring
    _ ≤ _ := by gcongr

/-- `RetInst.count` in terms of the loss `L = e θ / q'`. -/
theorem count_of_loss {I X : ℝ} {c k θ q' e : ℕ} {E : ℝ} (hq' : 0 < q')
    (h : I * E ≤ c * ((e : ℝ) * θ / q') ^ k * X) :
    I * (q' : ℝ) ^ k * E ≤ c * ((e : ℝ) * θ) ^ k * X := by
  have : (0 : ℝ) < q' := Nat.cast_pos.2 hq'
  calc I * (q' : ℝ) ^ k * E = I * E * (q' : ℝ) ^ k := by ring
    _ ≤ c * ((e : ℝ) * θ / q') ^ k * X * (q' : ℝ) ^ k := by gcongr
    _ = _ := by rw [div_pow]; field_simp

variable {F : Set ℕ} {K J : ℕ → Subgroup Γ} {N N' : ℕ} {Ω : Finset Γ}

/-- Exact covers at a thickened modulus give growth. -/
theorem kgrowth_of_thick (hF : KFam F K N) (hJ : KFam F J N') (θ : ℕ → ℕ) {A B : ℕ}
    (hθ : ∀ q ∈ F, θ q ∈ F) (hθ1 : ∀ q ∈ F, q ≤ θ q) (hθ2 : ∀ q ∈ F, θ q ≤ A * q ^ B)
    {c : ℝ} {k W : ℕ} (hc : 0 ≤ c)
    (H : ∀ q ∈ F, ∀ q' e : ℕ, ExactDvd q' (θ q) → e ∣ q' → ∀ Y : Set Γ,
      CoversIn (K e) (K q') Y →
      ((J q).index : ℝ) * (q' : ℝ) ^ k ≤ c * ((e : ℝ) * θ q) ^ k * kcard (J q) (ball Y W))
    (hG : CoverGrowth Ω F K) : KGrowth Ω F J := by
  intro τ hτ
  set t := τ / 2 / ((k + 1) * (B + 1)) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨ε, hε, C, N₀, hG⟩ := hG t ht0
  obtain ⟨N₁, hN₁⟩ := exists_le_mul_log (log (c + 1)) (half_pos hτ)
  refine ⟨ε, hε, W * C + C * (B + 1), max (max N₀ N₁) A,
    fun q hq hN S hS => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN0, hN1⟩, hNA⟩ := hN
  have hq0 := hF.pos q hq
  have hθq := hθ q hq
  have hθ0 := hF.pos _ hθq
  have hlog : log (θ q) ≤ (B + 1) * log q := by
    have : θ q ≤ q ^ (B + 1) := (hθ2 q hq).trans (by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ hNA)
    have := Real.log_le_log (Nat.cast_pos.2 hθ0) (Nat.cast_le (α := ℝ).2 this)
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at this
  have hS' : Heavy Ω (θ q) ε C S := by
    obtain ⟨hs, n, hn, hm⟩ := hS
    refine ⟨hs, n, le_trans ?_ hn, le_trans ?_ hm⟩
    · push_cast
      have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) C)
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) W) (Nat.cast_nonneg (α := ℝ) C))
        (Real.log_natCast_nonneg q)
      linarith
    · rw [rpow_exp hq0, rpow_exp hθ0, Real.exp_le_exp]
      have := Real.log_le_log (Nat.cast_pos.2 hq0) (Nat.cast_le (α := ℝ).2 (hθ1 q hq))
      nlinarith
  obtain ⟨q', e, h1, h2, h3, h4⟩ := hG _ hθq (hN0.trans (hθ1 q hq)) S hS'
  have hq'0 : (0 : ℝ) < q' := Nat.cast_pos.2 (hF.pos _ (hF.mem_of_dvd hθq h1.1))
  have := hJ.fin q hq
  have h5 := H q hq q' e h1 h2 _ h4
  rw [rpow_exp hθ0] at h3
  rw [rpow_exp hq0]
  set x := kcard (J q) (ball (ball (S : Set Γ) C) W)
  have hx : x ≤ kcard (J q) (ball (S : Set Γ) (W * C + C * (B + 1))) :=
    kcard_mono (ball_ball.trans (ball_le (Nat.le_add_right _ _)))
  have hx0 : 0 ≤ x := kcard_nonneg
  have hc' : c ≤ exp (τ / 2 * log q) := by
    have : c + 1 ≤ exp (τ / 2 * log q) := by
      rw [← Real.exp_log (show 0 < c + 1 by linarith)]; exact Real.exp_le_exp.2 (hN₁ q hN1)
    linarith
  have hL : exp (t * log (θ q)) ^ k ≤ exp (τ / 2 * log q) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    calc (k : ℝ) * (t * log (θ q)) ≤ k * (t * ((B + 1) * log q)) := by gcongr
      _ = (k * (B + 1) * t) * log q := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg q)
        rw [ht, mul_div_assoc', div_le_iff₀ (by positivity)]
        have : (k : ℝ) * (B + 1) ≤ (k + 1) * (B + 1) := by gcongr; linarith
        nlinarith
  have h6 : ((J q).index : ℝ) ≤ exp (τ * log q) * x := by
    refine le_of_mul_le_mul_right (h5.trans ?_) (pow_pos hq'0 k)
    rw [mul_right_comm (exp (τ * log q))]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    calc c * (e * θ q) ^ k ≤ exp (τ / 2 * log q) * (exp (t * log (θ q)) * q') ^ k := by gcongr
      _ = exp (τ / 2 * log q) * exp (t * log (θ q)) ^ k * (q' : ℝ) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        gcongr
        rw [show exp (τ * log q) = exp ((τ / 2 + τ / 2) * log q) by congr 2; ring, exp_add']
        gcongr
  calc exp (-τ * log q) * (J q).index ≤ exp (-τ * log q) * (exp (τ * log q) * x) := by gcongr
    _ = x := by rw [← mul_assoc, ← exp_add', neg_add_cancel, zero_mul, Real.exp_zero, one_mul]
    _ ≤ _ := hx

/-- Growth over `J` from exact covers over `K`. -/
theorem RetData.kgrowth (R : RetData F K J) (hF : KFam F K N) (hJ : KFam F J N')
    (hG : CoverGrowth Ω F K) : KGrowth Ω F J :=
  kgrowth_of_thick hF hJ R.θ R.θ_mem R.le_θ R.θ_le (c := R.c * (R.s : ℝ) ^ propExp R.r R.D) (k := R.k) (W := retLen R.r R.t R.W) (by positivity)
    (fun q hq q' e h1 h2 Y hY => by
      have := hJ.fin q hq
      exact (R.inst q hq q' e h1 h2 Y hY).some.le R.s_pos) hG

end ProductTheory.Ret
