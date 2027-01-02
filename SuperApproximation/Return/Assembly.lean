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

public import SuperApproximation.Return.Build

/-!
# The return trip with a loss `B ^ ω(q)`

A variant of `retData_of` and `kgrowth_of_thick` in which the size of `Γ ⧸ J r` may exceed
the product of the Levi and unipotent parts by a factor `B₁ ^ ω(r)`, and in which the
kernel `J r` need not lie in the Levi kernel `H`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret.Loc

open Shared Finset
open Real (exp log)

variable {Γ : Type} [Group Γ] {F : Set ℕ} {K J : ℕ → Subgroup Γ} {N N' : ℕ} {Ω : Finset Γ}

/-- `kgrowth_of_thick` with an additional loss `B₁ ^ ω(q)`. -/
theorem kgrowth_of_thick' (B₁ : ℕ) (hF : KFam F K N) (hJ : KFam F J N') (θ : ℕ → ℕ) {A B : ℕ}
    (hθ : ∀ q ∈ F, θ q ∈ F) (hθ1 : ∀ q ∈ F, q ≤ θ q) (hθ2 : ∀ q ∈ F, θ q ≤ A * q ^ B)
    {c : ℝ} {k W : ℕ} (hc : 0 ≤ c)
    (H : ∀ q ∈ F, ∀ q' e : ℕ, ExactDvd q' (θ q) → e ∣ q' → ∀ Y : Set Γ,
      CoversIn (K e) (K q') Y →
      ((J q).index : ℝ) * (q' : ℝ) ^ k ≤ c * (B₁ : ℝ) ^ #q.primeFactors * ((e : ℝ) * θ q) ^ k * kcard (J q) (ball Y W))
    (hG : CoverGrowth Ω F K) : KGrowth Ω F J := by
  intro τ hτ
  set t := τ / 2 / ((k + 1) * (B + 1)) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨ε, hε, C, N₀, hG⟩ := hG t ht0
  obtain ⟨N₁, hN₁⟩ := exists_le_mul_log (log (c + 1)) (half_pos (half_pos hτ))
  obtain ⟨N₂, hN₂⟩ := exists_pow_card_le B₁ (half_pos (half_pos hτ))
  refine ⟨ε, hε, W * C + C * (B + 1), max (max N₀ N₁) (max A N₂),
    fun q hq hN S hS => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN0, hN1⟩, hNA, hN2⟩ := hN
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
  have hc' : c * (B₁ : ℝ) ^ #q.primeFactors ≤ exp (τ / 2 * log q) := by
    have : c + 1 ≤ exp (τ / 2 / 2 * log q) := by
      rw [← Real.exp_log (show 0 < c + 1 by linarith)]; exact Real.exp_le_exp.2 (hN₁ q hN1)
    calc _ ≤ exp (τ / 2 / 2 * log q) * exp (τ / 2 / 2 * log q) :=
          mul_le_mul (by linarith) (hN₂ q hN2) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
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
    calc c * (B₁ : ℝ) ^ #q.primeFactors * (e * θ q) ^ k ≤ exp (τ / 2 * log q) * (exp (t * log (θ q)) * q') ^ k := by gcongr
      _ = exp (τ / 2 * log q) * exp (t * log (θ q)) ^ k * (q' : ℝ) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        gcongr
        rw [show exp (τ * log q) = exp ((τ / 2 + τ / 2) * log q) by congr 2; ring, exp_add']
        gcongr
  calc exp (-τ * log q) * (J q).index ≤ exp (-τ * log q) * (exp (τ * log q) * x) := by gcongr
    _ = x := by rw [← mul_assoc, ← exp_add', neg_add_cancel, zero_mul, Real.exp_zero, one_mul]
    _ ≤ _ := hx

/-- What is needed at an exact divisor `r` of `q` when `Y` covers `K e` modulo
`K (thick κ r)`. -/
structure RetPart' (K J : ℕ → Subgroup Γ) (κ L : ℕ) (D : ℕ → ℕ) (s t c₁ B₁ c₃ W r e : ℕ)
    (Y : Set Γ) where
  H : Subgroup Γ
  le_H' : K (thick κ r) ≤ H
  Q : ℕ
  Q_pos : 0 < Q
  T : NilTower (J r ⊓ H) Q L D s t
  le_H : T.U 0 ≤ H
  X : Set Γ
  X_sub : X ⊆ ball Y W
  X_mem : X ⊆ T.U 0
  e₁ : ℕ
  e₁_pos : 0 < e₁
  fills : ∀ w : Lay Q (D 0), ∃ x ∈ X, T.φ 0 x = e₁ • w
  size : (J r).relIndex H ≤ c₁ * B₁ ^ #r.primeFactors * Q ^ totRank L D
  scale : e₁ ≤ c₃ * e

/-- The count for one instance: `H'` contains the kernel `K₀`, and the tower lives over
`K₀ ⊓ H`. -/
theorem count_inst {K₀ H H' : Subgroup Γ} [K₀.FiniteIndex] [H.FiniteIndex]
    {r s t c k W θ q' e Q e₁ : ℕ} {D : ℕ → ℕ} {Y X : Set Γ} (hs : 0 < s) (hQ : 0 < Q)
    (he₁ : 0 < e₁) (T : NilTower (K₀ ⊓ H) Q r D s t) (hTH : T.U 0 ≤ H') (hK : K₀ ≤ H')
    (hX : X ⊆ ball Y W) (hXm : X ⊆ T.U 0) (hF : ∀ w : Lay Q (D 0), ∃ x ∈ X, T.φ 0 x = e₁ • w)
    (hTH' : T.U 0 ≤ H) (idx : ℝ)
    (hcnt : idx * (q' : ℝ) ^ k * (e₁ : ℝ) ^ propExp r D ≤
      c * ((e : ℝ) * θ) ^ k * (kcard H' (ball Y W) * (Q : ℝ) ^ totRank r D)) :
    idx * (q' : ℝ) ^ k ≤
      c * (s : ℝ) ^ propExp r D * ((e : ℝ) * θ) ^ k * kcard K₀ (ball Y (retLen r t W)) := by
  have h1 := NilTower.prop hQ he₁ hs hXm hF
  set Z := ball X (propLen r t) ∩ T.U 0
  have hZ : kcard (K₀ ⊓ H) Z ≤ kcard K₀ Z :=
    kcard_le_of_map id (fun _ h => h) fun a ha b hb h =>
      ⟨h, H.mul_mem (H.inv_mem (hTH' ha.2)) (hTH' hb.2)⟩
  have h2 : kcard H' (ball Y W) * kcard (K₀ ⊓ H) Z ≤ kcard K₀ (ball Y (retLen r t W)) :=
    (mul_le_mul_of_nonneg_left hZ kcard_nonneg).trans
      (kcard_mul_kcard_le hK (Y := ball Y W) (Z := Z) (W := ball Y (retLen r t W))
        (fun z hz => hTH hz.2) fun y hy z hz =>
          mul_mem_ball hy (ball_ball (ball_mono hX le_rfl hz.1)))
  have he : (0 : ℝ) < (e₁ : ℝ) ^ propExp r D := pow_pos (Nat.cast_pos.2 he₁) _
  have hH := kcard_nonneg (K := H') (A := ball Y W)
  have hZ0 := kcard_nonneg (K := K₀ ⊓ H) (A := Z)
  refine le_of_mul_le_mul_right (hcnt.trans ?_) he
  calc _ ≤ c * ((e : ℝ) * θ) ^ k * (kcard H' (ball Y W) * (((e₁ : ℝ) * s) ^ propExp r D *
        kcard (K₀ ⊓ H) Z)) := by gcongr
    _ = c * (s : ℝ) ^ propExp r D * ((e : ℝ) * θ) ^ k * (kcard H' (ball Y W) *
        kcard (K₀ ⊓ H) Z) * (e₁ : ℝ) ^ propExp r D := by ring
    _ ≤ _ := by gcongr

/-- Growth from data at the covered exact divisor `r` of each `q`, allowing a loss `B₁ ^ ω(r)`. -/
theorem kgrowth_of_parts {q₀ N N' : ℕ} {K J : ℕ → Subgroup Γ} {Ω : Finset Γ}
    (hK : KFam (moduli q₀) K N) (hJ : KFam (moduli q₀) J N') (κ L : ℕ) (D : ℕ → ℕ)
    {s t c₁ B₁ c₃ W : ℕ} (hs : 0 < s) (hB₁ : 0 < B₁)
    (P : ∀ q ∈ moduli q₀, ∀ r, r ∣ q → ∀ e, e ∣ thick κ r → ∀ Y : Set Γ,
      CoversIn (K e) (K (thick κ r)) Y → Nonempty (RetPart' K J κ L D s t c₁ B₁ c₃ W r e Y))
    (hG : CoverGrowth Ω (moduli q₀) K) : KGrowth Ω (moduli q₀) J := by
  refine kgrowth_of_thick' B₁ hK hJ (thick κ) (A := 1) (B := κ + 1) (fun _ hq => thick_mem κ hq)
    (fun _ hq => Nat.le_of_dvd (ppow_pos _ _) (dvd_thick κ hq.1.ne'))
    (fun _ hq => by rw [one_mul]; exact Nat.le_of_dvd (pow_pos hq.1 _) (thick_dvd κ hq.1.ne'))
    (c := (cntC c₁ 1 c₃ (propExp L D) : ℕ) * (s : ℝ) ^ propExp L D)
    (k := cntK N' N 1 (propExp L D)) (W := retLen L t (W + 1)) (by positivity) ?_ hG
  intro q hq q' e hex he Y hY
  obtain ⟨r, r', rfl, hc, rfl, hθ⟩ := exists_thick_eq κ hq.1.ne' hex
  obtain ⟨I⟩ := P _ hq r (dvd_mul_right _ _) e he Y hY
  have hr := mem_moduli_of_dvd hq (dvd_mul_right r r')
  have hr' := mem_moduli_of_dvd hq (dvd_mul_left r' r)
  have htr := thick_mem κ hr
  have hte := mem_moduli_of_dvd htr he
  have hl : loss (thick κ (r * r')) (thick κ r) e = e * thick κ r' := by
    rw [loss, hθ, Nat.mul_div_cancel_left _ htr.1]
  have he0 : 0 < e := hte.1
  have ht0 : 0 < thick κ r' := ppow_pos _ _
  have := hK.fin _ hte
  have := hK.fin _ htr
  have : I.H.FiniteIndex := Subgroup.finiteIndex_of_le I.le_H'
  have := hJ.fin _ hq
  have hB : B₁ ^ #r.primeFactors ≤ B₁ ^ #(r * r').primeFactors :=
    Nat.pow_le_pow_right hB₁ (card_le_card (Nat.primeFactors_mono (dvd_mul_right _ _) hq.1.ne'))
  have := hJ.fin _ hr
  have := hJ.fin _ hr'
  have := hJ.normal _ hr
  have : (I.H ⊔ J r).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have hle := hJ.anti _ hq _ (dvd_mul_right r r')
  have hidx : (J (r * r')).index ≤ (J r).relIndex I.H * (I.H ⊔ J r).index * (J r').index := by
    rw [← Subgroup.relIndex_sup_right (H := I.H), Subgroup.relIndex_mul_index le_sup_right]
    exact_mod_cast hJ.index_mul_le hq hc
  have hcnt := count_of (Jq := J (r * r')) (H := I.H ⊔ J r) (r := L) (D := D) (Q := I.Q)
    (e₁ := I.e₁) (e := e) (c₁ := c₁ * B₁ ^ #(r * r').primeFactors) (c₂ := 1) (c₃ := c₃)
    (k₁ := N') (k₂ := N) (k₃ := 1) (Y := ball Y (W + 1)) hex.1 ?_ ?_ ?_
  · refine (count_inst hs I.Q_pos I.e₁_pos I.T (I.le_H.trans le_sup_left) le_sup_right
      (I.X_sub.trans (ball_le W.le_succ)) I.X_mem I.fills I.le_H _ hcnt).trans ?_
    have hx : kcard (J r) (ball Y (retLen L t (W + 1))) ≤
        kcard (J (r * r')) (ball Y (retLen L t (W + 1))) := kcard_le_kcard_of_le hle
    have := kcard_nonneg (K := J r) (A := ball Y (retLen L t (W + 1)))
    calc _ ≤ ((cntC (c₁ * B₁ ^ #(r * r').primeFactors) 1 c₃ (propExp L D) : ℕ) : ℝ) *
          (s : ℝ) ^ propExp L D * ((e : ℝ) * thick κ (r * r')) ^ cntK N' N 1 (propExp L D) *
          kcard (J (r * r')) (ball Y (retLen L t (W + 1))) := by gcongr
      _ = _ := by simp only [cntC]; push_cast; ring
  · rw [hl]
    have h2 : (J r').index ≤ (e * thick κ r') ^ N' := (hJ.size _ hr').trans
      (Nat.pow_le_pow_left ((Nat.le_of_dvd ht0 (dvd_thick κ hr'.1.ne')).trans
        (Nat.le_mul_of_pos_left _ he0)) _)
    calc _ ≤ c₁ * B₁ ^ #(r * r').primeFactors * I.Q ^ totRank L D * (I.H ⊔ J r).index *
          (e * thick κ r') ^ N' :=
          hidx.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (I.size.trans (by gcongr))) h2)
      _ = _ := by ring
  · rw [hl]
    refine (index_le_of_covers (I.le_H'.trans le_sup_left) hY fun y hy => mem_ball hy (Nat.le_add_left 1 W)).trans ?_
    rw [Nat.cast_one, one_mul]
    refine mul_le_mul_of_nonneg_right ((hK.index_le hte).trans ?_) kcard_nonneg
    gcongr
    exact Nat.le_mul_of_pos_right _ ht0
  · rw [hl, pow_one]
    exact I.scale.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ht0))

end ProductTheory.Ret.Loc
