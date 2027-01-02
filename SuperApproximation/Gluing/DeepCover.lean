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

public import SuperApproximation.Gluing.Constants
public import SuperApproximation.Gluing.LocalInterfaceGiven

/-!
# Exact covers at large exponents
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Finset
open SuperApproximation (gen)
open Shared (PMat Model ball sqIn mul_mem_ball inv_mem_ball one_mem_ball mem_ball)
open Calculus (Dp LieLat sc lmul sc_nat Sys DvdPow)
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem' lmul_congr lmul_sub)
open Calculus.Ad
open Calculus.Ad.Cfg
open Classical

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}
open Shared (gens moduli)
open Real (exp log)

/-- The conclusion of `DeepCover` for one `τ`. -/
def CoverAt (M : Model q₀ d Ω) (τ : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C L₀ N₀ : ℕ, ∀ q ∈ moduli q₀, N₀ ≤ q →
    ∀ l : ℕ, Shared.ExactDvd l q → (∀ p ∈ l.primeFactors, L₀ < l.factorization p) →
    ∀ A : Finset (gen Ω), Shared.Heavy (gens Ω) q ε C A →
      ∃ l' e : ℕ, Shared.ExactDvd l' l ∧ e ∣ l' ∧ (e : ℝ) * l ≤ (q : ℝ) ^ τ * l' ∧
        Shared.CoversIn (M.ker e) (M.ker l') (ball (A : Set (gen Ω)) C)

theorem exists_le_mul_w (K : ℝ) {T : ℕ} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → K ≤ a * (log q / T) := by
  obtain ⟨N, hN⟩ := Shared.exists_le_mul_log K (div_pos ha (Nat.cast_pos.2 hT))
  exact ⟨N, fun q hq => (hN q hq).trans_eq (by ring)⟩

theorem coverAt_of {P : Par} {Nc : NC M} {ρ τ θ : ℝ} {c₀ T : ℕ}
    (V : Num P Nc.s (r₀ M.𝔤 + 1) ρ τ) (L : LocAt M P.na P.nz c₀ ρ T θ)
    (hθ : θ * (r₀ M.𝔤 + 1) ≤ V.b) (hθ0 : 0 < θ) (hρ : 0 < ρ) (hτ : 0 < τ) (hna : 0 < P.na)
    (hD : M.𝔤.D = P.D) (hR : (dec M.𝔤).R = P.R) (hT : 0 < T)
    (hZT : ((P.Z V.Ig : ℝ) + 1) ≤ T * (τ / 2)) (hZT' : P.Z V.Ig + 1 ≤ T)
    (sw : Calculus.SumWord (nsum M.𝔤) (2 * T)) {c : ℕ} (hc : c₀ ≤ c)
    (hgood : ∀ (p : ℕ) [Fact p.Prime], Good M.𝔤 c p ∧ DvdPow p sw.D c) : CoverAt M τ := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hr : (0 : ℝ) ≤ r₀ M.𝔤 := Nat.cast_nonneg _
  have hC0 : 0 ≤ Nc.C := zero_le_one.trans Nc.hC
  obtain ⟨e, he, he1, he2⟩ : ∃ e, 0 < e ∧ e ≤ V.e ∧ e ≤ L.ε * V.b :=
    ⟨_, lt_min V.e0 (mul_pos L.ε_pos V.b0), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K, hK0, hK⟩ := Shared.exists_card_pf_le
    (ε := V.μ / 2 / ((r₀ M.𝔤 + 1) * T)) (div_pos (half_pos V.μ0) (by positivity))
  obtain ⟨N₁, hN₁⟩ := exists_le_mul_w (Nc.C + r₀ M.𝔤 * K + 1) hT (half_pos V.μ0)
  obtain ⟨N₂, hN₂⟩ := exists_le_mul_w L.L₀ hT V.b0
  obtain ⟨N₃, hN₃⟩ := exists_le_mul_w 1 hT one_pos
  obtain ⟨C, -, hC⟩ := Shared.exists_nat_ge_div
    (Nc.C * (1 + P.k (P.Z V.Ig) * (r₀ M.𝔤 + 1)) + L.K * (1 + (r₀ M.𝔤 + 1))) hT0
  refine ⟨e / T, div_pos he hT0, C + glen P sw.W.length L.B V.Ig, T * (c + 16 + L.t₀ + sw.a₀), max (max N₁ N₂) N₃,
    fun q hq hqN l hl hL A ⟨hA, n, hn, hm⟩ => ?_⟩
  have h1 := hN₁ q (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hqN)
  have h2 := hN₂ q (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hqN)
  have h3 := hN₃ q (le_trans (le_max_right _ _) hqN)
  have hlog : (T : ℝ) * (log q / T) = log q := mul_div_cancel₀ _ hT0.ne'
  have hKq := hK q
  rw [show V.μ / 2 / ((r₀ M.𝔤 + 1) * T) * log q = V.μ / 2 * (log q / T) / (r₀ M.𝔤 + 1) by
    field_simp] at hKq
  rw [Shared.rpow_exp hq.1, Expansion.walk_eq_pr,
    show -(e / T) * log q = -(e * (log q / T)) by ring] at hm
  have hlq : log l ≤ log q := Real.log_le_log
    (Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos hl.1 hq.1)) (Nat.cast_le.2 (Nat.le_of_dvd hq.1 hl.1))
  suffices H : ∀ w, (T : ℝ) * w = log q → Nc.C + r₀ M.𝔤 * K + 1 ≤ V.μ / 2 * w →
      L.L₀ ≤ V.b * w → 1 * 1 ≤ 1 * w → (#q.primeFactors : ℝ) ≤ K + V.μ / 2 * w / (r₀ M.𝔤 + 1) →
      exp (-(e * w)) ≤ Expansion.pr (gens Ω) n (· ∈ A) →
      ∃ l' e : ℕ, Shared.ExactDvd l' l ∧ e ∣ l' ∧ (e : ℝ) * l ≤ (q : ℝ) ^ τ * l' ∧
        Shared.CoversIn (M.ker e) (M.ker l') (ball (A : Set (gen Ω)) (C + glen P sw.W.length L.B V.Ig)) from
    H _ hlog h1 h2 (by linarith) hKq hm
  intro w hw h1 h2 h3 hKq hm
  rw [← hw] at hn hlq
  have hw0 : 0 < w := by linarith
  have hunit : ∀ p ∈ l.primeFactors, c + 16 + L.t₀ + sw.a₀ ≤ l.factorization p / T :=
    fun p hp => (Nat.le_div_iff_mul_le hT).2 (by rw [mul_comm]; exact (hL p hp).le)
  let X : Cfg M := ⟨l, Shared.mem_moduli_of_dvd hq hl.1, c, T, P.na,
    fun p _ => (hgood p).1, hT, hna, fun p hp => le_trans (by omega) (hunit p hp)⟩
  have hunit' : ∀ i : X.I, c + 16 + L.t₀ + sw.a₀ ≤ t i := fun i => hunit _ i.1.2
  let W := summer (X := X) sw (fun i => Int.ofNat_le.2 (le_trans (by have := hunit' i; omega)
      (Nat.le_mul_of_pos_left (t i) hna)))
    (fun i => (mf_le_dp le_rfl i).trans (by
      rw [← dp_mul]; exact dp_mono (Nat.le_mul_of_pos_right _ hna) i))
    fun i => (hgood _).2
  have hcard : Nc.C + Fintype.card X.I < V.μ * w := by
    have a1 : (Fintype.card X.I : ℝ) ≤ r₀ M.𝔤 * #q.primeFactors := by
      exact_mod_cast (card_I_le X).trans (Nat.mul_le_mul_left _
        (card_le_card (Nat.primeFactors_mono hl.1 hq.1.ne')))
    have a2 := mul_le_mul_of_nonneg_left hKq hr
    have a3 : (0 : ℝ) ≤ V.μ / 2 * w / (r₀ M.𝔤 + 1) := by have := V.μ0; positivity
    have a4 : ((r₀ M.𝔤 : ℝ) + 1) * (V.μ / 2 * w / (r₀ M.𝔤 + 1)) = V.μ / 2 * w :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  have hCw : (C : ℝ) * (T * w) = C * T * w := by ring
  have hn2 := (mul_le_mul_of_nonneg_right hC hw0.le).trans (hCw ▸
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right C _))
    (mul_nonneg hT0.le hw0.le)).trans hn)
  have b1 : 0 ≤ Nc.C * (1 + P.k (P.Z V.Ig) * (r₀ M.𝔤 + 1)) := by positivity
  have b2 : 0 ≤ L.K * (1 + (r₀ M.𝔤 + 1)) := mul_nonneg L.K_nonneg (by positivity)
  have hw1 : 1 ≤ w := by linarith
  obtain ⟨l', e', c1, c2, c3, c4⟩ := core V L hθ hθ0 hρ hτ W le_rfl (fun _ => le_rfl) rfl hD hR
    rfl hZT hZT' hc (fun p hp => le_trans (by omega) (hunit p hp)) hw0 hlq h2 hcard hA
    (mul_le_mul_of_nonneg_right he1 hw0.le)
    ((mul_le_mul_of_nonneg_right he2 hw0.le).trans_eq (mul_assoc _ _ _)) hm
    (le_trans (by
      calc _ ≤ Nc.C * (w + P.k (P.Z V.Ig) * ((r₀ M.𝔤 + 1) * w)) := by gcongr
        _ = Nc.C * (1 + P.k (P.Z V.Ig) * (r₀ M.𝔤 + 1)) * w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hw0.le) hn2)
    (le_trans (by
      calc _ ≤ L.K * (w + (r₀ M.𝔤 + 1) * w) :=
            mul_le_mul_of_nonneg_left (by linarith) L.K_nonneg
        _ = L.K * (1 + (r₀ M.𝔤 + 1)) * w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hw0.le) hn2)
  have hl0 := Nat.pos_of_dvd_of_pos hl.1 hq.1
  have hl'0 := Nat.pos_of_dvd_of_pos c1.1 hl0
  refine ⟨l', e', c1, c2, Shared.log_loss hq.1 hl0 hl'0 (Nat.pos_of_dvd_of_pos c2 hl'0)
    (hw ▸ c3), fun g hg => ?_⟩
  obtain ⟨y, hy, hy'⟩ := c4 g hg
  exact ⟨y, Shared.ball_le (Nat.le_add_left _ _) hy, hy'⟩


theorem coverAt (G : ∀ θ : ℝ, 0 < θ → Nonempty (LocGen' M θ)) (Nc : NC M) {τ : ℝ}
    (hτ : 0 < τ) : CoverAt M τ := by
  have hr : (0 : ℝ) < r₀ M.𝔤 + 1 := by positivity
  have hθ0 : 0 < τ / 8 / (r₀ M.𝔤 + 1) / (r₀ M.𝔤 + 1) := by positivity
  obtain ⟨G⟩ := G _ hθ0
  obtain ⟨Mg, V, hb⟩ := exists_num G.na G.nz M.𝔤.D (dec M.𝔤).R (r := r₀ M.𝔤 + 1) Nc.s_pos
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) G.ρ_pos hτ
  -- `b` does not depend on the constants of the local construction.

  obtain ⟨T₁, hT₁, hT⟩ := Shared.exists_nat_ge_div
    ((Par.Z ⟨G.na, G.nz, M.𝔤.D, (dec M.𝔤).R, Mg⟩ V.Ig : ℝ) + 1) (half_pos hτ)
  obtain ⟨T, hT0, hTa, hTb, hTc⟩ : ∃ T, 0 < T ∧ G.T₀ ≤ T ∧ T₁ ≤ T ∧
      Par.Z ⟨G.na, G.nz, M.𝔤.D, (dec M.𝔤).R, Mg⟩ V.Ig + 1 ≤ T :=
    ⟨max T₁ (max G.T₀ (Par.Z ⟨G.na, G.nz, M.𝔤.D, (dec M.𝔤).R, Mg⟩ V.Ig + 1)),
      hT₁.trans_le (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      le_max_left _ _, (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨L⟩ := G.run T hTa hT0
  obtain ⟨sw⟩ := Calculus.nonempty_sumWord (nsum M.𝔤) (2 * T)
  obtain ⟨c, hc⟩ := (unif_good M.𝔤).and (unif_dvdPow sw.D_pos)
  obtain ⟨c', hc1, hc2⟩ : ∃ c', G.c₀ ≤ c' ∧ c ≤ c' :=
    ⟨max G.c₀ c, le_max_left _ _, le_max_right _ _⟩
  exact coverAt_of V L (by rw [hb, div_mul_cancel₀ _ hr.ne']) hθ0 G.ρ_pos hτ G.na_pos rfl rfl hT0
    (hT.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hTb) (half_pos hτ).le)) hTc sw hc1
    fun p _ => hc c' hc2 p


end

end StrongApprox.Gl

/-- Exact covers at large exponents from non-concentration and the local construction. -/
theorem StrongApprox.deepCover (h : Shared.AffNonConcC) (h' : StrongApprox.Gl.LocalC') :
    Shared.DeepCoverC := fun q₀ d Ω M τ hτ =>
  StrongApprox.Gl.coverAt (h' q₀ d Ω M)
 (Calculus.Ad.nonempty_NC h M).some hτ
