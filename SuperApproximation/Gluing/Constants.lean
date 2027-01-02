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

public import SuperApproximation.Gluing.Glue
public import SuperApproximation.Gluing.Pick
public import SuperApproximation.Gluing.LocalInterface

/-!
# The constants of the gluing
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
open Shared (gens wsum)
open Real (exp log)

/-- The real constants of the gluing, in units of `log q / T`. -/
structure Num (P : Par) (s r ρ τ : ℝ) where
  /-- The loss in one selection. -/
  α : ℝ
  /-- The weight of a candidate set. -/
  b : ℝ
  /-- The weight kept by the local construction. -/
  c : ℝ
  /-- The allowed loss of mass. -/
  e : ℝ
  /-- The margin in the selections. -/
  μ : ℝ
  /-- The number of rounds. -/
  Ig : ℕ
  α0 : 0 < α
  b0 : 0 < b
  e0 : 0 < e
  μ0 : 0 < μ
  hb : r * b ≤ τ / 8
  hc : c ≤ ρ * b
  hα : 6 * α ≤ c
  hloss : (P.D + 1) * α + τ / 8 ≤ τ / 4
  hIg : r < Ig * ((c / 3 - α) / 4)
  h1 : e + μ ≤ s * α
  h2 : (P.D ^ 2 : ℕ) + 2 * e + μ ≤ s * ((P.Mg + 1) * α)

theorem exists_num (na nz D R : ℕ) {s r ρ τ : ℝ} (hs : 0 < s) (hr : 1 ≤ r) (hρ : 0 < ρ)
    (hτ : 0 < τ) : ∃ Mg, ∃ V : Num ⟨na, nz, D, R, Mg⟩ s r ρ τ, V.b = τ / 8 / r := by
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain ⟨b, hb, hbr, hbe⟩ : ∃ b, 0 < b ∧ r * b = τ / 8 ∧ b = τ / 8 / r :=
    ⟨τ / 8 / r, by positivity, mul_div_cancel₀ _ hr0.ne', rfl⟩
  obtain ⟨c, hc, hcρ, hcb⟩ : ∃ c, 0 < c ∧ c ≤ ρ * b ∧ c ≤ b :=
    ⟨min ρ 1 * b, mul_pos (lt_min hρ one_pos) hb,
      mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le,
      mul_le_of_le_one_left hb.le (min_le_right _ _)⟩
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  obtain ⟨α, hα, hα'⟩ : ∃ α, 0 < α ∧ 6 * ((D + 1) * α) = c :=
    ⟨c / (6 * (D + 1)), by positivity, by field_simp⟩
  have hα1 : α ≤ (D + 1) * α := le_mul_of_one_le_left hα.le (by linarith)
  have hbτ : b ≤ τ / 8 := hbr ▸ le_mul_of_one_le_left hb.le hr
  obtain ⟨Ig, -, hIg⟩ := Shared.exists_nat_ge_div (r + 1) (b := (c / 3 - α) / 4) (by linarith)
  have hsa : 0 < s * α := mul_pos hs hα
  obtain ⟨Mg, -, hMg⟩ := Shared.exists_nat_ge_div (((D ^ 2 : ℕ) : ℝ) + s * α) hsa
  refine ⟨Mg, ⟨α, b, c, s * α / 4, s * α / 2, Ig, hα, hb, by positivity, by positivity,
    hbr.le, hcρ, by linarith, by linarith, by linarith, by linarith, ?_⟩, hbe⟩

  change _ ≤ s * ((Mg + 1) * α)
  linarith

theorem Par.k_mono (P : Par) {a b : ℕ} (h : a ≤ b) : P.k a ≤ P.k b :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

/-- The exact cover for one modulus and one heavy set. -/
theorem core {P : Par} {Nc : NC M} {ρ τ θ : ℝ} {c₀ T : ℕ}
    (V : Num P Nc.s (r₀ M.𝔤 + 1) ρ τ) (L : LocAt M P.na P.nz c₀ ρ T θ)
    (hθ : θ * (r₀ M.𝔤 + 1) ≤ V.b) (hθ0 : 0 < θ) (hρ : 0 < ρ) (hτ : 0 < τ)
    {N : ℕ} {X : Cfg M} (W : X.S.Summer N) (hN : nsum M.𝔤 ≤ N) (hκ : ∀ i, W.κ i ≤ X.c)
    (hna : X.na = P.na) (hD : M.𝔤.D = P.D) (hR : (dec M.𝔤).R = P.R) (hT : X.T = T)
    (hZT : ((P.Z V.Ig : ℝ) + 1) ≤ T * (τ / 2)) (hZT' : P.Z V.Ig + 1 ≤ T) (hc : c₀ ≤ X.c)
    (ht : ∀ p ∈ X.l.primeFactors, L.t₀ ≤ X.unit p) {w : ℝ} (hw : 0 < w)
    (hl : log X.l ≤ T * w) (hL₀ : L.L₀ ≤ V.b * w)
    (hμ : Nc.C + Fintype.card X.I < V.μ * w) {A : Finset (gen Ω)} (hA : ∀ a ∈ A, a⁻¹ ∈ A)
    {n : ℕ} {x : ℝ} (hx : x ≤ V.e * w) (hx' : x ≤ L.ε * (V.b * w))
    (hm : exp (-x) ≤ Expansion.pr (gens Ω) n (· ∈ A))
    (hn : Nc.C * (1 + P.k (P.Z V.Ig) * ((r₀ M.𝔤 + 1) * w)) ≤ n)
    (hn' : L.K * (1 + (r₀ M.𝔤 + 1) * w) ≤ n) :
    ∃ l' e, Shared.ExactDvd l' X.l ∧ e ∣ l' ∧ log e + log X.l - log l' ≤ τ * (T * w) ∧
      Shared.CoversIn (M.ker e) (M.ker l') (ball (A : Set (gen Ω)) (glen P W.len L.B V.Ig)) := by
  subst hT
  have hT0 : (0 : ℝ) < X.T := Nat.cast_pos.2 X.hT
  have hr : (0 : ℝ) ≤ r₀ M.𝔤 := Nat.cast_nonneg _
  have hwt : ∀ C : Finset X.I, wt C ≤ (r₀ M.𝔤 + 1) * w := fun C => by
    refine le_of_mul_le_mul_left ((wt_le C).trans ?_) hT0
    calc (r₀ M.𝔤 : ℝ) * log X.l ≤ r₀ M.𝔤 * (X.T * w) := mul_le_mul_of_nonneg_left hl hr
      _ ≤ (r₀ M.𝔤 + 1) * (X.T * w) := by gcongr; linarith
      _ = _ := by ring
  have hC0 : 0 ≤ Nc.C := zero_le_one.trans Nc.hC
  have hnk : ∀ k ≤ P.k (P.Z V.Ig), Nc.C * (1 + k * wt (univ : Finset X.I)) ≤ n := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul (Nat.cast_le.2 hk)
      (hwt _) (wt_nonneg _) (Nat.cast_nonneg _)) _) hC0) hn
  have hbw : 0 < V.b * w := mul_pos V.b0 hw
  have hαw : 0 < V.α * w := mul_pos V.α0 hw
  have I : GlIn X P A L.B (V.α * w) (τ / 8 * w) (V.c * w) V.Ig := by
    refine ⟨hna, hD, hR, (Nat.le_succ _).trans hZT', hαw.le, by positivity, ?_, ?_, ?_, ?_⟩
    · exact mul_nonneg (by linarith [V.hα, V.α0]) hw.le
    · refine picks_of Nc le_rfl (hnk 1 (Nat.mul_pos P.Mg.succ_pos (Nat.succ_pos _))) hm ?_
      have := mul_le_mul_of_nonneg_right V.h1 hw.le
      push_cast; linarith
    · intro ζ _ hζ
      refine picks_of Nc (Nat.mul_pos P.Mg.succ_pos (Nat.succ_pos _))
        ((hnk _ (P.k_mono hζ)).trans (by exact_mod_cast Nat.le_add_right n n))
        (mass_sq hA hm hl) ?_
      have hζ1 : (1 : ℝ) ≤ ζ + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right V.h2 (show (0 : ℝ) ≤ (ζ + 1) * w by positivity)
      have h2 : w ≤ (ζ + 1) * w := le_mul_of_one_le_left hw.le hζ1
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * V.e + V.μ by
        linarith [V.e0, V.μ0])
      rw [← hD] at h1
      simp only [Par.k]; push_cast at h1 ⊢
      linarith
    · intro C hC
      have hne : C.Nonempty := nonempty_of_ne_empty fun h => by
        rw [h, wt_empty] at hC; exact absurd hC (not_lt.2 (by positivity))
      obtain ⟨r, hrw⟩ := exists_heavy_cls hne
      set C' := C.filter fun i => cls (cp i) = r
      have hC' : V.b * w ≤ wt C' := by
        refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < r₀ M.𝔤 + 1 by positivity)
        have := mul_le_mul_of_nonneg_right V.hb hw.le
        linarith [wt_nonneg C']
      obtain ⟨C'', h1, h2, h3⟩ := L.gen r.1 C' A n hna rfl hc ht (thin_cls C r)
        (fun i hi => congrArg Sigma.fst (mem_filter.1 hi).2) (hL₀.trans hC')
        (le_trans (by
          calc θ * wt univ ≤ θ * ((r₀ M.𝔤 + 1) * w) :=
                mul_le_mul_of_nonneg_left (hwt _) hθ0.le
            _ ≤ V.b * w := by rw [← mul_assoc]; gcongr) hC') hA
        (le_trans (by have := L.K_nonneg; gcongr; exact hwt _) hn')
        (le_trans (Real.exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_left hC' L.ε_pos.le; linarith)) hm)
      refine ⟨C'', h1.trans (filter_subset _ _), (thin_cls C r).mono h1, ?_, h3⟩
      have := mul_le_mul_of_nonneg_right V.hc hw.le
      have := mul_le_mul_of_nonneg_left hC' hρ.le
      linarith
  obtain ⟨Q, hQ, hF⟩ := I.glue W hN hκ ((hwt _).trans_lt (by
    have := mul_lt_mul_of_pos_right V.hIg hw; linarith))
  obtain ⟨l', e, h1, h2, h3, h4⟩ := cover_of_fl
    (hna ▸ P.na_le_b₀.trans (P.b₀_le_Z V.Ig)) hZT' hF
  refine ⟨l', e, h1, h2, le_of_mul_le_mul_left (h3.trans ?_) hT0, h4⟩
  rw [wt_sdiff (subset_univ Q)]
  have h5 : wt (univ : Finset X.I) - wt Q ≤ τ / 4 * w := by
    have := mul_le_mul_of_nonneg_right V.hloss hw.le; linarith
  have h6 : ((P.Z V.Ig : ℝ) + 1) * log X.l ≤ X.T * (τ / 2) * (X.T * w) :=
    (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (mul_le_mul_of_nonneg_right hZT (by positivity))
  have h7 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 * X.T * X.T by positivity)
  linarith only [h6, h7]


end

end StrongApprox.Gl
