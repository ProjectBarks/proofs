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

public import SuperApproximation.Gluing.Cover
public import SuperApproximation.Local.CentralPolynomial
public import SuperApproximation.Local.Progressions

/-!
# Selection and the number of classes of scalars
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Lc

open Finset
open SuperApproximation (gen)
open Shared (PMat Model ball gens)
open Calculus (Dp LieLat sc sc_sc sc_zero sc_add sc_sub sc_neg sc_sum sc_neg_sc sc_sc_neg sc_zsmul dp_sc Sys DvdPow ball_one ball_of_mem ball_mono ball_le ball_mul ball_inv ball_ball ball_conj)
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem' Gen GenMod brSum adSum Fam)
open Calculus.Ad
open Calculus.Ad.Comp
open Calculus.Ad.Cfg
open Real (exp log)
open Classical

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

variable {X : Cfg M}

theorem nonempty_comp (f : Fin M.𝔤.r) (p : ℕ) [Fact p.Prime] : Nonempty (Comp p M.𝔤) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : IsEmpty (Fin (kdec p (M.𝔤.K f)).n) := ⟨fun k => h.elim ⟨f, k⟩⟩
  have h1 : (1 : KA p (M.𝔤.K f)) = 0 := (kdec p (M.𝔤.K f)).E.injective (Subsingleton.elim _ _)
  have h2 : Module.finrank ℚ_[p] (KA p (M.𝔤.K f)) = Module.finrank ℚ (M.𝔤.K f) :=
    Module.finrank_baseChange
  have : Subsingleton (KA p (M.𝔤.K f)) := subsingleton_of_zero_eq_one h1.symm
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact Module.finrank_pos.ne h2

theorem log_le_wt (f : Fin M.𝔤.r) : log X.l ≤ 2 * X.T * wt (univ : Finset X.I) := by
  have := StrongApprox.Gl.wsum_dropped (X := X) ∅
  have e : StrongApprox.Gl.kept (X := X) ∅ = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have hp' := StrongApprox.Gl.kept_sub _ hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp'⟩
    obtain ⟨κ⟩ := nonempty_comp f p
    exact notMem_empty _ (StrongApprox.Gl.mem_of_kept (i := ⟨⟨p, hp'⟩, κ⟩) hp)
  rwa [e, sdiff_empty, sdiff_empty, ← Shared.log_eq_wsum] at this

/-- Each component has weight at least half its unit. -/
theorem card_le_wt {Q : ℕ} (hQ : ∀ i : X.I, 2 * Q ≤ t i) (C : Finset X.I) :
    (Q : ℝ) * #C ≤ wt C := by
  have : ∀ i ∈ C, (Q : ℝ) ≤ Cfg.u i := fun i _ => by
    have h1 : (1 / 2 : ℝ) ≤ log (_root_.Calculus.Ad.Cfg.pr i) := le_trans (by linarith [Real.log_two_gt_d9])
      (Real.log_le_log two_pos (Nat.cast_le.2 (prime i).two_le))
    have h2 : (2 * Q : ℝ) ≤ t i := by exact_mod_cast hQ i
    have h3 := mul_le_mul h2 h1 (by norm_num) (Nat.cast_nonneg _)
    rw [Cfg.u]; linarith
  have := sum_le_sum this
  rwa [sum_const, nsmul_eq_mul, mul_comm] at this

theorem mass_le_sum {n : ℕ} {A B : Finset (gen Ω)} (P : gen Ω → gen Ω → Prop) {r : ℝ}
    (h : ∀ g ∈ A, ∃ g' ∈ B, P g' g) (hr : ∀ g' ∈ B, Expansion.pr (gens Ω) n (P g') ≤ r) :
    Expansion.pr (gens Ω) n (· ∈ A) ≤ #B * r := by
  refine le_trans (a := Expansion.wex (gens Ω) n fun g => Expansion.bit (g ∈ A))
    (b := Expansion.wex (gens Ω) n fun g => ∑ g' ∈ B, Expansion.bit (P g' g))
    (Expansion.wex_mono fun g _ => ?_) ?_
  · by_cases hg : g ∈ A
    · obtain ⟨g', hg', hP⟩ := h g hg
      rw [Expansion.bit_pos hg, ← Expansion.bit_pos hP]
      exact single_le_sum (f := fun g' => Expansion.bit (P g' g))
        (fun _ _ => Expansion.bit_nonneg _) hg'
    · rw [Expansion.bit_neg hg]; exact sum_nonneg fun _ _ => Expansion.bit_nonneg _
  · rw [Expansion.wex_sum]
    have := sum_le_card_nsmul B (fun g' => Expansion.pr (gens Ω) n (P g')) r hr
    rw [nsmul_eq_mul] at this; exact this

variable {f : Fin M.𝔤.r} (P : CPoly f) (h : Fin (P.s + 1) → gen Ω)

theorem dp_xiL (i : X.I) {x : Vc i} (hx : Dp 0 x) : Dp (-X.c) (xiL P h i x) := by
  rw [xiL, CPoly.valL_apply]
  refine ((gd i).e _).mul' (dp_mlEval _ fun k => ?_) (by omega)
  by_cases e : k = 0
  · subst e; rwa [Function.update_self]
  · rw [Function.update_of_ne e]; exact dp_gP (ndvd i) _

/-- The normalized scalars. -/
def nsc (j : X.I → ℤ) : Sc X := fun i g => sc (-j i) (xi P h i g)

/-- The shift `j` normalizes the form. -/
def Nrm (i : X.I) (j : ℤ) : Prop :=
  -2 * X.c ≤ j ∧ j < P.loss + dp P.s i ∧ (∀ g, Dp X.c (sc (-j) (xi P h i g))) ∧
    ∃ x ∈ Env (_root_.Calculus.Ad.Cfg.pr i) M.𝔤, Dp 0 x ∧ ¬ Dp (j + 1 + X.c) (xiL P h i x)

theorem exists_nrm {i : X.I}
    (hb : ∃ x ∈ Env (_root_.Calculus.Ad.Cfg.pr i) M.𝔤, Dp 0 x ∧ ¬ Dp (P.loss + dp P.s i) (xiL P h i x)) :
    ∃ j, Nrm P h i j := by
  obtain ⟨x, hx, hd, hb⟩ := hb
  have ha : ∀ x ∈ Env (_root_.Calculus.Ad.Cfg.pr i) M.𝔤, Dp 0 x → Dp (-X.c) (xiL P h i x) := fun x _ hd => dp_xiL P h i hd
  have hab : -(X.c : ℤ) < P.loss + dp P.s i := not_le.1 fun h => hb ((ha x hx hd).mono h)
  obtain ⟨j, h1, h2, h3, h4⟩ := exists_cap
    (fun j => ∀ x ∈ Env (_root_.Calculus.Ad.Cfg.pr i) M.𝔤, Dp 0 x → Dp j (xiL P h i x))
    (fun _ _ h h' x hx hd => (h' x hx hd).mono h) ha (P.loss + dp P.s i + X.c).toNat
  have hj : j < P.loss + dp P.s i := not_le.1 fun h => hb ((h3 x hx hd).mono h)
  have := h4 (by omega)
  push Not at this
  refine ⟨j - X.c, by omega, by omega, fun g => dp_sc' (j := j) ?_ (by omega), ?_⟩
  · rw [← xiL_apply]; exact h3 _ (gP_mem_Env g) (dp_gP (ndvd i) g)
  · rwa [show j - X.c + 1 + X.c = j + 1 by ring]


/-- The classes of normalized scalars are many. -/
theorem many_of (Nc : NC M) {C : Finset X.I} (hC : Thin C) {A : Finset (gen Ω)} {j : X.I → ℤ}
    (hj : ∀ i ∈ C, Nrm P h i (j i)) {k n : ℕ} (hk : 1 ≤ k)
    (hn : Nc.C * (1 + k * wt C) ≤ n) {x L : ℝ}
    (hm : exp (-x) ≤ Expansion.pr (gens Ω) n (· ∈ A))
    (hx : L + Nc.C + x ≤ Nc.c * (k * wt C)) : Many C A (nsc P h j) (k + 1) L := by
  intro B _ hrep
  let τ : gen Ω → ∀ i : X.I, Test i := fun g' i => if hi : i ∈ C then
    ⟨xiL P h i, xi P h i g', j i + 1 + X.c, (hj i hi).2.2.2, false⟩ else Test.skip i
  have h1 := mass_le_sum (n := n) (A := A) (B := B) (fun g' g => ∀ i ∈ C, ¬ (τ g' i).Ok k g)
    (fun g hg => ?_) fun g' _ => Nc.joint hC (τ g') k hk n hn
  · have hC0 : 0 < Nc.C := zero_lt_one.trans_le Nc.hC
    have h5 : exp L * (Nc.C * exp (-Nc.c * (k * wt C))) ≤ exp (-x) := by
      calc _ ≤ exp L * (exp Nc.C * exp (-Nc.c * (k * wt C))) := by
            gcongr; linarith [Real.add_one_le_exp Nc.C]
        _ ≤ _ := by
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith)
    exact le_of_mul_le_mul_right ((h5.trans hm).trans h1) (by positivity)
  · obtain ⟨g', hg', h⟩ := hrep g hg
    refine ⟨g', hg', fun i hi hok => ?_⟩
    simp only [τ, dite_eq_left hi] at hok
    refine Test.ok_of rfl hok ?_
    change Dp (j i + 1 + X.c + dp k i) (xiL P _ i _ - xi P _ i g')
    rw [xiL_apply]
    have h2 := h i hi
    rw [nsc, nsc, ← sc_sub, dp_add] at h2
    have := c_le_dp (le_refl 1) i
    exact dp_of_sc h2 (by omega)

end

end StrongApprox.Lc
