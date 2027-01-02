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

public import SuperApproximation.Perfect.Radical
public import SuperApproximation.Local.CentralPolynomial

/-!
# A window from a realized progression, its extension and deepening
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

/-- The model value of a realized scalar. -/
def mval (i : X.I) (D' : ℤ) (o : ℤ) (τ x : Vc i) (z : ℤ) : Vc i := D' • sc o (τ * (z • x))

theorem act_mval {i : X.I} (g : gen Ω) (D' o : ℤ) {τ x : Vc i} (hτ : (cp i).Loc τ)
    (hx : x ∈ (cp i).V) (z : ℤ) : act i g (mval i D' o τ x z) = mval i D' o τ (act i g x) z := by
  have hV : z • x ∈ Vq (_root_.Calculus.Ad.Cfg.pr i) M.𝔤 := zsmul_mem (V_Vq hx) z
  unfold mval act
  have e : apq (_root_.Calculus.Ad.Cfg.pr i) M.𝔤 (gP (_root_.Calculus.Ad.Cfg.pr i) M g) (τ * (z • x)) = τ * apq (_root_.Calculus.Ad.Cfg.pr i) M.𝔤 (gP (_root_.Calculus.Ad.Cfg.pr i) M g) (z • x) := by
    rw [← hτ.apq hV, ← hτ.apq (apq_mem _ _), ← apq_mul, ← apq_mul, Env_comm (gP_mem_Env g) hτ.1]
  rw [← Int.cast_smul_eq_zsmul ℚ_[_root_.Calculus.Ad.Cfg.pr i] D', ← Int.cast_smul_eq_zsmul ℚ_[_root_.Calculus.Ad.Cfg.pr i] D', apq_smul',
    apq_sc', e, ← Int.cast_smul_eq_zsmul ℚ_[_root_.Calculus.Ad.Cfg.pr i] z,
    ← Int.cast_smul_eq_zsmul ℚ_[_root_.Calculus.Ad.Cfg.pr i] z, apq_smul']

theorem act_sub (i : X.I) (g : gen Ω) (x y : Vc i) : act i g (x - y) = act i g x - act i g y :=
  apq_sub' ..

/-- Coefficients approximating a target. -/
theorem exists_coef {i : X.I} {J : Type*} [Fintype J] {w : J → Vc i} {e o σ E : ℤ} {D' : ℤ}
    {κ : ℕ} {τ T : Vc i} (hw : ∀ l, w l ∈ (cp i).lat.F 0) (hsp : _root_.Calculus.Ad.Spans (cp i).lat w e)
    (hD : DvdPow (_root_.Calculus.Ad.Cfg.pr i) D' κ) (hτ : (cp i).Loc τ) (hσ : Dp σ τ) (hσ' : ¬ Dp (σ + 1) τ)
    (hE : E ≤ o + (σ + mf i)) (hT : T ∈ (cp i).lat.F (o + (σ + e + X.c) + κ)) :
    ∃ r : J → ℚ_[_root_.Calculus.Ad.Cfg.pr i], (∀ l, Ds 0 (r l)) ∧ ∀ z : J → ℤ, (∀ l, Ds (mf i) (r l - (z l : ℚ_[_root_.Calculus.Ad.Cfg.pr i]))) →
      T - ∑ l, mval i D' o τ (w l) (z l) ∈ (cp i).lat.F E := by
  obtain ⟨T₁, h₁, rfl⟩ := hD.div hT
  obtain ⟨T₃, h₃, e₃⟩ := (gd i).exists_div (cp i) (j := e) hτ hσ'
    (sc_mem' (i := -o) (k := σ + e + X.c) h₁ (by omega))
  obtain ⟨r, hr, rfl⟩ := hsp 0 T₃ (by rwa [zero_add])
  refine ⟨r, hr, fun z hz => ?_⟩
  have eT : T₁ = sc o (τ * ∑ l, r l • w l) := by rw [e₃, sc_sc_neg]
  have key : D' • T₁ - ∑ l, mval i D' o τ (w l) (z l) =
      D' • sc o (τ * ∑ l, (r l - (z l : ℚ_[_root_.Calculus.Ad.Cfg.pr i])) • w l) := by
    simp only [mval, eT, ← smul_sum, ← sc_sum, ← mul_sum, ← smul_sub, ← sc_sub, ← mul_sub,
      ← sum_sub_distrib, sub_smul, Int.cast_smul_eq_zsmul]
  rw [key]
  refine zsmul_mem (F_le (Calculus.LieLat.sc_mem (hτ.mul_F hσ (sum_mem fun l _ => ?_) le_rfl) o) hE) _
  exact mk_F (Submodule.smul_mem _ _ (F_V (hw l))) (ds_smul_dp (hz l) (F_dp (hw l))) (by omega)

variable {N : ℕ} (W : X.S.Summer N)

/-- The elements of the first window. -/
abbrev win (Dd : Dirs X) (y : ℤ → gen Ω) (z : Fin M.𝔤.D → ℤ) : gen Ω :=
  sumF W fun l => Dd.g l * y (z l) * (Dd.g l)⁻¹

/-- A realized progression fills a window. -/
theorem fills_win (Dd : Dirs X) (hN : M.𝔤.D ≤ N) {C : Finset X.I} (hC : C ⊆ Dd.C)
    (hthin : Thin C) {y : ℤ → gen Ω} (hy : ∀ z, y z ∈ X.S.H) {D' : ℤ} {κ : ℕ}
    (hD : ∀ i : X.I, DvdPow (_root_.Calculus.Ad.Cfg.pr i) (W.D * D') κ) {o σ α E : X.I → ℤ} {τ : ∀ i : X.I, Vc i}
    (hτ : ∀ i ∈ C, (cp i).Loc (τ i) ∧ Dp (σ i) (τ i) ∧ ¬ Dp (σ i + 1) (τ i))
    (hnum : ∀ i ∈ C, o i + (σ i + Dd.e i + X.c) + κ ≤ α i ∧ α i ≤ E i ∧ E i ≤ mf i ∧
      E i ≤ o i + (σ i + mf i))
    (hy' : ∀ z, ∀ i ∈ C, _root_.Calculus.Ad.Cfg.lg i (y z) - mval i D' (o i) (τ i) (x0 i Dd.b (Dd.v i)) z ∈
      (cp i).lat.F (E i)) :
    X.S.Fills (Set.range (win W Dd y)) C α E := fun T hT => by
  have hx0 : ∀ i ∈ C, x0 i Dd.b (Dd.v i) ∈ (cp i).lat.F 0 := fun i hi => x0_mem (Dd.mem i (hC hi))
  obtain ⟨r, hr⟩ := choose_if (Q := (· ∈ C)) (α := fun i => Fin M.𝔤.D → ℚ_[_root_.Calculus.Ad.Cfg.pr i])
    (P := fun i r => (∀ l, Ds 0 (r l)) ∧ ∀ z : Fin M.𝔤.D → ℤ, (∀ l, Ds (mf i) (r l - (z l : ℚ_[_root_.Calculus.Ad.Cfg.pr i]))) →
      T i - ∑ l, mval i (W.D * D') (o i) (τ i) (act i (Dd.g l) (x0 i Dd.b (Dd.v i))) (z l) ∈
        (cp i).lat.F (E i)) fun i hi =>
    exists_coef (fun l => conj_F _ i (hx0 i hi)) (Dd.span i (hC hi)) (hD i) (hτ i hi).1
      (hτ i hi).2.1 (hτ i hi).2.2 (hnum i hi).2.2.2 (F_le (hT i hi) (hnum i hi).1)
  choose z hz using fun l => approx_thin hthin mf (fun i => r i l) fun i hi => (hr i hi).1 l
  refine ⟨win W Dd y z, ⟨z, rfl⟩, sumF_mem W fun l => conj_mem _ (hy _), fun i hi => ?_⟩
  have h1 := lg_sumF W (ι := Fin M.𝔤.D) (by simpa using hN)
    (y := fun l => Dd.g l * y (z l) * (Dd.g l)⁻¹) (fun l => conj_mem _ (hy _))
    (hnum i hi).2.2.1
    (fun l => mval i D' (o i) (τ i) (act i (Dd.g l) (x0 i Dd.b (Dd.v i))) (z l)) fun l => by
      rw [← act_mval _ _ _ (hτ i hi).1 (F_V (hx0 i hi)), lg_conj _ (hy _)]
      change act i _ _ - _ ∈ _
      rw [← act_sub]; exact conj_F _ i (hy' _ i hi)
  have h2 := (hr i hi).2 z fun l => hz l i hi
  rw [show ∑ l, mval i (W.D * D') (o i) (τ i) (act i (Dd.g l) (x0 i Dd.b (Dd.v i))) (z l) =
    W.D • ∑ l, mval i D' (o i) (τ i) (act i (Dd.g l) (x0 i Dd.b (Dd.v i))) (z l) by
      simp only [mval, smul_sum, smul_smul]] at h2

  have h3 := F_trans h2 (F_symm h1)
  exact ⟨by simpa using sub_mem (hT i hi) (F_le h3 (hnum i hi).2.1), h3⟩

/-- Extending a window by repeated shifts of the whole window. -/
theorem extend (Dd : Dirs X) (hN : M.𝔤.D + M.𝔤.D ≤ N) {C : Finset X.I} (hC : C ⊆ Dd.C)
    {A : Set (gen Ω)} {B : ℕ} (hw : ∀ l, Dd.w l ∈ ball A B) {α E : X.I → ℤ}
    (hF : X.S.Fills (ball A B) C α E)
    (hnum : ∀ i ∈ C, dp X.na i ≤ α i ∧ Dd.e i + X.c + 9 ≤ dp X.na i ∧
      α i + (Dd.v i + (Dd.e i + X.c) + W.κ i) ≤ E i ∧ E i ≤ mf i) (l : ℕ) :
    X.S.Fills (ball A ((3 * W.len + 2) ^ l * B)) C α
      fun i => min (E i + l * Dd.v i) (mf i) := by
  induction l with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
    exact hF.weaken fun i _ => min_le_left _ _
  | succ l ih =>
    have hv0 : ∀ i ∈ C, 0 ≤ Dd.v i := fun i hi => (dp_nonneg _ i).trans (Dd.hv i (hC hi))
    have hle : ∀ i ∈ C, E i ≤ min (E i + l * Dd.v i) (mf i) := fun i hi =>
      le_min (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hv0 i hi))) (hnum i hi).2.2.2
    have hmono : ∀ i ∈ C, min (E i + l * Dd.v i) (mf i) ≤
        min (E i + (l + 1 : ℕ) * Dd.v i) (mf i) := fun i hi => by
      have := hv0 i hi; push_cast
      exact min_le_min_right _ (by linarith)
    have hstep := W.fills_shift (w := Dd.w) (v := Dd.v) (e := fun i => Dd.e i + X.c)
      (s' := fun i => α i + (Dd.v i + (Dd.e i + X.c) + W.κ i))
      (E' := fun i => min (E i + (l + 1 : ℕ) * Dd.v i) (mf i)) hN Dd.wH ih
      (fun i hi => Dd.hv i (hC hi)) (fun i hi => Dd.fam (hC hi))
      (fun i hi => Dd.genMod (hC hi) (hnum i hi).2.1 _ _)
      (fun i hi => ⟨le_rfl, ((hnum i hi).2.2.1.trans (hle i hi)).trans (hmono i hi)⟩)
      fun i hi => ⟨by
        have := hv0 i hi; push_cast
        rcases min_choice (E i + l * Dd.v i) (mf i) with h | h <;> rw [h]
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith), min_le_right _ _⟩
    refine (ih.mul hstep (fun i hi => (hnum i hi).1) (fun i hi => ?_)
      fun i hi => (hnum i hi).2.2.1.trans (hle i hi)).subset ?_
    · have := hv0 i hi; have := Dd.e0 i (hC hi); omega
    · rintro _ ⟨u, hu, u', hu', rfl⟩
      have h1 : B ≤ (3 * W.len + 2) ^ l * B := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      refine ball_le (ball_mul hu (W.shift_subset_ball (fun j => ball_le (hw j) h1) subset_rfl hu'))
        ?_
      rw [pow_succ]
      linarith


/-- Deepening. -/
theorem deepen' {A : Set (gen Ω)} {B nz : ℕ} {C : Finset X.I} (hna : X.na ≤ nz) (h4 : 4 ≤ nz)
    (hF : X.S.Fills (ball A B) C (dp nz) fun i => 3 * dp nz i) :
    Fl A ((1 + 4 * (dec M.𝔤).J) ^ (8 * X.T) * B) C (dp nz) X.S.m := by
  choose f hf hg using fun i : X.I => (gd i).gen (cp i)
  refine Fl.of (Sys.deepen (S := X.S) (χ := fun _ => X.c) f (8 * X.T) hF
    (fun i _ => dp_mono hna i) (fun i _ => ⟨Nat.cast_nonneg _, ?_⟩) (fun i _ => ?_)
    (fun i _ => hf i) fun i _ => hg i) ball_ball
  · have h1 := c_le_dp (le_refl 1) i
    have h2 := dp_mono h4 i
    rw [show dp 4 i = 4 * dp 1 i from dp_mul 4 1 i] at h2
    change 4 * ((X.c : ℤ) + 8) ≤ _
    omega
  · have h1 := mf_le_dp (le_refl _) i
    rw [dp_mul, show dp X.T i = X.T * dp 1 i by rw [← dp_mul, mul_one]] at h1
    have h2 := dp_mono h4 i
    rw [show dp 4 i = 4 * dp 1 i from dp_mul 4 1 i] at h2
    have h3 := dp_nonneg 1 i
    have h5 : dp 1 i ≤ dp nz i / 4 := by omega
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℤ) ≤ 8 * X.T by positivity)
    change (mf i : ℤ) ≤ _
    push_cast at h1 ⊢
    linarith


end

end StrongApprox.Lc
