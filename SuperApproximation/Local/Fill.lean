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

public import SuperApproximation.Local.Realize
public import SuperApproximation.Local.Window
public import SuperApproximation.Local.Selection

/-!
# From a progression of scalars to a filled window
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

/-- The depths of the local construction, in units. -/
structure LP where
  D : ℕ
  s : ℕ
  nb : ℕ
  n₂ : ℕ
  nb' : ℕ

namespace LP
variable (Q : LP)

def na : ℕ := 2 * Q.D + 4
def sl : ℕ := 2 * Q.n₂ + 2
def ng : ℕ := 2 * Q.D + Q.sl + (Q.nb + 1) + (2 * Q.D + 2) + 1
def nz : ℕ := Q.n₂ * (Q.s + 1) + (Q.nb + 1) + Q.nb' + Q.na
/-- The length of the words. -/
def len (l s mx J T : ℕ) : ℕ :=
  (1 + 4 * J) ^ (8 * T) * ((3 * l + 2) ^ (3 * Q.nz) * (l * (1 + l * rlen l s mx Q.n₂ 2 + 1) + 4))

/-- The arithmetic of the depths, with `x₁ = D t`, `x₂ = nb t`, `x₃ = nb' t`, `x₄ = n₂ t`,
`x₅ = n₂ (s + 1) t`. -/
theorem arith {t c κ kk nj ns nv v e σ β m x₁ x₂ x₃ x₄ x₅ a sl g z : ℤ}
    (hc : 0 ≤ c) (ht : c + 16 ≤ t) (hκ : 0 ≤ κ) (hκt : κ ≤ t) (hkk : kk ≤ t)
    (h1 : 0 ≤ x₁) (h2 : 0 ≤ x₂) (h3 : 0 ≤ x₃) (h4 : 0 ≤ x₄) (h5 : 0 ≤ x₅)
    (ha : a = 2 * x₁ + 4 * t) (hsl : sl = 2 * x₄ + 2 * t)
    (hg : g = 2 * x₁ + sl + (x₂ + t) + (2 * x₁ + 2 * t) + t) (hz : z = x₅ + (x₂ + t) + x₃ + a)
    (hnj : -(2 * x₄) ≤ nj) (hnj' : nj ≤ ns) (hns : 0 ≤ ns) (hns' : ns ≤ x₅)
    (hv : a ≤ v) (hv' : v < x₂ + t) (he : 0 ≤ e) (he' : e ≤ 2 * x₁)
    (hσ : 0 ≤ σ) (hgap : σ + g ≤ β) (hβ : β ≤ x₃) (hm : 3 * z ≤ m) (hnv : 3 * z ≤ nv) :
    (nj + v + (σ + e + c) + kk ≤ nj + v + σ + e + sl ∧ nj + v + σ + e + sl ≤ nj + v + β ∧
        nj + v + β ≤ m ∧ nj + v + β ≤ nj + v + (σ + m)) ∧
      (a ≤ nj + v + σ + e + sl ∧ e + c + 9 ≤ a ∧
        nj + v + σ + e + sl + (v + (e + c) + κ) ≤ nj + v + β ∧ nj + v + β ≤ m) ∧
      nj + v + σ + e + sl ≤ z ∧ 3 * z ≤ nj + v + β + nv ∧ 3 * z ≤ m := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, hm⟩ <;> omega
end LP

variable {X : Cfg M} {f : Fin M.𝔤.r} (P : CPoly f) {N : ℕ} (W : X.S.Summer N)
  (h : Fin (P.s + 1) → gen Ω)

theorem lg_rex' {n₂ n₃ : ℕ} (hn : P.nw ≤ N) (hn₃ : 2 * n₃ ≤ N) {i : X.I} (hi : (cp i).i = f)
    {b : gen Ω} (hb : b ∈ X.S.H) (Ex : SEx (gen Ω) n₂ n₃) {j v β E : ℤ} {τ : Vc i} {z : ℤ}
    (hτ : (cp i).Loc τ) (hEx : (cp i).Loc (Ex.ev (cp i).e (nsc P h (fun _ => j) i)))
    (hsp : Dp β (Ex.ev (cp i).e (nsc P h (fun _ => j) i) - z • τ))
    (hv : _root_.Calculus.Ad.Cfg.lg i b ∈ (cp i).lat.F v) (hE : E ≤ n₂ * j + v + β) (hE' : E ≤ mf i) :
    _root_.Calculus.Ad.Cfg.lg i (rex P W h b Ex) - mval i (W.D ^ (n₂ + 1)) (n₂ * j + v) τ (x0 i b v) z ∈
      (cp i).lat.F E := by
  have h1 := F_le (lg_rex P W h hn hn₃ hi hb Ex) hE'
  have e1 : Ex.ev (cp i).e (xi P h i) * _root_.Calculus.Ad.Cfg.lg i b =
      sc (n₂ * j + v) (Ex.ev (cp i).e (nsc P h (fun _ => j) i) * x0 i b v) := by
    have : xi P h i = fun g => sc j (nsc P h (fun _ => j) i g) := by
      funext g; rw [nsc, sc_sc_neg]
    rw [this, ev_sc, sc_mul, x0, mul_sc, sc_sc, add_neg_cancel_right]
  rw [e1] at h1
  refine F_trans h1 ?_
  have hτz : (cp i).Loc (z • τ) := by
    rw [← Int.cast_smul_eq_zsmul ℚ_[_root_.Calculus.Ad.Cfg.pr i]]; exact hτ.smul _
  have e2 : τ * z • x0 i b v = (z • τ) * x0 i b v := by
    rw [← Int.cast_smul_eq_zsmul ℚ_[_root_.Calculus.Ad.Cfg.pr i] z τ, ← Int.cast_smul_eq_zsmul ℚ_[_root_.Calculus.Ad.Cfg.pr i] z (x0 i b v),
      mul_smul_comm, smul_mul_assoc]
  rw [mval, e2, ← smul_sub, ← sc_sub, ← sub_mul]
  exact zsmul_mem (F_le (Calculus.LieLat.sc_mem
    ((hEx.sub hτz).mul_F hsp (x0_mem hv) (add_zero β).ge) _) hE) _

theorem loc_lprod {i : X.I} (L : List (Vc i)) (hL : ∀ x ∈ L, (cp i).Loc x) :
    (cp i).Loc (lprod (cp i).e L) := by
  induction L with
  | nil => exact (cp i).loc_e
  | cons x L ih =>
    exact (hL x List.mem_cons_self).mul (ih fun y hy => hL y (List.mem_cons_of_mem _ hy))

theorem loc_ev {i : X.I} {n₂ n₃ : ℕ} (Ex : SEx (gen Ω) n₂ n₃) {ξ : gen Ω → Vc i}
    (hξ : ∀ g, (cp i).Loc (ξ g)) : (cp i).Loc (Ex.ev (cp i).e ξ) := by
  have key : ∀ a : Fin n₃ → Fin n₂ → gen Ω, (cp i).Loc (SEx.sp (cp i).e ξ a) := fun a =>
    Loc.sum _ _ fun l _ => loc_lprod _ fun x hx => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx; exact hξ _
  exact (key _).sub (key _)

/-- The window filled from a progression. -/
theorem fill_of_prog (Q : LP) {n₃ κ : ℕ} (hQD : Q.D = M.𝔤.D) (hQs : P.s ≤ Q.s) (hna : X.na = Q.na) (hT : 3 * Q.nz ≤ X.T)
    (ht : ∀ i : X.I, (Q.n₂ + 2) * κ + P.loss ≤ t i)
    (hn : P.nw ≤ N) (hn₃ : 2 * n₃ ≤ N) (hD : M.𝔤.D + M.𝔤.D ≤ N) (hκ : ∀ i, W.κ i = κ)
    {A : Finset (gen Ω)} (hh : ∀ k, k ≠ 0 → h k ∈ (A : Set (gen Ω))) (Dd : Dirs X)
    (hb : Dd.b ∈ ball (A : Set (gen Ω)) 2) (hg : ∀ l, Dd.g l ∈ (A : Set (gen Ω)))
    {C : Finset X.I} (hC : C ⊆ Dd.C) (hthin : Thin C) (hf : ∀ i ∈ C, (cp i).i = f)
    (hve : ∀ i ∈ C, Dd.v i < dp (Q.nb + 1) i ∧ Dd.e i ≤ dp (2 * M.𝔤.D) i)
    {j : X.I → ℤ} (hj : ∀ i ∈ C, Nrm P h i (j i))
    (G : Prog A (nsc P h j) Q.n₂ n₃ Q.ng Q.nb' C) :
    Fl (A : Set (gen Ω)) (Q.len W.len P.s P.mx (dec M.𝔤).J X.T) C (dp Q.nz) X.S.m := by
  let o : X.I → ℤ := fun i => Q.n₂ * j i + Dd.v i
  let α : X.I → ℤ := fun i => o i + G.σ i + Dd.e i + dp Q.sl i
  let E : X.I → ℤ := fun i => o i + G.β i
  have hdv : ∀ i : X.I, DvdPow (_root_.Calculus.Ad.Cfg.pr i) (W.D * W.D ^ (Q.n₂ + 1)) (κ + κ * (Q.n₂ + 1)) := fun i => by
    have := W.dvd i
    rw [hκ i] at this
    exact this.mul (this.pow _)
  have hnz : Q.na ≤ Q.nz := by unfold LP.nz; omega
  have h4 : 4 ≤ Q.nz := by unfold LP.nz LP.na; omega
  have num : ∀ i ∈ C,
      (o i + (G.σ i + Dd.e i + X.c) + (κ + κ * (Q.n₂ + 1) : ℕ) ≤ α i ∧ α i ≤ E i ∧
        E i ≤ mf i ∧ E i ≤ o i + (G.σ i + mf i)) ∧
      (dp X.na i ≤ α i ∧ Dd.e i + X.c + 9 ≤ dp X.na i ∧
        α i + (Dd.v i + (Dd.e i + X.c) + W.κ i) ≤ E i ∧ E i ≤ mf i) ∧
      α i ≤ dp Q.nz i ∧ 3 * dp Q.nz i ≤ E i + (3 * Q.nz : ℕ) * Dd.v i ∧
        3 * dp Q.nz i ≤ mf i := fun i hi => by
    have a1 := ht i
    have a1' : κ + κ * (Q.n₂ + 1) ≤ t i := by
      rw [show κ + κ * (Q.n₂ + 1) = (Q.n₂ + 2) * κ by ring]; omega
    have a1'' : κ ≤ t i := le_trans (Nat.le_add_right _ _) a1'
    have a3 : (X.c + 16 : ℤ) ≤ t i := by exact_mod_cast t_ge i
    have a2 : dp 1 i = t i := by rw [dp_def]; simp
    have b1 := (hj i hi).1
    have b2 := (hj i hi).2.1
    have b3 : (P.loss : ℤ) ≤ t i := by exact_mod_cast le_trans (Nat.le_add_left _ _) a1
    have b4 : -((Q.n₂ : ℤ) * (2 * t i)) ≤ Q.n₂ * j i := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have b5 : -(2 * dp Q.n₂ i) ≤ Q.n₂ * j i := by rw [dp_def]; linarith
    have b6 : (Q.n₂ : ℤ) * j i ≤ Q.n₂ * dp (P.s + 1) i := mul_le_mul_of_nonneg_left (by
      rw [dp_add]; linarith) (Nat.cast_nonneg _)
    have b7 : (Q.n₂ : ℤ) * dp (P.s + 1) i ≤ dp (Q.n₂ * (Q.s + 1)) i := by
      rw [dp_mul Q.n₂]
      exact mul_le_mul_of_nonneg_left (dp_mono (Nat.succ_le_succ hQs) i) (Nat.cast_nonneg _)
    have c1 := Dd.hv i (hC hi)
    obtain ⟨c3, c4⟩ := hve i hi
    have c6 := G.gap i hi
    have c7 := G.βle i hi
    have d4 : 3 * dp Q.nz i ≤ mf i := by
      have := dp_le_mf hT i; rw [dp_mul 3] at this; exact_mod_cast this
    have d9 : 3 * dp Q.nz i ≤ (3 * Q.nz : ℕ) * Dd.v i := by
      have : dp 1 i ≤ Dd.v i := le_trans (dp_mono X.hna i) c1
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (3 * Q.nz) (α := ℤ))
      rw [← dp_mul, mul_one, dp_mul 3] at this; exact_mod_cast this
    rw [dp_add, a2] at c3
    rw [dp_mul 2, ← hQD] at c4
    push_cast at c4
    have e1 : dp X.na i = 2 * dp Q.D i + 4 * t i := by
      rw [hna]; simp only [dp_def, LP.na]; push_cast; ring
    have e2 : dp Q.sl i = 2 * dp Q.n₂ i + 2 * t i := by
      simp only [dp_def, LP.sl]; push_cast; ring
    have e3 : dp Q.ng i = 2 * dp Q.D i + dp Q.sl i + (dp Q.nb i + t i) +
        (2 * dp Q.D i + 2 * t i) + t i := by
      simp only [dp_def, LP.ng]; push_cast; ring
    have e4 : dp Q.nz i = dp (Q.n₂ * (Q.s + 1)) i + (dp Q.nb i + t i) + dp Q.nb' i +
        dp X.na i := by
      rw [hna]; simp only [dp_def, LP.nz]; push_cast; ring
    rw [hκ i]
    have f1 : (κ : ℤ) ≤ t i := Int.ofNat_le.2 a1''
    have f2 : ((κ + κ * (Q.n₂ + 1) : ℕ) : ℤ) ≤ t i := Int.ofNat_le.2 a1'
    have f3 : (0 : ℤ) ≤ Q.n₂ * dp (P.s + 1) i := mul_nonneg (Nat.cast_nonneg _) (dp_nonneg _ _)
    exact LP.arith (x₁ := dp Q.D i) (x₂ := dp Q.nb i) (x₃ := dp Q.nb' i) (x₄ := dp Q.n₂ i)
      (x₅ := dp (Q.n₂ * (Q.s + 1)) i) (Nat.cast_nonneg _) a3 (Nat.cast_nonneg _) f1
      f2 (dp_nonneg _ _) (dp_nonneg _ _) (dp_nonneg _ _) (dp_nonneg _ _)
      (dp_nonneg _ _) e1 e2 e3 e4 b5 b6 f3
      b7 c1 c3 (Dd.e0 i (hC hi)) c4 (G.σ0 i hi) c6 c7 d4 d9
  have hwin := fills_win W Dd (by omega) hC hthin (y := fun z => rex P W h Dd.b (G.E z))
    (fun z => rex_mem P W h Dd.bH _) hdv (o := o) (α := α) (E := E)
    (fun i hi => ⟨G.loc i hi, G.dpσ i hi, G.ndp i hi⟩) (fun i hi => (num i hi).1)
    fun z i hi => lg_rex' P W h hn hn₃ (hf i hi) Dd.bH (G.E z) (G.loc i hi)
      (loc_ev _ fun g => (loc_xi P h (hf i hi) g).sc _) (G.spec z i hi) (Dd.mem i (hC hi))
      le_rfl (num i hi).1.2.2.1
  let B := W.len * (1 + W.len * rlen W.len P.s P.mx Q.n₂ 2 + 1) + 4
  have hwin' : X.S.Fills (ball (A : Set (gen Ω)) B) C α E := hwin.subset (by
    rintro _ ⟨z, rfl⟩
    exact ball_le (sumF_ball W fun l => ball_conj (ball_of_mem (hg l))
      (rex_ball P W h hh hb (G.all (z l)))) (Nat.le_add_right _ _))
  have hext := extend W Dd hD hC (fun l => ball_le (Dd.w_ball hb hg l) (Nat.le_add_left _ _))
    hwin' (fun i hi => (num i hi).2.1) (3 * Q.nz)
  have hF : X.S.Fills (ball (A : Set (gen Ω)) ((3 * W.len + 2) ^ (3 * Q.nz) * B)) C (dp Q.nz)
      fun i => 3 * dp Q.nz i :=
    hext.mono subset_rfl subset_rfl (fun i hi => (num i hi).2.2.1)
      (fun i hi => le_min (num i hi).2.2.2.1 (num i hi).2.2.2.2) fun i hi => by
        have := dp_nonneg Q.nz i
        exact le_trans (by linarith) (le_min (num i hi).2.2.2.1 (num i hi).2.2.2.2)
  have hfin := deepen' (show X.na ≤ Q.nz by rw [hna]; exact hnz) h4 hF
  unfold LP.len
  exact hfin

end

end StrongApprox.Lc
