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

public import SuperApproximation.Local.Dirs
public import SuperApproximation.Gluing.Section

/-!
# The common shift and one round of the gluing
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

/-- The depths of the gluing, in units. -/
structure Par where
  na : ℕ
  nz : ℕ
  /-- The number of directions. -/
  D : ℕ
  /-- The length of the chains. -/
  R : ℕ
  /-- The ratio between the tolerance and the depth. -/
  Mg : ℕ

namespace Par
variable (P : Par)

/-- The depth used for spreading. -/
def γ : ℕ := P.na + P.nz + P.R + 3
/-- The depth of the carrier of the common shift. -/
def b₀ : ℕ := P.na + 2 * P.D + 1
/-- The tolerance at depth `ζ`. -/
def k (ζ : ℕ) : ℕ := (P.Mg + 1) * (ζ + 1)
/-- The cost of one shift. -/
def nv : ℕ := P.k P.b₀ + 1 + 2 * P.D + 1 + 1
/-- The depth reached by spreading. -/
def η (ζ : ℕ) : ℕ := P.k ζ + 6 + (P.R + 2) * P.γ
/-- The number of shifts. -/
def l (ζ : ℕ) : ℕ := P.η ζ / P.b₀ + 1
/-- The depth after one round. -/
def nxt (ζ : ℕ) : ℕ := P.η ζ + (ζ + P.l ζ * P.nv)
/-- The depth after `r` rounds. -/
def Z : ℕ → ℕ
  | 0 => P.b₀
  | r + 1 => P.nxt (Z r)

theorem le_k (ζ : ℕ) : ζ ≤ P.k ζ := (Nat.le_succ ζ).trans (Nat.le_mul_of_pos_left _ P.Mg.succ_pos)
theorem na_le_b₀ : P.na ≤ P.b₀ := by unfold b₀; omega
theorem η_le (ζ : ℕ) : P.η ζ ≤ P.l ζ * P.b₀ := by
  have : 0 < P.b₀ := by unfold b₀; omega
  rw [l, mul_comm]; exact (Nat.lt_mul_div_succ _ this).le
theorem k_le_nxt (ζ : ℕ) : P.k ζ + 6 ≤ P.nxt ζ := by unfold nxt η; omega
theorem le_nxt (ζ : ℕ) : ζ ≤ P.nxt ζ := by unfold nxt; omega
theorem Z_mono {r r' : ℕ} (h : r ≤ r') : P.Z r ≤ P.Z r' :=
  monotone_nat_of_le_succ (f := P.Z) (fun r => P.le_nxt (P.Z r)) h
theorem b₀_le_Z (r : ℕ) : P.b₀ ≤ P.Z r := P.Z_mono (Nat.zero_le r)
end Par

variable {X : Cfg M} {N : ℕ} (W : X.S.Summer N)

/-- The exact sums with uniform loss. -/
def summer {k : ℕ} (w : Calculus.SumWord N k) (ha : ∀ i : X.I, (w.a₀ : ℤ) ≤ dp X.na i)
    (hm : ∀ i : X.I, (mf i : ℤ) ≤ k * dp X.na i) (hd : ∀ i : X.I, DvdPow (_root_.Calculus.Ad.Cfg.pr i) w.D X.c) :
    X.S.Summer N :=
  { w.summer X.S ha (fun i => by simpa [Comp.lat] using hm i) with
    κ := fun _ => X.c
    dvd := hd }

theorem dp_le_dp {a b : ℕ} (h : a ≤ b) (i : X.I) : dp a i ≤ dp b i := dp_mono h i

/-- The common shift. -/
structure Shf (X : Cfg M) (P : Par) (A : Set (gen Ω)) where
  Dd : Dirs X
  ball : ∀ j, Dd.w j ∈ ball A 4
  deep : ∀ i ∈ Dd.C, dp P.b₀ i ≤ Dd.v i
  v_le : ∀ i ∈ Dd.C, Dd.v i ≤ dp (P.k P.b₀ + 1) i
  e_le : ∀ i ∈ Dd.C, Dd.e i ≤ dp (2 * P.D) i

variable (P : Par)

theorem exists_shf (hna : X.na = P.na) (hD : M.𝔤.D = P.D) {A B' : Set (gen Ω)} {ϑ : ℝ}
    (hB : Picks (X := X) B' (P.k P.b₀) ϑ) (hBm : B' ⊆ M.ker (X.mod P.b₀))
    (hBA : B' ⊆ ball A 2) (hA : Picks (X := X) A 1 ϑ) :
    ∃ Sh : Shf X P A, wt (univ : Finset X.I) ≤ wt Sh.Dd.C + (P.D + 1) * ϑ := by
  have hle : M.ker (X.mod P.b₀) ≤ X.S.H := mod_le (hna ▸ P.na_le_b₀)
  obtain ⟨Dd, hb, hg, -, hw, hv⟩ := exists_dirs hB (fun g hg => hle (hBm hg)) hA univ
  rw [hD] at hw hv
  refine ⟨⟨Dd, fun j => Dd.w_ball (hBA hb) hg j, fun i hi => ?_, fun i hi => (hv i hi).1.le,
    fun i hi => (hv i hi).2⟩, by change _ ≤ wt Dd.C + _; linarith⟩

  by_contra h
  exact Dd.nmem i hi (F_le (lg_mem_mod Dd.bH (hBm hb) i) (by omega))

namespace Shf
variable {P} {A : Set (gen Ω)} (Sh : Shf X P A)

theorem iter_deep (hna : X.na = P.na) (hN : M.𝔤.D + M.𝔤.D ≤ N) {Y : Set (gen Ω)}
    (hY : Y ⊆ X.S.H) (l : ℕ) (hl : l * P.b₀ ≤ X.T) :
    W.shiftIter Sh.Dd.w Y l ⊆ dg Sh.Dd.C (dp (l * P.b₀)) := by
  induction l with
  | zero => exact fun g hg => mem_dg (hY hg) fun i _ => (at_base (hY hg) i).le (by simpa [dp] using dp_nonneg X.na i)
  | succ l ih =>
    rintro _ ⟨y, hy, rfl⟩
    have hl' : l * P.b₀ ≤ X.T := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ l)) hl
    have ih := ih hl'
    have hb : X.na ≤ P.b₀ := hna ▸ P.na_le_b₀
    have e : ∀ i : X.I, dp ((l + 1) * P.b₀) i = dp P.b₀ i + dp (l * P.b₀) i := fun i => by
      rw [← dp_add]; congr 1; ring
    exact W.diff_mem_deep hN Sh.Dd.wH (fun j => dg_H (ih (hy j))) (fun i _ => dp_mono hb i)
      (fun i _ => ⟨dp_mono (hb.trans (Nat.le_mul_of_pos_left _ l.succ_pos)) i, (e i).le,
        dp_le_mf hl i⟩)
      (fun i hi j => F_le (Sh.Dd.fam hi j) (Sh.deep i hi))
      fun i hi j => dg_at (ih (hy j)) hi

theorem iter_fills (hna : X.na = P.na) (hN : M.𝔤.D + M.𝔤.D ≤ N) (hκ : ∀ i, W.κ i ≤ X.c)
    {Y : Set (gen Ω)} {C : Finset X.I} (hC : C ⊆ Sh.Dd.C) (hY : Y ⊆ X.S.H) {ζ : ℕ}
    (hF : X.S.Fills Y C (dp ζ) X.S.m) (l : ℕ) (hl : ζ + l * P.nv ≤ X.T) :
    X.S.Fills (W.shiftIter Sh.Dd.w Y l) C (dp (ζ + l * P.nv)) X.S.m := by
  have e : ∀ i : X.I, dp (ζ + l * P.nv) i = dp ζ i + l * dp P.nv i := fun i => by
    rw [dp_add, dp_mul]
  have num : ∀ i ∈ Sh.Dd.C, Sh.Dd.e i + X.c + 8 + 1 ≤ Sh.Dd.v i ∧

      Sh.Dd.v i + (Sh.Dd.e i + X.c) + W.κ i ≤ dp P.nv i := fun i hi => by
    have h1 := Sh.deep i hi
    have h2 := Sh.v_le i hi
    have h3 := Sh.e_le i hi
    have h4 := c_le_dp (le_refl 1) i
    have h5 := dp_nonneg P.na i
    have h6 : (W.κ i : ℤ) ≤ X.c := by exact_mod_cast hκ i
    have h7 : dp P.b₀ i = dp P.na i + dp (2 * P.D) i + dp 1 i := by
      rw [← dp_add, ← dp_add]; rfl
    have h8 : dp P.nv i = dp (P.k P.b₀ + 1) i + dp (2 * P.D) i + dp 1 i + dp 1 i := by
      rw [← dp_add, ← dp_add, ← dp_add]; rfl
    omega
  obtain ⟨-, h⟩ := W.common_shift (e := fun i => Sh.Dd.e i + X.c) (δ := dp P.nv) hN
    (coe_subset.2 hC) Sh.Dd.wH hY hF Sh.Dd.hv (fun i hi => Sh.Dd.fam hi)
    (fun i hi => Calculus.LieLat.Gen.adSum_all (Sys.base_of_le (S := X.S) (Sh.Dd.hv i hi))
      (Sh.Dd.fam hi) (Sh.Dd.gen hi) (by rw [show (cp i).lat.ω = 8 from rfl]; exact (num i hi).1) _)
    (fun i hi => ⟨(num i hi).2, dp_nonneg _ i⟩) l fun i _ => (e i).ge.trans (dp_le_mf hl i)
  rwa [show dp (ζ + l * P.nv) = fun i : X.I => dp ζ i + l * dp P.nv i from funext e]

end Shf

/-- Spreading a seed. -/
theorem spread' (hna : X.na = P.na) (hR : (dec M.𝔤).R = P.R) (hN : 2 ≤ N)
    (hN' : (dec M.𝔤).J + (dec M.𝔤).J ≤ N) (hκ : ∀ i, W.κ i ≤ X.c) {A : Set (gen Ω)}
    {B L ζ : ℕ} {Q C U : Finset X.I} (hF : Fl A B C (dp P.nz) X.S.m) (hU : U ⊆ C)
    (hT : P.η ζ ≤ X.T) {y : gen Ω} (hyL : y ∈ ball A L) (hy : y ∈ dg Q X.S.m)
    (hsh : ∀ i ∈ U, ¬ At i (dp (P.k ζ + 6) i) y) :
    X.S.Fills (ball A ((3 * W.len + 1) ^ ((dec M.𝔤).R + 1) * (L + B)) ∩ dg Q X.S.m) U
      (dp (P.η ζ)) X.S.m := by
  choose f hf hsp using fun i : X.I => (gd i).spread (cp i)
  have hγa : X.na ≤ P.γ := by rw [hna]; unfold Par.γ; omega
  have hγz : P.nz ≤ P.γ := by unfold Par.γ; omega
  have hγT : P.γ ≤ X.T := le_trans (le_trans (Nat.le_mul_of_pos_left _ (by omega))
    (Nat.le_add_left _ _)) hT
  have e : ∀ i : X.I, dp (P.η ζ) i = dp (P.k ζ + 6) i + ((dec M.𝔤).R + 2) * dp P.γ i :=
    fun i => by rw [hR, Par.η, dp_add, dp_mul]; push_cast; rfl
  have hχ : ∀ i : X.I, (X.c : ℤ) + (W.κ i * (dec M.𝔤).R + W.κ i : ℕ) + (cp i).lat.ω + 1 ≤
      dp P.γ i := fun i => by
    have h1 : (W.κ i * (dec M.𝔤).R + W.κ i : ℕ) ≤ (P.R + 1) * X.c := by
      rw [hR, add_mul, one_mul, mul_comm P.R]; have := Nat.mul_le_mul_right P.R (hκ i)
      have := hκ i; omega
    have h2 : ((P.R + 1) * X.c : ℕ) ≤ (P.R + 1) * t i :=
      Nat.mul_le_mul_left _ (by have := t_ge i; omega)
    have h3 : ((W.κ i * (dec M.𝔤).R + W.κ i : ℕ) : ℤ) ≤ dp (P.R + 1) i :=
      Int.ofNat_le.2 (h1.trans h2)
    have h4 := c_le_dp (le_refl 1) i
    have h5 := dp_mono (show P.R + 1 + 1 ≤ P.γ by unfold Par.γ; omega) i
    rw [dp_add] at h5
    rw [Comp.ω_eq]; omega
  have := W.spread (Q := Q) (U := U) (γ := dp P.γ) (ρ := dp (P.k ζ + 6)) (χ := fun _ => X.c)
    (L := L + B) (A := A) f hN hN'
    (hF.mono le_rfl hU (fun i _ => dp_mono hγz i) (fun _ _ => le_rfl)
      fun i _ => dp_le_mf hγT i)
    (fun _ h => Shared.ball_le (Nat.le_add_left _ _) h.1)
    (Shared.ball_le (Nat.le_add_right _ _) hyL) hy hsh (fun i _ => dp_mono hγa i)
    (fun i _ => hχ i) (fun i _ => (e i).ge.trans (dp_le_mf hT i)) (fun i _ => hf i)
    fun i _ => hsp i
  rwa [show dp (P.η ζ) = fun i : X.I => dp (P.k ζ + 6) i + ((dec M.𝔤).R + 2) * dp P.γ i from
    funext e]

end

end StrongApprox.Gl
