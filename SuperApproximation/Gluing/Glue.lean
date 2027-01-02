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

public import SuperApproximation.Gluing.Seed
public import SuperApproximation.Gluing.Round

/-!
# Gluing the local constructions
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

/-- The length of the words after `r` rounds. -/
def glen (P : Par) (len B₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (3 * len + 1) ^ P.l (P.Z r) * (glen P len B₀ r + 4) +
      (3 * len + 1) ^ (P.R + 1) * (Rnd.slen len (glen P len B₀ r) + B₀)

/-- The data of the gluing for a fixed set `A`. -/
structure GlIn (X : Cfg M) (P : Par) (A : Set (gen Ω)) (B₀ : ℕ) (ϑ θ c₁ : ℝ) (Ig : ℕ) : Prop where
  na : X.na = P.na
  D : M.𝔤.D = P.D
  R : (dec M.𝔤).R = P.R
  T : P.Z Ig ≤ X.T
  ϑ0 : 0 ≤ ϑ
  θ0 : 0 < θ
  c₁0 : 0 ≤ c₁
  pick : Picks (X := X) A 1 ϑ
  pick' : ∀ ζ, P.b₀ ≤ ζ → ζ ≤ P.Z Ig → Picks (X := X) (ball A 2 ∩ M.ker (X.mod ζ)) (P.k ζ) ϑ
  loc : ∀ C : Finset X.I, θ < wt C → ∃ C' ⊆ C, Thin C' ∧ c₁ ≤ wt C' ∧
    Fl A B₀ C' (dp P.nz) X.S.m

variable {X : Cfg M} {N : ℕ} (W : X.S.Summer N) {P : Par} {A : Set (gen Ω)} {B₀ Ig : ℕ}
  {ϑ θ c₁ : ℝ}

/-- The number of arguments of the exact sums. -/
def nsum (𝔤 : Shared.LieModel) : ℕ := 2000 + 2 * 𝔤.D + 2 * (dec 𝔤).J

/-- One round. -/
theorem GlIn.round (I : GlIn X P A B₀ ϑ θ c₁ Ig) (hN : nsum M.𝔤 ≤ N) (hκ : ∀ i, W.κ i ≤ X.c)
    (Sh : Shf X P A) {r : ℕ} (hr : r < Ig) {Q : Finset X.I} (hQ : Q ⊆ Sh.Dd.C)
    (hF : Fl A (glen P W.len B₀ r) Q (dp (P.Z r)) X.S.m) (hθ : θ < wt (Sh.Dd.C \ Q)) :
    ∃ Q' ⊆ Sh.Dd.C, wt Q + (c₁ / 3 - ϑ) / 4 ≤ wt Q' ∧
      Fl A (glen P W.len B₀ (r + 1)) Q' (dp (P.Z (r + 1))) X.S.m := by
  unfold nsum at hN
  set ζ := P.Z r
  set B := glen P W.len B₀ r
  have hT : P.nxt ζ ≤ X.T := (P.Z_mono hr).trans I.T
  have hη : P.η ζ ≤ P.nxt ζ := Nat.le_add_right _ _
  have hs : ζ + P.l ζ * P.nv ≤ P.nxt ζ := Nat.le_add_left _ _
  have hζ : X.na ≤ ζ := I.na ▸ P.na_le_b₀.trans (P.b₀_le_Z r)
  have hζ' : X.na ≤ P.nxt ζ := hζ.trans (P.le_nxt ζ)
  obtain ⟨C, hC, hthin, hw, hF'⟩ := I.loc _ hθ
  obtain ⟨σ⟩ := nonempty_gsec hF
  let R : Rnd X := ⟨Q, ζ, P.k ζ, A, B, hF, σ, hζ, hζ.trans (P.le_k ζ),
    (P.k_le_nxt ζ).trans hT, (P.le_nxt ζ).trans hT⟩
  have hCQ : ∀ i ∈ C, i ∉ Q := fun i hi => (mem_sdiff.1 (hC hi)).2
  obtain ⟨y, U, hU, hwU, hyL, hy, hsh⟩ := R.exists_seed W (by omega) hκ I.ϑ0
    (I.pick' ζ (P.b₀_le_Z r) (P.Z_mono hr.le))
    (fun g hg => mod_le_dg hζ Q hg.2) (fun g hg => hg.1) I.pick hthin hCQ
  have hdis : Disjoint Q U := disjoint_right.2 fun i hi => hCQ i (hU hi)
  have hsp := spread' W P I.na I.R (by omega) (by omega) hκ hF' hU (hη.trans hT) hyL hy hsh
  rw [I.R] at hsp
  have hlb : P.l ζ * P.b₀ ≤ P.l ζ * P.nv := Nat.mul_le_mul_left _ (by
    have := P.le_k P.b₀; unfold Par.nv; omega)
  have hYH : ball A B ∩ X.S.H ⊆ (X.S.H : Set (gen Ω)) := fun _ h => h.2
  have h1 := Sh.iter_fills W I.na (by omega) hκ hQ hYH hF (P.l ζ) (hs.trans hT)
  have h2 := Sh.iter_deep W I.na (by omega) hYH (P.l ζ) ((hlb.trans (Nat.le_add_left _ _)).trans
    (hs.trans hT))
  have hUC : U ⊆ Sh.Dd.C := fun i hi => (mem_sdiff.1 (hC (hU hi))).1
  have h3 := Sys.Fills.glue (ζ := dp (P.nxt ζ)) (η := dp (P.η ζ))
    (h1.mono subset_rfl subset_rfl (fun i _ => dp_mono hs i) (fun _ _ => le_rfl)
      fun i _ => dp_le_mf hT i) hsp
    (disjoint_coe.2 hdis)
    (fun g hg => dg_le hUC (fun i _ => dp_mono (P.η_le ζ) i) (h2 hg))
    (fun _ h => h.2) (fun i _ => ⟨dp_mono hζ' i, dp_le_mf hT i⟩)
    fun i _ => ⟨dp_mono ((hζ.trans (P.le_k ζ)).trans ((Nat.le_add_right _ 6).trans
      (Nat.le_add_right _ _))) i, dp_le_mf (hη.trans hT) i⟩
  rw [← coe_union] at h3
  replace h3 := h3.mono (s' := dp (P.nxt ζ)) subset_rfl subset_rfl (fun i _ => by
    split_ifs
    exacts [le_rfl, dp_mono hη i]) (fun _ _ => le_rfl) fun i _ => dp_le_mf hT i

  refine ⟨Q ∪ U, union_subset hQ hUC, by rw [wt_union hdis]; linarith, Fl.of h3 ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem_ball (W.shiftIter_subset_ball (B := B + 4)
    (fun j => Shared.ball_le (Nat.le_add_left _ _) (Sh.ball j))
    (Y := ball A B ∩ X.S.H) (fun _ h => Shared.ball_le (Nat.le_add_right _ _) h.1) _ ha) hb.1

/-- **Gluing.** Words in `A` fill a window on all but a small part of the weight. -/
theorem GlIn.glue (I : GlIn X P A B₀ ϑ θ c₁ Ig) (hN : nsum M.𝔤 ≤ N) (hκ : ∀ i, W.κ i ≤ X.c)
    (hIg : wt (univ : Finset X.I) < Ig * ((c₁ / 3 - ϑ) / 4)) :
    ∃ Q : Finset X.I, wt (univ : Finset X.I) ≤ wt Q + (P.D + 1) * ϑ + θ ∧
      Fl A (glen P W.len B₀ Ig) Q (dp (P.Z Ig)) X.S.m := by
  obtain ⟨Sh, hSh⟩ := exists_shf P I.na I.D (I.pick' _ le_rfl (P.b₀_le_Z Ig))
    (fun g hg => hg.2) (fun g hg => hg.1) I.pick
  have key : ∀ r ≤ Ig, ∃ Q ⊆ Sh.Dd.C, Fl A (glen P W.len B₀ r) Q (dp (P.Z r)) X.S.m ∧
      (wt (Sh.Dd.C \ Q) ≤ θ ∨ r * ((c₁ / 3 - ϑ) / 4) ≤ wt Q) := by
    intro r
    induction r with
    | zero =>
      exact fun _ => ⟨∅, empty_subset _, fun _ _ => ⟨1, ⟨one_mem_ball, one_mem _⟩, one_mem _,
        fun i hi => absurd hi (notMem_empty i)⟩, Or.inr (by simp)⟩
    | succ r ih =>
      intro hr
      obtain ⟨Q, hQ, hF, h⟩ := ih (Nat.le_of_succ_le hr)
      by_cases hθ : wt (Sh.Dd.C \ Q) ≤ θ
      · refine ⟨Q, hQ, hF.mono ?_ subset_rfl (fun i _ => dp_mono (P.le_nxt _) i)
          (fun _ _ => le_rfl) fun i _ => dp_le_mf ((P.Z_mono hr).trans I.T) i, Or.inl hθ⟩
        exact le_trans (le_trans (Nat.le_add_right _ 4)
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))) (Nat.le_add_right _ _)
      · obtain ⟨Q', hQ', hw, hF'⟩ := I.round W hN hκ Sh hr hQ hF (not_le.1 hθ)
        refine ⟨Q', hQ', hF', Or.inr ?_⟩
        have := h.resolve_left hθ
        push_cast; linarith
  obtain ⟨Q, hQ, hF, h⟩ := key Ig le_rfl
  have h1 := h.resolve_right fun h => (hIg.trans_le (h.trans (wt_mono (subset_univ Q)))).false
  rw [wt_sdiff hQ] at h1
  exact ⟨Q, by linarith, hF⟩

end

end StrongApprox.Gl
