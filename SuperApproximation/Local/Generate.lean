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

public import SuperApproximation.SumProduct.Base
public import SuperApproximation.Nori.Exp
public import SuperApproximation.SumProduct.Adapt

/-!
# Progressions of scalars with a gap depending on the length of products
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

open SumProduct (CardAt LF emb unemb emb_unemb lf_finrank pdeep_of_dp dp_of_pdeep exists_sex' nonempty_prog sum_scaled exists_oneOut)
open SumProduct (PDeep)
open Module (finrank)

variable {X : Cfg M}

theorem gap_arith' {s c ng m t : ℕ} (ht : c ≤ t) (hm : 1 ≤ m) (hng : ng ≤ m) :
    (s + 3 * c + (ng * t : ℕ) : ℤ) ≤ (s + 5 * (m * t) : ℕ) := by
  have h1 : ng * t ≤ m * t := Nat.mul_le_mul_right _ hng
  have h2 : t ≤ m * t := Nat.le_mul_of_pos_left _ hm
  have h3 : s + 3 * c + ng * t ≤ s + 5 * (m * t) := by omega
  exact_mod_cast h3

/-- `SumProduct.exists_prog_card` with the gap obtained from the scale `m` alone. -/
theorem prog_card {D ng m k C₁ C₂ C₃ : ℕ} {δ τ W₀ : ℝ}
    (H : CardAt D 5 δ τ W₀ k C₁ C₂ C₃) (hD : r₀ M.𝔤 ≤ D) (hm : 1 ≤ m) (hng : ng ≤ m) (hk : 2 ≤ k * m) (hC₂ : 0 < C₂)
    {C : Finset X.I} {A : Finset (gen Ω)} {ξ : Sc X} (hC : Thin C) (hW : W₀ ≤ m * wt C)
    (hξ : ∀ i ∈ C, ∀ g ∈ A, (cp i).Loc (ξ i g) ∧ Dp X.c (ξ i g))
    (hM : Many C A ξ (k * m - 2) (δ * k * m * wt C)) :
    ∃ C' ⊆ C, τ * wt C ≤ wt C' ∧ Nonempty (Prog A ξ C₂ C₃ ng (C₁ * m) C') := by
  let ix : Fin #C ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let κ : ∀ j : Fin #C, Comp (_root_.Calculus.Ad.Cfg.pr (ix j).1) M.𝔤 := fun j => cp (ix j).1
  have hsum : ∑ j : Fin #C, ((m * t (ix j).1 : ℕ) : ℝ) * Real.log (_root_.Calculus.Ad.Cfg.pr (ix j).1) = m * wt C := by
    rw [sum_scaled, wt, ← sum_coe_sort C, ← ix.sum_comp]
    rfl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let x : A → ∀ j : Fin #C, LF (κ j) := fun g j => unemb (κ j) (ξ (ix j).1 g)
  have ex : ∀ (g : A) j, emb (κ j) (x g j) = ξ (ix j).1 g := fun g j =>
    emb_unemb _ (hξ _ (ix j).2 g g.2).1
  obtain ⟨J, t₀, s, hJ, hs, hz⟩ := H #C (fun j => _root_.Calculus.Ad.Cfg.pr (ix j).1) (fun j => LF (κ j))
    (fun j => m * t (ix j).1)
    (fun j j' e => ix.injective (Subtype.ext (hC _ (ix j).2 _ (ix j').2 e)))
    (fun j => ((lf_finrank (κ j)).trans (single_le_sum (f := fun i => finrank ℚ (M.𝔤.K i))
      (fun _ _ => Nat.zero_le _) (mem_univ _))).trans hD)
    (fun j => Nat.mul_pos hm (by have := t_ge (ix j).1; omega)) (hsum ▸ hW) A x
    (fun g j => pdeep_of_dp (gd (ix j).1) (by
      rw [ex]; simpa using (hξ _ (ix j).2 g g.2).2))
    (fun B hB => by
      rw [hsum, ← card_map (Function.Embedding.subtype _), ← mul_assoc]
      refine hM _ (fun g hg => ?_) fun g hg => ?_
      · obtain ⟨g', -, rfl⟩ := mem_map.1 hg
        exact g'.2
      · obtain ⟨g', hg', h⟩ := hB ⟨g, hg⟩
        refine ⟨g', mem_map_of_mem _ hg', fun i hi => ?_⟩
        obtain ⟨j, hj⟩ := ix.surjective ⟨i, hi⟩
        obtain rfl : (ix j).1 = i := congrArg Subtype.val hj
        have h1 := dp_of_pdeep (gd (ix j).1) (h j)
        rw [map_sub, ex, ex] at h1
        have h2 : dp (k * m - 2) (ix j).1 + dp 2 (ix j).1 = dp (k * m) (ix j).1 := by
          rw [← dp_add, Nat.sub_add_cancel hk]
        have h3 := t_ge (ix j).1
        rw [dp_def 2] at h2
        rw [← mul_assoc] at h1
        have h1' : Dp (dp (k * m) (ix j).1 - 2 * X.c) (ξ (ix j).1 g - ξ (ix j).1 g') := h1
        push_cast at h2
        exact h1'.mono (by omega))
  obtain ⟨E, hE⟩ := exists_sex' (x := x) (t := t₀) (P := fun _ j y => j ∈ J → PDeep (_root_.Calculus.Ad.Cfg.pr (ix j).1)
      (s j + 5 * (m * t (ix j).1)) y) hz
  let E' : ℤ → SEx (gen Ω) C₂ C₃ := fun z =>
    ⟨fun l l' => (E z).u l l', fun l l' => (E z).w l l'⟩
  let f : Fin #C ↪ X.I := ix.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨J.map f, fun i hi => ?_, ?_, nonempty_prog E'
    (fun z l l' => ⟨((E z).u l l').2, ((E z).w l l').2⟩) fun i hi => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact (ix j).2
  · rw [hsum, sum_scaled] at hJ
    rw [show wt (J.map f) = ∑ j ∈ J, Cfg.u (f j) from sum_map _ _ _]
    refine le_of_mul_le_mul_left ?_ hm'
    rw [mul_left_comm]
    exact hJ
  · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    obtain ⟨-, h2, h3⟩ := hs j hj
    have h4 := t_ge (ix j).1
    have key : ∀ g : A, Dp 0 (ξ (ix j).1 g) ∧ (κ j).Loc (ξ (ix j).1 g) := fun g =>
      ⟨(hξ _ (ix j).2 g g.2).2.mono (by omega), (hξ _ (ix j).2 g g.2).1⟩
    have hb : ((s j + 5 * (m * t (ix j).1) : ℕ) : ℤ) ≤ dp (C₁ * m) (ix j).1 := by
      rw [dp, mul_assoc]
      exact_mod_cast h3
    exact exists_oneOut (κ := κ j) (gd (ix j).1) hC₂ (ξ := ξ (ix j).1) (E := E')
      (fun z l l' => ⟨key _, key _⟩) h2 (gap_arith' (s := s j) (c := X.c) (Nat.le_of_add_right_le h4) hm hng) (dp_nonneg _ _) hb
      fun z => hE z j hj

/-- A generator of progressions whose gap may depend on the length `n₂` of the products. -/
theorem exists_gen (H : SumProduct.SumProdCardC) (M : Model q₀ d Ω) {δ : ℝ} (hδ : 0 < δ)
    (g : ℕ → ℕ) (sl : ℕ) :
    ∃ (n₂ n₃ k nb : ℕ) (ρ L₀ : ℝ), 0 < ρ ∧ 0 ≤ L₀ ∧ 1 ≤ k ∧ sl ≤ k ∧
      ∀ {X : Cfg M} (C : Finset X.I) (A : Finset (gen Ω)) (ξ : Sc X),
        Thin C → L₀ ≤ wt C →
        (∀ i ∈ C, ∀ g ∈ A, (cp i).Loc (ξ i g) ∧ Dp X.c (ξ i g)) →
        Many C A ξ (k + 1) (δ * (k + 3) * wt C) →
        ∃ C' ⊆ C, ρ * wt C ≤ wt C' ∧ Nonempty (Prog A ξ n₂ n₃ (g n₂) nb C') := by
  obtain ⟨τ, W₀, hτ, k, C₁, C₂, C₃, hk, hC₂, H⟩ := H (r₀ M.𝔤) δ 5 hδ
  obtain ⟨m, hm⟩ : ∃ m, m = g C₂ + sl + 4 := ⟨_, rfl⟩
  have hkm : m ≤ k * m := Nat.le_mul_of_pos_left _ hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have e : k * m - 3 + 1 = k * m - 2 := by omega
  have e' : ((k * m - 3 : ℕ) : ℝ) + 3 = k * m := by
    exact_mod_cast Nat.sub_add_cancel (show 3 ≤ k * m by omega)
  refine ⟨C₂, C₃, k * m - 3, C₁ * m, τ, max W₀ 0, hτ, le_max_right _ _, by omega, by omega,
    fun {X} C A ξ hC hL hξ hM => ?_⟩
  rw [e, e', ← mul_assoc] at hM
  exact prog_card (ng := g C₂) (m := m) H le_rfl (by omega) (by omega) (by omega) hC₂ hC
    (((le_max_left _ _).trans hL).trans (le_mul_of_one_le_left (wt_nonneg C) hm')) hξ hM


end

end StrongApprox.Lc
