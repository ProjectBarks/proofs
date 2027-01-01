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

public import QuaternionKernel.Ideals.Sieve

/-!
# Sifting a union of residue classes in a cube
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped Finset Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

lemma union_supp {W L L' J : Finset (Ideal (𝓞 K))} {z : ℕ} (hL : L ∈ supp W z)
    (hL' : L' ∈ supp W z) (hJ : J ⊆ L ∪ L') :
    (∀ q ∈ J, Prime q ∧ q ∉ W) ∧ absNorm (pr J) ≤ z ^ 2 := by
  obtain ⟨h1, h2⟩ := mem_supp.1 hL
  obtain ⟨h3, h4⟩ := mem_supp.1 hL'
  have hU : ∀ q ∈ L ∪ L', Prime q ∧ q ∉ W := fun q hq => (mem_union.1 hq).elim (h1 q) (h3 q)
  have hJ' := fun q hq => hU q (hJ hq)
  refine ⟨hJ', le_trans (Nat.le_of_dvd (n := absNorm (pr L * pr L')) ?_ (map_dvd absNorm ?_)) ?_⟩
  · exact absNorm_pos (mul_ne_zero (pr_ne_zero fun q hq => (h1 q hq).1)
      (pr_ne_zero fun q hq => (h3 q hq).1))
  · refine (pr_dvd_iff fun q hq => (hJ' q hq).1).2 fun q hq => ?_
    exact (mem_union.1 (hJ hq)).elim (fun h => (dvd_prod_of_mem id h).mul_right _)
      fun h => (dvd_prod_of_mem id h).mul_left _
  · rw [map_mul, sq]; exact Nat.mul_le_mul h2 h4

lemma three_pow_le {J : Finset (Ideal (𝓞 K))} (hJ : ∀ q ∈ J, Prime q) :
    (3 : ℝ) ^ #J ≤ nm (pr J) ^ 2 := by
  rw [pr, nm_prod, ← prod_pow, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => by norm_num) fun q hq => by nlinarith [two_le_nm (hJ q hq)]

lemma card_supp_le (W : Finset (Ideal (𝓞 K))) (z : ℕ) : #(supp W z) ≤ #(idealsLE K z) := by
  have hP : ∀ L ∈ supp W z, ∀ q ∈ L, Prime q := fun L hL q hq => ((mem_supp.1 hL).1 q hq).1
  refine card_le_card_of_injOn pr (fun L hL => mem_idealsLE.2
    ⟨pr_ne_zero (hP L hL), (mem_supp.1 hL).2⟩) fun L hL L' hL' e => ?_
  rw [← pf_pr (hP L hL), e, pf_pr (hP L' hL')]

/-- The exponent of the level in the error term. -/
def kap (K : Type*) [Field K] [NumberField K] : ℕ := 2 * deg K + 6

variable (K) in
/-- Sifting the classes of `R` modulo `I` in a cube of side `L`, at level `z`. -/
lemma cube_sieve : ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (𝓞 K)) (R : Finset (𝓞 K))
    (W : Finset (Ideal (𝓞 K))) (o : Fin (deg K) → ℤ) (L z : ℕ),
    I ≠ 0 → Sep I R → pf I ⊆ W → 1 ≤ L → 1 ≤ z →
    ∀ S : Finset (Fin (deg K) → ℕ), S ⊆ cube K L →
      (∀ x ∈ S, InCos I R (pt o x) ∧ ∀ q, Prime q → q ∉ W → absNorm q ≤ z → pt o x ∉ q) →
      (#S : ℝ) ≤ #R / nm I * (L : ℝ) ^ deg K / gsum W z +
        C * nm I ^ deg K * (z : ℝ) ^ kap K * (L : ℝ) ^ (deg K - 1) := by
  obtain ⟨_, C, _, hC, hcount⟩ := card_idealsLE_bounds K
  have hd : (0 : ℝ) < deg K := by exact_mod_cast deg_pos K
  refine ⟨deg K * 2 ^ deg K * C ^ 2, by positivity,
    fun I R W o L z hI hR hW hL hz S hS hSx => ?_⟩
  set X := {x ∈ cube K L | InCos I R (pt o x)}
  set E : ℝ := deg K * (2 * (nm I * (z : ℝ) ^ 2)) ^ deg K * (L : ℝ) ^ (deg K - 1)
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hI0 := nm_nonneg I
  have key := selberg X (fun q x => pt o x ∈ q) gq (supp W z) (empty_mem_supp W hz)
    (#R / nm I * (L : ℝ) ^ deg K) E ((z : ℝ) ^ 4) (by positivity) (by positivity)
    (fun M hM q hq => gq_bounds ((mem_supp.1 hM).1 q hq).1) ?_ ?_
  · refine le_trans ?_ (key.trans (add_le_add le_rfl ?_))
    · refine Nat.cast_le.2 (card_le_card fun x hx => mem_filter.2
        ⟨mem_filter.2 ⟨hS hx, (hSx x hx).1⟩, fun M hM q hq => ?_⟩)
      obtain ⟨h1, h2⟩ := mem_supp.1 hM
      exact (hSx x hx).2 q (h1 q hq).1 (h1 q hq).2 ((Nat.le_of_dvd
        (absNorm_pos (pr_ne_zero fun r hr => (h1 r hr).1))
        (map_dvd absNorm (dvd_prod_of_mem id hq))).trans h2)
    · have hc : (#(supp W z) : ℝ) ≤ C * z :=
        (Nat.cast_le.2 (card_supp_le W z)).trans (hcount z hz).2
      calc E * (z : ℝ) ^ 4 * #(supp W z) ^ 2 ≤ E * (z : ℝ) ^ 4 * (C * z) ^ 2 := by gcongr
        _ = _ := by simp only [E, kap]; ring
  · intro M hM M' hM' J hJ
    obtain ⟨h1, h2⟩ := union_supp hM hM' hJ
    have hP : ∀ q ∈ J, Prime q := fun q hq => (h1 q hq).1
    have hcop : Cop I (pr J) := fun q hq hqI hqJ =>
      (h1 q (mem_of_dvd_pr hP hq hqJ)).2 (hW (mem_pf.2 ⟨hq, hqI, hI⟩))
    obtain ⟨R', hR', hcard, hiff⟩ := exists_crt hI hcop hR
    have hIJ := mul_ne_zero hI (pr_ne_zero hP)
    have happ := card_cube_approx hIJ (per_inCos _ R') o (card_inCos_real hIJ hR' o) L hL
    have e1 : cnt X (fun q x => pt o x ∈ q) J = #{x ∈ cube K L | InCos (I * pr J) R' (pt o x)} := by
      unfold cnt; congr 2; ext x
      simp only [X, mem_filter, hiff, mem_pr hP, and_assoc]
    have e2 : #R / nm I * (L : ℝ) ^ deg K * ∏ q ∈ J, gq q =
        #R' / nm (I * pr J) * (L : ℝ) ^ deg K := by
      rw [hcard, nm_mul, pr, nm_prod]; simp only [gq, one_div, prod_inv_distrib]; ring
    rw [e1, e2]
    refine happ.trans ?_
    have : (absNorm (I * pr J) : ℝ) ≤ nm I * (z : ℝ) ^ 2 := by
      change nm (I * pr J) ≤ _
      rw [nm_mul]; gcongr; unfold nm; exact_mod_cast h2
    simp only [E]; gcongr
  · intro M hM M' hM'
    obtain ⟨h1, h2⟩ := union_supp hM hM' subset_rfl
    refine (three_pow_le fun q hq => (h1 q hq).1).trans ?_
    have : nm (pr (M ∪ M')) ≤ (z : ℝ) ^ 2 := by unfold nm; exact_mod_cast h2
    calc nm (pr (M ∪ M')) ^ 2 ≤ ((z : ℝ) ^ 2) ^ 2 := by have := nm_nonneg (pr (M ∪ M')); gcongr
      _ = _ := by ring

end

end QuaternionKernel.Ideals
