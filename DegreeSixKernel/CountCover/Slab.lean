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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Counting lattice points near the common zero set of two linear forms

Used for the exceptional cubes in the proof of Proposition 18.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CountCover.Slab

noncomputable section
open Finset

/-- Integers in an interval of length `r` number at most `r + 1`. -/
theorem card_le_of_diam {r : ℝ} (hr : 0 ≤ r) (S : Finset ℤ)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a : ℝ) - b ≤ r) : (S.card : ℝ) ≤ r + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp; linarith
  have hsub : S ⊆ Icc (S.min' hS) (S.max' hS) := fun a ha ↦
    mem_Icc.2 ⟨min'_le _ _ ha, le_max' _ _ ha⟩
  have hd := h _ (max'_mem S hS) _ (min'_mem S hS)
  have hle := min'_le_max' S hS
  have hc : (S.card : ℤ) ≤ S.max' hS - S.min' hS + 1 := by
    have := card_le_card hsub
    rw [Int.card_Icc] at this; omega
  have : (S.card : ℝ) ≤ (S.max' hS : ℝ) - S.min' hS + 1 := by exact_mod_cast hc
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box `∏ [lo k, lo k + len k)`. -/
def rbox (lo : ι → ℤ) (len : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun k ↦ Ico (lo k) (lo k + len k)

theorem mem_rbox {lo : ι → ℤ} {len : ι → ℕ} {x : ι → ℤ} :
    x ∈ rbox lo len ↔ ∀ k, lo k ≤ x k ∧ x k < lo k + len k := by
  simp [rbox]

theorem card_rbox (lo : ι → ℤ) (len : ι → ℕ) : (rbox lo len).card = ∏ k, len k := by
  simp [rbox]

/-- Counting by fibers over the coordinates outside `{i, j}`. -/
theorem card_le_of_fibers (lo : ι → ℤ) (len : ι → ℕ) {i j : ι} (hij : i ≠ j) {ri rj : ℝ}
    (hri : 0 ≤ ri) (hrj : 0 ≤ rj) (S : Finset (ι → ℤ)) (hS : S ⊆ rbox lo len)
    (h : ∀ x ∈ S, ∀ y ∈ S, (∀ k, k ≠ i → k ≠ j → x k = y k) →
      (x i : ℝ) - y i ≤ ri ∧ (x j : ℝ) - y j ≤ rj) :
    (S.card : ℝ) ≤ (∏ k ∈ (univ.erase i).erase j, (len k : ℝ)) * ((ri + 1) * (rj + 1)) := by
  let pr : (ι → ℤ) → ι → ℤ := fun x k ↦ if k = i ∨ k = j then lo k else x k
  let len' : ι → ℕ := fun k ↦ if k = i ∨ k = j then 1 else len k
  have hpr : ∀ x ∈ S, pr x ∈ rbox lo len' := by
    intro x hx; rw [mem_rbox]; intro k
    by_cases hk : k = i ∨ k = j
    · simp [pr, len', hk]
    · simpa [pr, len', hk] using mem_rbox.1 (hS hx) k
  have hcard : ((rbox lo len').card : ℝ) = ∏ k ∈ (univ.erase i).erase j, (len k : ℝ) := by
    rw [card_rbox, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
    simp only [len', true_or, or_true, ↓reduceIte, one_mul]
    push_cast
    refine prod_congr rfl fun k hk ↦ ?_
    simp only [mem_erase] at hk
    simp [hk.1, hk.2.1]
  have hfib : ∀ b ∈ rbox lo len', ((S.filter fun x ↦ pr x = b).card : ℝ) ≤ (ri + 1) * (rj + 1) := by
    intro b _
    set T := S.filter fun x ↦ pr x = b
    have hT : ∀ x ∈ T, ∀ y ∈ T, (x i : ℝ) - y i ≤ ri ∧ (x j : ℝ) - y j ≤ rj := by
      intro x hx y hy
      rw [mem_filter] at hx hy
      refine h x hx.1 y hy.1 fun k hki hkj ↦ ?_
      have := congrFun (hx.2.trans hy.2.symm) k
      simpa [pr, hki, hkj] using this
    have h1 := card_le_of_diam hri (T.image (· i)) (by
      simp only [mem_image]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (hT x hx y hy).1)
    have h2 := card_le_of_diam hrj (T.image (· j)) (by
      simp only [mem_image]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (hT x hx y hy).2)
    have h3 : T.card ≤ (T.image (· i) ×ˢ T.image (· j)).card := by
      refine card_le_card_of_injOn (fun x ↦ (x i, x j)) (fun x hx ↦ ?_) ?_
      · exact mem_product.2 ⟨mem_image_of_mem (· i) hx, mem_image_of_mem (· j) hx⟩
      · intro x hx y hy hxy
        simp only [Prod.mk.injEq] at hxy
        have hx' := mem_coe.1 hx; have hy' := mem_coe.1 hy
        rw [mem_filter] at hx' hy'
        funext k
        by_cases hki : k = i
        · rw [hki, hxy.1]
        by_cases hkj : k = j
        · rw [hkj, hxy.2]
        have := congrFun (hx'.2.trans hy'.2.symm) k
        simpa [pr, hki, hkj] using this
    rw [card_product] at h3
    calc (T.card : ℝ) ≤ ((T.image (· i)).card : ℝ) * (T.image (· j)).card := by exact_mod_cast h3
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
  calc (S.card : ℝ) = ∑ b ∈ rbox lo len', ((S.filter fun x ↦ pr x = b).card : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise hpr
    _ ≤ ∑ _b ∈ rbox lo len', (ri + 1) * (rj + 1) := sum_le_sum hfib
    _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]

/-- A linear form on integer vectors. -/
def lf (f : ι → ℝ) (x : ι → ℤ) : ℝ := ∑ k, f k * x k

theorem lf_sub_of_eq (f : ι → ℝ) {i j : ι} (hij : i ≠ j) {x y : ι → ℤ}
    (h : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    lf f x - lf f y = f i * ((x i : ℝ) - y i) + f j * ((x j : ℝ) - y j) := by
  unfold lf; rw [← sum_sub_distrib]
  rw [← sum_subset (subset_univ {i, j}) (fun k _ hk ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hk
    rw [h k hk.1 hk.2, sub_self]), sum_pair hij]
  ring

/-- The minor of two linear forms at the coordinates `i, j`. -/
def minor (f g : ι → ℝ) (i j : ι) : ℝ := f i * g j - f j * g i

/-- Lattice points of a box at which two linear forms are at most `η`, given a nonzero minor. -/
theorem card_slab_le (lo : ι → ℤ) (len : ι → ℕ) (f g : ι → ℝ) {i j : ι} {η : ℝ} (hη : 0 ≤ η)
    (hd : minor f g i j ≠ 0) (S : Finset (ι → ℤ)) (hS : S ⊆ rbox lo len)
    (h : ∀ x ∈ S, |lf f x| ≤ η ∧ |lf g x| ≤ η) :
    (S.card : ℝ) ≤ (∏ k ∈ (univ.erase i).erase j, (len k : ℝ)) *
      ((2 * η * (|g j| + |f j|) / |minor f g i j| + 1) *
        (2 * η * (|g i| + |f i|) / |minor f g i j| + 1)) := by
  have hij : i ≠ j := by rintro rfl; exact hd (by unfold minor; ring)
  have hdp : 0 < |minor f g i j| := abs_pos.2 hd
  refine card_le_of_fibers lo len hij (by positivity) (by positivity) S hS fun x hx y hy hxy ↦ ?_
  have key : ∀ (f : ι → ℝ), |lf f x| ≤ η → |lf f y| ≤ η →
      |f i * ((x i : ℝ) - y i) + f j * ((x j : ℝ) - y j)| ≤ 2 * η := by
    intro f h1 h2
    rw [← lf_sub_of_eq f hij hxy]
    exact (abs_sub _ _).trans (by linarith)
  have A := key f (h x hx).1 (h y hy).1
  have B := key g (h x hx).2 (h y hy).2
  have cram : ∀ (u a b c d : ℝ), |a| ≤ 2 * η → |c| ≤ 2 * η → minor f g i j * u = b * a - d * c →
      u ≤ 2 * η * (|b| + |d|) / |minor f g i j| := by
    intro u a b c d ha hc hu
    rw [le_div_iff₀ hdp]
    calc u * |minor f g i j| ≤ |minor f g i j * u| := by
          rw [abs_mul, mul_comm]; gcongr; exact le_abs_self u
      _ ≤ |b| * |a| + |d| * |c| := by
          rw [hu, ← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |b| * (2 * η) + |d| * (2 * η) := by gcongr
      _ = _ := by ring
  refine ⟨cram _ _ _ _ _ A B (by unfold minor; ring), ?_⟩
  rw [add_comm |g i|]
  exact cram _ _ _ _ _ B A (by unfold minor; ring)

/-- If two linear forms have a right inverse `v, w`, some minor is large. -/
theorem exists_minor (f g v w : ι → ℝ) (hfv : ∑ k, f k * v k = 1) (hgw : ∑ k, g k * w k = 1)
    (hfw : ∑ k, f k * w k = 0) (hgv : ∑ k, g k * v k = 0) :
    ∃ i j, 1 ≤ (Fintype.card ι : ℝ) ^ 2 * (|minor f g i j| * |v i| * |w j|) := by
  have hsum : ∑ p : ι × ι, minor f g p.1 p.2 * v p.1 * w p.2 = 1 := by
    have : (∑ k, f k * v k) * (∑ k, g k * w k) - (∑ k, g k * v k) * (∑ k, f k * w k) = 1 := by
      rw [hfv, hgw, hfw, hgv]; ring
    rw [← this, sum_mul_sum, sum_mul_sum, Fintype.sum_prod_type, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    unfold minor; ring
  have hne : (univ : Finset (ι × ι)).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne] at hsum; simp at hsum
  obtain ⟨p, -, hp⟩ := exists_le_of_sum_le hne
    (f := fun _ ↦ 1 / (Fintype.card ι : ℝ) ^ 2)
    (g := fun p : ι × ι ↦ minor f g p.1 p.2 * v p.1 * w p.2) (by
      rw [hsum, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
      have : (Fintype.card ι : ℝ) ≠ 0 := by
        obtain ⟨q, -⟩ := hne; exact_mod_cast (Fintype.card_pos_iff.2 ⟨q.1⟩).ne'
      push_cast; field_simp; rfl)
  refine ⟨p.1, p.2, ?_⟩
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p.1⟩
  rw [div_le_iff₀ (by positivity)] at hp
  have := le_abs_self (minor f g p.1 p.2 * v p.1 * w p.2)
  rw [abs_mul, abs_mul] at this
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (Fintype.card ι : ℝ))]

/-- **Slab count.** Work in a box with sides `len k ≥ 1`. Suppose the forms `f, g` are bounded
by `C` in units of the sides and have a right inverse `v, w` bounded by `C` in the same units.
Then the number of lattice points with `|f x|, |g x| ≤ η` is at most
`(∏ len) (4 d² C³ η + 1/len i) (4 d² C³ η + 1/len j)` for some `i, j`. -/
theorem card_slab_le' (lo : ι → ℤ) (len : ι → ℕ) (hlen : ∀ k, 1 ≤ len k) (f g v w : ι → ℝ)
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hf : ∀ k, |f k| * len k ≤ C) (hg : ∀ k, |g k| * len k ≤ C)
    (hv : ∀ k, |v k| ≤ C * len k) (hw : ∀ k, |w k| ≤ C * len k)
    (hfv : ∑ k, f k * v k = 1) (hgw : ∑ k, g k * w k = 1)
    (hfw : ∑ k, f k * w k = 0) (hgv : ∑ k, g k * v k = 0)
    (S : Finset (ι → ℤ)) (hS : S ⊆ rbox lo len) (h : ∀ x ∈ S, |lf f x| ≤ η ∧ |lf g x| ≤ η) :
    ∃ i j, i ≠ j ∧ (S.card : ℝ) ≤ (∏ k, (len k : ℝ)) *
      ((4 * (Fintype.card ι : ℝ) ^ 2 * C ^ 3 * η + 1 / len i) *
        (4 * (Fintype.card ι : ℝ) ^ 2 * C ^ 3 * η + 1 / len j)) := by
  obtain ⟨i, j, hm⟩ := exists_minor f g v w hfv hgw hfw hgv
  set d2 : ℝ := (Fintype.card ι : ℝ) ^ 2
  set D := |minor f g i j|
  have hl : ∀ k, (0 : ℝ) < len k := fun k ↦ by exact_mod_cast hlen k
  have hD : 1 ≤ d2 * C ^ 2 * (D * len i * len j) := by
    refine hm.trans ?_
    calc d2 * (D * |v i| * |w j|) ≤ d2 * (D * (C * len i) * (C * len j)) := by
          have := hv i; have := hw j; have := hl i; gcongr
      _ = _ := by ring
  have hd : minor f g i j ≠ 0 := by
    intro h0; simp [D, h0] at hm; linarith
  have hij : i ≠ j := by rintro rfl; exact hd (by unfold minor; ring)
  have hDp : 0 < D := abs_pos.2 hd
  refine ⟨i, j, hij, (card_slab_le lo len f g hη hd S hS h).trans ?_⟩
  have side : ∀ a b : ι, 1 ≤ d2 * C ^ 2 * (D * len a * len b) → 2 * η * (|g b| + |f b|) / D + 1 ≤
      len a * (4 * d2 * C ^ 3 * η + 1 / len a) := by
    intro a b hab
    rw [mul_add (len a : ℝ), mul_one_div_cancel (hl a).ne']
    gcongr
    rw [div_le_iff₀ hDp]
    have h1 : |g b| + |f b| ≤ 2 * C / len b := by
      rw [le_div_iff₀ (hl b)]; linarith [hf b, hg b]
    calc 2 * η * (|g b| + |f b|) ≤ 2 * η * (2 * C / len b) := by gcongr
      _ = 4 * C * η / len b * 1 := by ring
      _ ≤ 4 * C * η / len b * (d2 * C ^ 2 * (D * len a * len b)) := by gcongr
      _ = _ := by have := (hl b).ne'; field_simp
  have s1 := side i j hD
  have s2 := side j i (by linarith)
  rw [← mul_prod_erase _ (fun k ↦ (len k : ℝ)) (mem_univ i),
    ← mul_prod_erase _ (fun k ↦ (len k : ℝ)) (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  have := hl i; have := hl j
  calc _ ≤ (∏ k ∈ (univ.erase i).erase j, (len k : ℝ)) *
        ((len i * (4 * d2 * C ^ 3 * η + 1 / len i)) * (len j * (4 * d2 * C ^ 3 * η + 1 / len j))) := by
        gcongr
    _ = _ := by ring

end

end CountCover.Slab
end
