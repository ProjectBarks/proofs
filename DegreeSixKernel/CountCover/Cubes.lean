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
public import DegreeSixKernel.CountCover.Discrepancy
public import DegreeSixKernel.CountCover.Slab
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Counting in a box cut into cubes

Abstract form of the count for one value of `τ` in the proof of Proposition 18. The box is
cut into cubes of side `P N`. Each point `x` of `S` carries a real number `lam x` and a slope
`gr x`. In cubes where the slope at a chosen base point is spread out, the points are counted
by `Disc.card_good_cube_le`. The remaining points lie in slabs attached to the finitely many
rational approximations of the slope.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CountCover.Cubes

noncomputable section
open Finset Disc Slab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The index of the cube of side `L` containing `x`. -/
def cell (L : ℕ) (x : ι → ℤ) : ι → ℤ := fun i ↦ x i / L

theorem mem_cell {L : ℕ} (hL : 0 < L) (x : ι → ℤ) (i : ι) :
    cell L x i * L ≤ x i ∧ x i < cell L x i * L + L := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  unfold cell
  have h1 := Int.emod_nonneg (x i) hL'.ne'
  have h2 := Int.emod_lt_of_pos (x i) hL'
  have h3 := Int.mul_ediv_add_emod (x i) L
  rw [mul_comm] at h3
  constructor <;> linarith

theorem abs_sub_le_of_cell {L : ℕ} (hL : 0 < L) {x y : ι → ℤ} (h : cell L x = cell L y) (i : ι) :
    |(x i : ℝ) - y i| ≤ L := by
  have a := mem_cell hL x i
  have b := mem_cell hL y i
  rw [h] at a
  have : |x i - y i| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
  exact_mod_cast this

/-- The number of cubes meeting a box. -/
theorem card_cells_le {L : ℕ} (hL : 0 < L) (lo : ι → ℤ) (len : ι → ℕ) (S : Finset (ι → ℤ))
    (hS : S ⊆ rbox lo len) :
    ((S.image (cell L)).card : ℝ) ≤ ∏ i, ((len i : ℝ) / L + 2) := by
  let lo' : ι → ℤ := cell L lo
  let len' : ι → ℕ := fun i ↦ len i / L + 2
  have hsub : S.image (cell L) ⊆ rbox lo' len' := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    rw [mem_rbox]; intro i
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    obtain ⟨h1, h2⟩ := mem_rbox.1 (hS hx) i
    have a := mem_cell hL x i
    have c := mem_cell hL (lo) i
    simp only [lo', len']
    refine ⟨Int.ediv_le_ediv hL' h1, ?_⟩
    have hq : (len i : ℤ) < ((len i / L : ℕ) + 1) * L := by
      exact_mod_cast (by have := Nat.lt_mul_div_succ (len i) hL; linarith [mul_comm L (len i / L + 1)] :
        len i < (len i / L + 1) * L)
    push_cast
    by_contra hcon
    have : (cell L lo i + ((len i / L : ℕ) + 2)) * L ≤ cell L x i * L :=
      mul_le_mul_of_nonneg_right (not_lt.1 hcon) hL'.le
    nlinarith
  refine (Nat.cast_le.2 (card_le_card hsub)).trans ?_
  rw [card_rbox]; push_cast
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  simp only [len']; push_cast; gcongr; exact Nat.cast_div_le

/-- Candidate rational approximations `(ν, z)` of a slope bounded by `G`. -/
def cands (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) (G : ℝ) : Finset (ℕ × (ι → ℤ)) :=
  Ico 1 K ×ˢ rbox (fun _ ↦ -⌈K * G + 1⌉) (fun _ ↦ 2 * ⌈K * G + 1⌉₊ + 1)

theorem card_cands_le (K : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ((cands ι K G).card : ℝ) ≤ K * (2 * (K * G + 2) + 1) ^ Fintype.card ι := by
  unfold cands
  rw [card_product, card_rbox, Nat.card_Ico]
  push_cast
  simp only [prod_const, card_univ]
  gcongr
  · exact Nat.sub_le _ _
  · have := Nat.ceil_lt_add_one (show 0 ≤ (K : ℝ) * G + 1 by positivity)
    linarith

theorem exists_cand {g : ι → ℝ} {K : ℕ} {ρ G : ℝ} (hρ : ρ ≤ 1) (hG : ∀ i, |g i| ≤ G)
    (h : ¬ Spread g K ρ) :
    ∃ p ∈ cands ι K G, ∀ i, |(p.1 : ℝ) * g i - p.2 i| ≤ ρ := by
  unfold Spread at h; push Not at h
  obtain ⟨ν, h1, h2, h3⟩ := h
  refine ⟨(ν, fun i ↦ round (ν * g i)), mem_product.2 ⟨mem_Ico.2 ⟨h1, h2⟩, ?_⟩,
    fun i ↦ (h3 i).le⟩
  rw [mem_rbox]; intro i
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG i)
  have hb : |(round (ν * g i) : ℝ) - 0| ≤ K * G + 1 := by
    have e1 : |(ν : ℝ) * g i| ≤ K * G := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast h2.le) (hG i) (abs_nonneg _) (by positivity)
    have e2 : |(ν : ℝ) * g i - round (ν * g i)| ≤ ρ := (h3 i).le
    rw [sub_zero]
    calc |(round (ν * g i) : ℝ)| = |(ν : ℝ) * g i - (ν * g i - round (ν * g i))| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  rw [sub_zero] at hb
  have hc := Int.le_ceil ((K : ℝ) * G + 1)
  have hn : ((⌈(K : ℝ) * G + 1⌉₊ : ℕ) : ℤ) = ⌈(K : ℝ) * G + 1⌉ := Int.natCast_ceil_eq_ceil (by positivity)
  obtain ⟨b1, b2⟩ := abs_le.1 (hb.trans hc)
  have b1' : -⌈(K : ℝ) * G + 1⌉ ≤ round (ν * g i) := by exact_mod_cast b1
  have b2' : round (ν * g i) ≤ ⌈(K : ℝ) * G + 1⌉ := by exact_mod_cast b2
  simp only; push_cast; rw [hn]; constructor <;> linarith

/-- **The count in one box.** `lam` is a function on the points of `S` that is approximated to
within `ε` on each cube by its linearization at any other point of the cube. Every point `x`
of `S` has an integer `k` with `|lam x - k - c| ≤ w` and `x - k s` in `B` modulo `P`. If for
each candidate `(ν, z)` any set of points of `S`, each in a common cube with a point whose
slope is approximated by `z/ν`, has at most `E` elements, then `S` is small. -/
theorem card_le_of_cubes {P N K : ℕ} [NeZero P] (hN : 0 < N) (hK : 0 < K) {ρ G ε E : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hG : 0 ≤ G) (hE : 0 ≤ E)
    (lo s : ι → ℤ) (len : ι → ℕ) (c w : ℝ) (hw : 4 * K * (w + ε) ≤ P)
    (B : Finset (ι → ZMod P)) (S : Finset (ι → ℤ)) (hS : S ⊆ rbox lo len)
    (lam : (ι → ℤ) → ℝ) (gr : (ι → ℤ) → ι → ℝ)
    (hgr : ∀ x ∈ S, ∀ i, |gr x i| ≤ G)
    (hlin : ∀ x ∈ S, ∀ y ∈ S, (∀ i, |(y i : ℝ) - x i| ≤ P * N) →
      |lam y - (lam x + linZ (gr x) (y - x))| ≤ ε)
    (hcond : ∀ x ∈ S, ∃ k : ℤ, |lam x - k - c| ≤ w ∧ redZ P (x - k • s) ∈ B)
    (hexc : ∀ (ν : ℕ) (z : ι → ℤ), 1 ≤ ν → ν < K → ∀ T ⊆ S,
      (∀ y ∈ T, ∃ x ∈ S, (∀ i, |(y i : ℝ) - x i| ≤ P * N) ∧ ∀ i, |(ν : ℝ) * gr x i - z i| ≤ ρ) →
      (T.card : ℝ) ≤ E) :
    (S.card : ℝ) ≤ (∏ i, ((len i : ℝ) / (P * N) + 2)) *
        (4 * B.card * P * (N : ℝ) ^ Fintype.card ι * (1 / K + 1 / (N * ρ))) +
      K * (2 * (K * G + 2) + 1) ^ Fintype.card ι * E := by
  classical
  have hL : 0 < P * N := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne P)) hN
  let cl := cell (ι := ι) (P * N)
  have hnear : ∀ x y, cl x = cl y → ∀ i, |(x i : ℝ) - y i| ≤ P * N := fun x y h i ↦ by
    exact_mod_cast abs_sub_le_of_cell hL h i
  -- a base point in each cell
  have hbase : ∀ b ∈ S.image cl, ∃ x ∈ S, cl x = b := fun b hb ↦ mem_image.1 hb
  choose! base hbaseS hbasec using hbase
  let good : (ι → ℤ) → Prop := fun x ↦ Spread (gr (base (cl x))) K ρ
  have hcand : ∀ b ∈ S.image cl, ¬ Spread (gr (base b)) K ρ →
      ∃ p ∈ cands ι K G, ∀ i, |(p.1 : ℝ) * gr (base b) i - p.2 i| ≤ ρ :=
    fun b hb ↦ exists_cand hρ1 (hgr _ (hbaseS b hb))
  choose! cd hcd hcda using hcand
  let A : ℝ := 4 * B.card * P * (N : ℝ) ^ Fintype.card ι * (1 / K + 1 / (N * ρ))
  have hA : 0 ≤ A := by positivity
  -- good part
  have hgood : ((S.filter good).card : ℝ) ≤ (∏ i, ((len i : ℝ) / (P * N) + 2)) * A := by
    have hmem : ∀ x ∈ S.filter good, cl x ∈ S.image cl := fun x hx ↦
      mem_image_of_mem _ (mem_filter.1 hx).1
    have hcells : ((S.image cl).card : ℝ) ≤ ∏ i, ((len i : ℝ) / (P * N) + 2) := by
      exact_mod_cast card_cells_le hL lo len S hS
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcells hA)
    rw [card_eq_sum_card_fiberwise hmem]; push_cast
    refine (sum_le_sum fun b hb ↦ (?_ : _ ≤ A)).trans_eq (by rw [sum_const, nsmul_eq_mul])
    by_cases hsp : Spread (gr (base b)) K ρ
    swap
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx hxb ↦ hsp ?_)]
      · simpa using hA
      · have := (mem_filter.1 hx).2; simp only [good] at this; rwa [hxb] at this
    set x₀ := base b
    refine card_good_cube_le hK hρ hsp (fun i ↦ b i * (P * N)) s
      (lam x₀ - linZ (gr x₀) x₀) c (w + ε) hw B _ ?_ ?_
    · intro y hy i
      have := mem_cell hL y i
      have hyb : cell (P * N) y = b := (mem_filter.1 hy).2
      rw [hyb] at this; push_cast at this; exact this
    · intro y hy
      obtain ⟨hy1, hyb⟩ := mem_filter.1 hy
      have hyS := (mem_filter.1 hy1).1
      obtain ⟨k, hk, hB⟩ := hcond y hyS
      refine ⟨k, ?_, hB⟩
      have hl := hlin x₀ (hbaseS b hb) y hyS (hnear y x₀ (hyb.trans (hbasec b hb).symm))
      have : linZ (gr x₀) (y - x₀) = linZ (gr x₀) y - linZ (gr x₀) x₀ := by
        simp [linZ, mul_sub, sum_sub_distrib]
      rw [this] at hl
      rw [abs_le] at hk hl ⊢; constructor <;> linarith
  -- exceptional part
  have hbad : ((S.filter fun x ↦ ¬ good x).card : ℝ) ≤
      K * (2 * (K * G + 2) + 1) ^ Fintype.card ι * E := by
    have hmem : ∀ x ∈ S.filter fun x ↦ ¬ good x, cd (cl x) ∈ cands ι K G := fun x hx ↦
      hcd _ (mem_image_of_mem _ (mem_filter.1 hx).1) (mem_filter.1 hx).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_cands_le (ι := ι) K hG) hE)
    rw [card_eq_sum_card_fiberwise hmem]; push_cast
    refine (sum_le_sum fun p hp ↦ (?_ : _ ≤ E)).trans_eq (by rw [sum_const, nsmul_eq_mul])
    obtain ⟨h1, h2⟩ := mem_Ico.1 (mem_product.1 hp).1
    refine hexc p.1 p.2 h1 h2 _ (fun y hy ↦ (mem_filter.1 (mem_filter.1 hy).1).1) fun y hy ↦ ?_
    obtain ⟨hy1, rfl⟩ := mem_filter.1 hy
    obtain ⟨hyS, hyg⟩ := mem_filter.1 hy1
    have hb : cl y ∈ S.image cl := mem_image_of_mem _ hyS
    exact ⟨base (cl y), hbaseS _ hb, hnear y _ (hbasec _ hb).symm, hcda _ hb hyg⟩
  rw [← card_filter_add_card_filter_not good]; push_cast
  exact add_le_add hgood hbad

end

end CountCover.Cubes
end
