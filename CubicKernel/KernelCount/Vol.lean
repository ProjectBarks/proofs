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

public import CubicKernel.Base
public import CubicKernel.KernelCount.Cell

@[expose] public section

/-! # The Siegel set has finite volume -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open Matrix Finset CubicKernel.Core.Sh MeasureTheory
open scoped ENNReal

theorem sq_mul_le {m u a : ℝ} (hu : 0 ≤ u) (hm : |m| ≤ 4 * u) (ha : 0 ≤ a) :
    m ^ 2 * a ≤ 16 * (u ^ 2 * a) := by
  have : m ^ 2 ≤ (4 * u) ^ 2 := sq_le_sq' (abs_le.1 hm).1 (abs_le.1 hm).2
  nlinarith

/-- Abstract form of the bound for the rescaled rows. -/
theorem rows_bound {A B C U V x y z p q r : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hABC : A * B * C = 1) (hxyz : x * y * z = 1) (e1 : A = U ^ 2 * B) (e2 : B = V ^ 2 * C)
    (h1 : U ^ 2 * x ≤ 4 * y) (h2 : 4 * y ≤ 64 * U ^ 2 * x)
    (h3 : V ^ 2 * y ≤ 4 * z) (h4 : 4 * z ≤ 64 * V ^ 2 * y)
    (hp : |p| ≤ 4 * U) (hq : |q| ≤ 4 * V) (hr : |r| ≤ 4 * V) :
    A * x ≤ 32 * 32 ∧ B * (y + p ^ 2 * x) ≤ 32 * 32 ∧
      C * (z + r ^ 2 * y + q ^ 2 * x) ≤ 32 * 32 := by
  subst e1 e2
  obtain ⟨k1, k2, k3⟩ := cube_bound (a := U ^ 2 * (V ^ 2 * C) * x) (b := V ^ 2 * C * y)
    (c := C * z) (by positivity) (by positivity) (by positivity)
    (by linear_combination (x * y * z) * hABC + hxyz)
    (by nlinarith [mul_le_mul_of_nonneg_left h1 hB.le])
    (by nlinarith [mul_le_mul_of_nonneg_left h2 hB.le])
    (by nlinarith [mul_le_mul_of_nonneg_left h3 hC.le])
    (by nlinarith [mul_le_mul_of_nonneg_left h4 hC.le])
  have l1 := mul_le_mul_of_nonneg_left (sq_mul_le (by linarith) hp hx.le) hB.le
  have l2 := mul_le_mul_of_nonneg_left (sq_mul_le (by linarith) hr hy.le) hC.le
  have l3 := mul_le_mul_of_nonneg_left (sq_mul_le (by linarith) hq hx.le) hC.le
  have l4 : C * (V ^ 2 * x) ≤ U ^ 2 * (V ^ 2 * C) * x := by
    have : (1 : ℝ) ≤ U ^ 2 := one_le_pow₀ hU
    nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ C * (V ^ 2 * x) by positivity)]
  refine ⟨by linarith, by linarith, by linarith⟩

theorem det_mt (g : GR) : (mt g).det = 1 := g.2

theorem dot_smul (u : Fin 3 → ℝ) (c : ℝ) : dot (fun j ↦ c * u j) (fun j ↦ c * u j) =
    c ^ 2 * dot u u := by unfold dot; ring

/-- The packing translates. -/
def tr (p : ℕ × ℕ) : GR := inc (lowZ (3 * p.1) 0 (3 * p.2))

theorem abs_shift {m : ℝ} {k N : ℕ} (hm : |m| ≤ 1) (hk : k < N) :
    |m + ((3 * k : ℤ) : ℝ)| ≤ 4 * N := by
  have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have := abs_le.1 hm
  push_cast; rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem sc_tr_mem {i j : ℕ} {p : ℕ × ℕ} (hp : p.1 < 8 ^ i) (hp' : p.2 < 8 ^ j) {g : GR}
    (hg : g ∈ cell i j) : scG i j * (tr p * g) ∈ ball (9 * (32 + 1)) := by
  obtain ⟨⟨-, -, s1, s2, s3⟩, h1, h2, h3, h4⟩ := hg
  obtain ⟨e0, e1, e2, e3, e4⟩ := lowZ_coords (3 * p.1) 0 (3 * p.2) (det_mt g)
  set z := mt (inc (lowZ (3 * p.1) 0 (3 * p.2))) * mt g
  have hz : z.det = 1 := det_inc_mul _ g
  obtain ⟨-, -, g3, -, g5⟩ := gram hz
  have f1 : n1 z = n1 (mt g) := by unfold n1; rw [e0, e1]
  have f2 : n2 z = n2 (mt g) := by unfold n2; rw [e1]
  rw [e0, f1] at g3; rw [e0, f1, f2] at g5
  obtain ⟨d1, d2⟩ := sc_sq i j
  have hpos : ∀ k, 0 < sc i j k := fun k ↦ by fin_cases k <;> simp [sc] <;> positivity
  have hU : (1 : ℝ) ≤ 8 ^ i := one_le_pow₀ (by norm_num)
  have hV : (1 : ℝ) ≤ 8 ^ j := one_le_pow₀ (by norm_num)
  have hq : |m20 z| ≤ 4 * 8 ^ j := by
    rw [e3]
    have : (p.2 : ℝ) + 1 ≤ 8 ^ j := by exact_mod_cast hp'
    have a1 := abs_le.1 s2
    have a2 : |(p.2 : ℝ) * m10 (mt g)| ≤ p.2 := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (by positivity) s1
    have a3 := abs_le.1 a2
    push_cast; rw [abs_le]; constructor <;> linarith
  obtain ⟨b0, b1, b2⟩ := rows_bound (pow_pos (hpos 0) 2) (pow_pos (hpos 1) 2) (pow_pos (hpos 2) 2)
    hU hV (n0_pos (det_mt g)) (n1_pos (det_mt g)) (n2_pos (det_mt g))
    (by rw [← mul_pow, ← mul_pow, sc_prod, one_pow])
    (by have := (n0_pos (det_mt g)).ne'; have := (n01_pos (det_mt g)).ne'; unfold n1 n2; field_simp)
    d1 d2 h1 h2 h3 h4 (p := m10 z) (r := m21 z)
    (by rw [e2]; exact_mod_cast abs_shift s1 hp) hq (by rw [e4]; exact_mod_cast abs_shift s3 hp')
  rw [← e0] at b0; rw [← g3] at b1; rw [← g5] at b2
  refine Bnd.nrm_le fun k l ↦ ?_
  have : mt (scG i j * (tr p * g)) k l = sc i j k * z k l := diagonal_mul _ _ _ _
  rw [this]
  refine abs_le_of_dot (u := fun l ↦ sc i j k * z k l) (by norm_num) ?_ l
  rw [dot_smul]
  fin_cases k
  exacts [b0, b1, b2]

theorem eq_of_shift {m m' : ℝ} {k k' : ℕ} (hm : |m| ≤ 1) (hm' : |m'| ≤ 1)
    (h : m + ((3 * k : ℤ) : ℝ) = m' + ((3 * k' : ℤ) : ℝ)) : k = k' := by
  have := abs_le.1 hm; have := abs_le.1 hm'
  push_cast at h
  have a : (k : ℝ) < k' + 1 := by linarith
  have b : (k' : ℝ) < k + 1 := by linarith
  have a : k < k' + 1 := by exact_mod_cast a
  have b : k' < k + 1 := by exact_mod_cast b
  omega

/-- The translate of a cell. -/
def trc (i j : ℕ) (p : ℕ × ℕ) : Set GR := (fun x ↦ (tr p)⁻¹ * x) ⁻¹' cell i j

theorem tr_inj {p p' : ℕ × ℕ} {y y' : M3 ℝ} (hy : y.det = 1) (hy' : y'.det = 1)
    (hg : Sieg y) (hg' : Sieg y')
    (e' : mt (inc (lowZ (3 * p'.1) 0 (3 * p'.2))) * y' =
      mt (inc (lowZ (3 * p.1) 0 (3 * p.2))) * y) : p = p' := by
  obtain ⟨-, -, a1, -, a2⟩ := lowZ_coords (3 * p.1) 0 (3 * p.2) hy
  obtain ⟨-, -, b1, -, b2⟩ := lowZ_coords (3 * p'.1) 0 (3 * p'.2) hy'
  rw [e', a1] at b1; rw [e', a2] at b2
  exact Prod.ext (eq_of_shift hg.2.2.1 hg'.2.2.1 b1) (eq_of_shift hg.2.2.2.2 hg'.2.2.2.2 b2)

theorem trc_disj (i j : ℕ) : Pairwise fun p p' ↦ Disjoint (trc i j p) (trc i j p') := by
  intro p p' hne
  refine Set.disjoint_left.2 fun x hx hx' ↦ hne ?_
  have e : tr p' * ((tr p')⁻¹ * x) = tr p * ((tr p)⁻¹ * x) := by simp
  exact tr_inj (det_mt _) (det_mt _) hx.1 hx'.1 (congrArg Subtype.val e)

/-- The volume of the reference ball. -/
def vol0 : ℝ≥0∞ := haar (ball (9 * (32 + 1)))

theorem pack_le {ι : Type} (T : Finset ι) (S K : Set GR) (hS : MeasurableSet S) (t : ι → GR)
    (c : GR) (hd : Pairwise fun p p' ↦ Disjoint ((fun x ↦ (t p)⁻¹ * x) ⁻¹' S)
      ((fun x ↦ (t p')⁻¹ * x) ⁻¹' S))
    (hK : ∀ p ∈ T, ∀ g ∈ S, c * (t p * g) ∈ K) : (T.card : ℝ≥0∞) * haar S ≤ haar K := by
  have h1 : ∑ p ∈ T, haar ((fun x ↦ (t p)⁻¹ * x) ⁻¹' S) =
      haar (⋃ p ∈ T, (fun x ↦ (t p)⁻¹ * x) ⁻¹' S) :=
    (measure_biUnion_finset (fun p _ p' _ h ↦ hd h)
      fun p _ ↦ hS.preimage (measurable_const_mul _)).symm
  have h2 : (⋃ p ∈ T, (fun x ↦ (t p)⁻¹ * x) ⁻¹' S) ⊆ (fun x ↦ c * x) ⁻¹' K := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 hx
    have := hK p hp _ hx
    rwa [mul_inv_cancel_left] at this
  have h3 := (measure_mono (μ := haar) h2).trans (measure_preimage_mul haar c K).le
  rw [← h1] at h3
  simpa using h3

theorem cell_vol (i j : ℕ) : haar (cell i j) ≤ vol0 * (8⁻¹) ^ (i + j) := by
  have h := pack_le (range (8 ^ i) ×ˢ range (8 ^ j)) (cell i j) (ball (9 * (32 + 1)))
    (isClosed_cell i j).measurableSet tr (scG i j) (trc_disj i j) fun p hp g hg ↦
      sc_tr_mem (mem_range.1 (mem_product.1 hp).1) (mem_range.1 (mem_product.1 hp).2) hg
  rw [card_product, card_range, card_range, ← pow_add] at h
  push_cast at h
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by simp))
    (Or.inl (by simp)), mul_comm]
  exact h

/-- The Siegel set in `SL₃(ℝ)`. -/
def siegS : Set GR := {g | Sieg (mt g)}

theorem geom2_ne_top {v r : ℝ≥0∞} (hv : v ≠ ∞) (hr : r < 1) :
    ∑' i : ℕ, ∑' j : ℕ, v * r ^ (i + j) ≠ ∞ := by
  have hs : ∑' i : ℕ, r ^ i ≠ ∞ := by
    rw [ENNReal.tsum_geometric]; exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne'
  simp only [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top hv (ENNReal.mul_ne_top hs hs)

theorem siegS_vol : haar siegS ≠ ∞ := by
  have hsub : siegS ⊆ ⋃ i, ⋃ j, cell i j := fun g hg ↦ by
    obtain ⟨i, j, h⟩ := exists_cell hg; exact Set.mem_iUnion₂.2 ⟨i, j, h⟩
  refine ne_top_of_le_ne_top (geom2_ne_top (v := vol0) (r := 8⁻¹)
    (isCompact_ball _).measure_ne_top (by norm_num)) ?_
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i ↦ ?_))
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j ↦ cell_vol i j)

end

end CubicKernel.Core.BB
