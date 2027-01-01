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
public import CubicKernel.Shell.Low1

@[expose] public section

/-! # Covering a neighbourhood by translates of the small set -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

/-- The small set. -/
def smallS (X : ℝ) : Set GR := {e | nrm e ≤ 1 ∧ |mt e 2 0| ≤ (X ^ 3)⁻¹ ∧ |mt e 2 1| ≤ (X ^ 3)⁻¹}

theorem small_of {X : ℝ} {e : GR} (h : e ∈ smallS X) : Small X e := ⟨near_of_nrm h.1, h.2⟩

theorem isClosed_smallS (X : ℝ) : IsClosed (smallS X) :=
  (isClosed_ball 1).inter ((isClosed_le (cont_ent 2 0).abs continuous_const).inter
    (isClosed_le (cont_ent 2 1).abs continuous_const))

theorem isCompact_smallS (X : ℝ) : IsCompact (smallS X) :=
  (isCompact_ball 1).of_isClosed_subset (isClosed_smallS X) fun _ h ↦ h.1

/-- Solving the `2 × 2` system. -/
theorem solve2 {a b c d u v : ℝ} (ha : |a - 1| ≤ 1 / 100) (hb : |b| ≤ 1 / 100)
    (hc : |c| ≤ 1 / 100) (hd : |d - 1| ≤ 1 / 100) (hu : |u| ≤ 1 / 100) (hv : |v| ≤ 1 / 100) :
    ∃ p q : ℝ, |p| ≤ 1 / 50 ∧ |q| ≤ 1 / 50 ∧ p * a + q * c = u ∧ p * b + q * d = v := by
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have hbc : |b * c| ≤ 1 / 10000 := by
    rw [abs_mul]; exact (mul_le_mul hb hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨e1, e2⟩ := abs_le.1 hbc
  have had : 0.98 ≤ a * d := by nlinarith
  have hΔ : 0.97 ≤ a * d - b * c := by linarith
  have hΔ0 : 0 < a * d - b * c := by linarith
  have bd : ∀ {u v c d : ℝ}, |u| ≤ 1 / 100 → |v| ≤ 1 / 100 → |c| ≤ 1 / 100 → |d| ≤ 1.01 →
      |u * d - v * c| ≤ 0.0102 := fun {u v c d} hu hv hc hd ↦ by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul hu hd (abs_nonneg d) (by norm_num)
    have := mul_le_mul hv hc (abs_nonneg c) (by norm_num)
    linarith
  refine ⟨(u * d - v * c) / (a * d - b * c), (v * a - u * b) / (a * d - b * c), ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hΔ0, div_le_iff₀ hΔ0]
    linarith [bd hu hv hc (abs_le.2 ⟨by linarith, by linarith⟩ : |d| ≤ 1.01)]
  · rw [abs_div, abs_of_pos hΔ0, div_le_iff₀ hΔ0]
    linarith [bd hv hu hb (abs_le.2 ⟨by linarith, by linarith⟩ : |a| ≤ 1.01)]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ0.ne']; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ0.ne']; ring

/-- Grid points. -/
def grid (N : ℕ) : Finset ℤ := Icc (-(N : ℤ)) N

theorem card_grid (N : ℕ) : (grid N).card = 2 * N + 1 := by simp [grid]; omega

/-- Grid coordinate. -/
def gc (N : ℕ) (k : ℤ) : ℝ := k / (4 * N)

theorem exists_grid {N : ℕ} (hN : 100 ≤ N) {p : ℝ} (hp : |p| ≤ 1 / 50) :
    ∃ k ∈ grid N, |gc N k| ≤ 1 / 40 ∧ |p - gc N k| ≤ 1 / (4 * N) := by
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (0 : ℝ) < 4 * N := by positivity
  have f1 := Int.floor_le (4 * N * p)
  have f2 := Int.lt_floor_add_one (4 * N * p)
  set k := ⌊4 * (N : ℝ) * p⌋
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have k1 : -(4 * N / 50) - 1 ≤ (k : ℝ) := by nlinarith
  have k2 : (k : ℝ) ≤ 4 * N / 50 := by nlinarith
  have hdiff : |p - gc N k| ≤ 1 / (4 * N) := by
    rw [gc, show p - k / (4 * N) = (4 * N * p - k) / (4 * N) by field_simp, abs_div,
      abs_of_pos h4, abs_of_nonneg (by linarith)]
    gcongr; linarith
  refine ⟨k, ?_, ?_, hdiff⟩
  · rw [grid, mem_Icc]
    constructor
    · have : ((-(N : ℤ) : ℤ) : ℝ) ≤ k := by push_cast; linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · rw [gc, abs_div, abs_of_pos h4, div_le_iff₀ h4]
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem err_le {p q p' q' a c u ε : ℝ} (h : p * a + q * c = u) (hp : |p - p'| ≤ ε)
    (hq : |q - q'| ≤ ε) (ha : |a| ≤ 2) (hc : |c| ≤ 2) : |-p' * a + -q' * c + u| ≤ 4 * ε := by
  have hε := (abs_nonneg _).trans hp
  rw [show -p' * a + -q' * c + u = (p - p') * a + (q - q') * c by rw [← h]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul hp ha (abs_nonneg a) hε, mul_le_mul hq hc (abs_nonneg c) hε]

theorem exists_cover_pt {X : ℝ} {N : ℕ} (hN : 100 ≤ N) (hX : 0 < X) (hXN : X ^ 3 ≤ N) {g : GR}
    (hg : nrm g ≤ 1 / 100) : ∃ k ∈ grid N, ∃ l ∈ grid N, lo (-gc N k) (-gc N l) * g ∈ smallS X := by
  have hn := near_of_nrm hg
  have off : ∀ i j : Fin 3, i ≠ j → |mt g i j| ≤ 1 / 100 := fun i j h ↦ by
    simpa [Matrix.one_apply_ne h] using hn i j
  have on : ∀ i : Fin 3, |mt g i i - 1| ≤ 1 / 100 := fun i ↦ by simpa using hn i i
  have two : ∀ i j, |mt g i j| ≤ 2 := fun i j ↦ by
    have h2 : |(1 : M3 ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
    linarith [abs_sub_abs_le_abs_sub (mt g i j) ((1 : M3 ℝ) i j), hn i j]
  obtain ⟨p, q, hp, hq, e0, e1⟩ := solve2 (on 0) (off 0 1 (by decide)) (off 1 0 (by decide)) (on 1)
    (off 2 0 (by decide)) (off 2 1 (by decide))
  obtain ⟨k, hk, hk1, hk2⟩ := exists_grid hN hp
  obtain ⟨l, hl, hl1, hl2⟩ := exists_grid hN hq
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 4 * (1 / (4 * (N : ℝ))) ≤ (X ^ 3)⁻¹ := by
    rw [show 4 * (1 / (4 * (N : ℝ))) = (N : ℝ)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hXN
  refine ⟨k, hk, l, hl, ?_, ?_, ?_⟩
  · exact ((near_lo_mul hn (s := 1 / 40) (p := -gc N k) (q := -gc N l) (by rwa [abs_neg])
      (by rwa [abs_neg])).nrm_le).trans (by norm_num)
  · rw [lo_mul_bot]; exact (err_le e0 hk2 hl2 (two _ _) (two _ _)).trans hε
  · rw [lo_mul_bot]; exact (err_le e1 hk2 hl2 (two _ _) (two _ _)).trans hε

/-- The small set has volume `≫ X⁻⁶`. -/
theorem exists_vol_smallS : ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 10 ≤ X →
    c / X ^ 6 ≤ haar.real (smallS X) := by
  have hpos : 0 < haar.real (ball (1 / 100)) := ENNReal.toReal_pos
    (haar.measure_pos_of_mem_nhds (ball_mem_nhds (by norm_num))).ne'
    (isCompact_ball _).measure_ne_top
  refine ⟨haar.real (ball (1 / 100)) / 25, by positivity, fun X hX ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hX3 : (1000 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX 3; norm_num at this; exact this
  set N := ⌈X ^ 3⌉₊
  have hN1 : X ^ 3 ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < X ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 100 ≤ N := by exact_mod_cast (show (100 : ℝ) ≤ N by linarith)
  let G2 := grid N ×ˢ grid N
  let U : ℤ × ℤ → Set GR := fun kl ↦ (lo (-gc N kl.1) (-gc N kl.2) * ·) ⁻¹' smallS X
  have hcov : ball (1 / 100) ⊆ ⋃ kl ∈ G2, U kl := fun g hg ↦ by
    obtain ⟨k, hk, l, hl, h⟩ := exists_cover_pt hN hX0 hN1 hg
    exact Set.mem_iUnion₂.2 ⟨(k, l), by simp [G2, hk, hl], h⟩
  have hle : haar (ball (1 / 100)) ≤ G2.card * haar (smallS X) := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp [U]
  have hfin := (isCompact_smallS X).measure_ne_top (μ := haar)
  have hle' : haar.real (ball (1 / 100)) ≤ G2.card * haar.real (smallS X) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  have hcard : (G2.card : ℝ) ≤ 25 * X ^ 6 := by
    simp only [G2, card_product, card_grid]; push_cast
    have : (2 * N + 1 : ℝ) ≤ 5 * X ^ 3 := by linarith
    calc _ ≤ (5 * X ^ 3) * (5 * X ^ 3) := by gcongr
      _ = _ := by ring
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith [measureReal_nonneg (μ := haar) (s := smallS X)]

end

end CubicKernel.Core.Sh
