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

public import WaveKinetic.Defs

/-!
# Sanity checks

Small cases that confirm the meaning of the definitions in `WaveKinetic.Defs`.
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

@[expose] public section

namespace WaveKinetic.Sanity
open MeasureTheory Set

noncomputable section

/-! ### Exponents and scale -/

theorem beta_34 : beta (3 / 4) = 2 := by norm_num [beta]
theorem gamma_34 : gamma (3 / 4) = 1 / 2 := by norm_num [gamma, beta]
example : beta (2 / 3) = 3 ∧ gamma (2 / 3) = 1 := by norm_num [gamma, beta]

/-- `(2² · 3)² = 144`. -/
example : Lam (3 / 4) 2 3 = 144 := by rw [Lam, beta_34, Real.rpow_two]; norm_num

/-- The divisor in `beta` is positive on the admissible range. -/
theorem beta_gt_one {ρ : ℝ} (h1 : 1 / 2 < ρ) (h2 : ρ < 1) : 1 < beta ρ ∧ 0 < gamma ρ := by
  have : 0 < 2 * ρ - 1 := by linarith
  have hb : 1 < beta ρ := by rw [beta, lt_div_iff₀ this]; linarith
  exact ⟨hb, mul_pos (by linarith) (by linarith)⟩

/-! ### A two-atom measure `δ₀ + 2 δ₂` -/

def mu : Measure ℝ := Measure.dirac 0 + (2 : ENNReal) • Measure.dirac 2

instance : IsFiniteMeasure mu := by
  constructor; simp [mu]

theorem int_mu (f : ℝ → ℝ) : ∫ x, f x ∂mu = f 0 + 2 * f 2 := by
  rw [mu, integral_add_measure (integrable_dirac (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure]
  simp

theorem radon_mu : IsRadon mu := by
  refine ⟨?_, fun R => measure_ne_top _ _⟩
  simp [mu]

example : ¬ IsRadon (Measure.dirac (-1)) := fun h => by simpa using h.1
example : ¬ IsRadon (volume.restrict (Iio 0)) := fun h => by simpa using h.1

theorem W_mu (r : ℝ) (hr : 2 ≤ r) : W mu r = 3 * r - 4 := by
  rw [W, int_mu, max_eq_left (by linarith), max_eq_left (by linarith)]; ring

example : W mu 1 = 1 := by rw [W, int_mu]; norm_num
example : P mu 4 = 2 := by rw [P, W_mu 4 (by norm_num)]; norm_num
example : N mu 1 = 1 ∧ N mu 2 = 3 := by norm_num [N, mu]

theorem normLE_mu : NormLE (3 / 4) mu 3 := fun r hr => by
  have h1 : r ≤ r ^ (2 - 3 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr (show (1 : ℝ) ≤ 2 - 3 / 4 by norm_num)
  have h2 : W mu r ≤ 3 * r := by
    rw [W, int_mu, max_eq_left (by linarith)]
    have : max (r - 2) 0 ≤ r := max_le (by linarith) (by linarith)
    linarith
  linarith

example : InX (3 / 4) mu := ⟨radon_mu, 3, normLE_mu⟩
example : ¬ NormLE (3 / 4) mu (1 / 2) := fun h => by
  have := h 1 le_rfl; rw [W, int_mu] at this; norm_num at this

/-- `A` in `Existence` is automatically nonnegative. -/
theorem nonneg_of_normLE {ρ A : ℝ} {g : Measure ℝ} (h : NormLE ρ g A) : 0 ≤ A := by
  have h0 : 0 ≤ W g 1 := integral_nonneg fun x => le_max_right _ _
  simpa using h0.trans (h 1 le_rfl)

/-- `Measure.prod` is the genuine product for every Radon measure. -/
theorem sfinite_of_radon {g : Measure ℝ} (hg : IsRadon g) : SigmaFinite g :=
  ⟨⟨⟨fun n => Iic (n : ℝ), fun _ => trivial, fun n => (hg.2 n).lt_top,
    iUnion_eq_univ_iff.2 fun x => exists_nat_ge x⟩⟩⟩

example : cube mu univ = 27 := by
  rw [cube, ← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod]
  norm_num [mu]

/-! ### Test functions -/

example : IsCc fun x => max (1 - x) 0 := ⟨by fun_prop, 1, fun x hx => max_eq_right (by linarith)⟩
example : ¬ IsCc fun _ => 1 := fun ⟨_, R, h⟩ => by simpa using h R le_rfl

/-- A bump that is positive at the origin. -/
def bump0 : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem isTest_bump : IsTest bump0 :=
  ⟨bump0.contDiff, 2, fun x hx => bump0.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact hx)⟩
example : bump0 0 = 1 := bump0.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
example : ¬ IsTest fun _ => 1 := fun ⟨_, R, h⟩ => by simpa using h R le_rfl

/-! ### The kernel, evaluated on `φ x = x²` -/

def sq (x : ℝ) : ℝ := x ^ 2

theorem sqrt_eq {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 = x) : √x = y := by
  rw [← h, Real.sqrt_sq hy]

theorem s1 : √(1 : ℝ) = 1 := Real.sqrt_one
theorem s4 : √(4 : ℝ) = 2 := sqrt_eq (by norm_num) (by norm_num)
theorem s16 : √(16 : ℝ) = 4 := sqrt_eq (by norm_num) (by norm_num)
theorem s64 : √(64 : ℝ) = 8 := sqrt_eq (by norm_num) (by norm_num)

/-- `(p, q, s) = (4, 4, 1)`: `1/4 · (49 + 1 - 32) = 9/2`. -/
example : term sq 4 4 1 = 9 / 2 := by norm_num [term, sq, s4, s16]
/-- `p + q - s < 0` gives zero. -/
example : term sq 1 1 4 = 0 := by norm_num [term, sq, s4]
/-- Two of the six permutations contribute `9/2`. -/
example : permKernel sq 1 4 4 = 3 / 2 := by norm_num [permKernel, term, sq, s4, s16]
example : sortedKernel sq 1 4 4 = 3 / 2 := by norm_num [sortedKernel, sq, s16]
example : kernel sq 4 1 4 = 3 / 2 ∧ kernel sq 4 4 1 = 3 / 2 := by
  norm_num [kernel, sortedKernel, sq, s16]

/-- Both parts active: `(32/20 + 234/40)/3 = 149/60`. -/
example : sortedKernel sq 12 16 25 = 149 / 60 := by
  have a : √(400 : ℝ) = 20 := sqrt_eq (by norm_num) (by norm_num)
  have b : √(1 / 1600 : ℝ) = 1 / 40 := sqrt_eq (by norm_num) (by norm_num)
  norm_num [sortedKernel, sq, a, b]

/-- On the boundary: `32/4/3 = 8/3`. -/
example : kernel sq 4 0 4 = 8 / 3 := by norm_num [kernel, sortedKernel, sq, s16]
example : kernel sq 0 0 4 = 0 := by norm_num [kernel, sortedKernel]

/-- For `a ≤ b ≤ c` in `[0, ∞)` every divisor and radicand actually used is positive. -/
theorem sorted_safe {a b c : ℝ} (hbc : b ≤ c) (hb : ¬ b ≤ 0) :
    0 < b * c ∧ (¬ a + b - c ≤ 0 → 0 < a * b * c ∧ 0 < a + b - c) := by
  push Not at hb
  have hc : 0 < c := hb.trans_le hbc
  refine ⟨mul_pos hb hc, fun h => ?_⟩
  push Not at h
  have : 0 < a := by linarith
  exact ⟨by positivity, h⟩

/-- `kernel` sorts its arguments. -/
theorem sort_spec (x y z : ℝ) :
    let a := min (min x y) z
    let b := max (min x y) (min (max x y) z)
    let c := max (max x y) z
    a ≤ b ∧ b ≤ c ∧ a + b + c = x + y + z := by
  simp only [min_def, max_def]
  split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- A single atom does not collide with itself. -/
example (φ : ℝ → ℝ) : collision (Measure.dirac 4) φ = 0 := by
  simp [collision, cube, Measure.dirac_prod_dirac, kernel, sortedKernel]
  ring

theorem int_add {m n : Measure (ℝ × ℝ × ℝ)} (f : ℝ × ℝ × ℝ → ℝ) (hm : Integrable f m)
    (hn : Integrable f n) : ∫ x, f x ∂(m + n) = (∫ x, f x ∂m) + ∫ x, f x ∂n :=
  integral_add_measure hm hn

/-- With `δ₀ + δ₄`, the three triples `(0, 4, 4)` each give `8/3`. -/
example : collision (Measure.dirac 0 + Measure.dirac 4) sq = 8 := by
  simp only [collision, cube, Measure.prod_add, Measure.add_prod, Measure.dirac_prod_dirac]
  simp (disch := simp [integrable_add_measure, integrable_dirac]) only [int_add, integral_dirac]
  norm_num [kernel, sortedKernel, sq, s16]

/-! ### The front -/

/-- `g t = (1 + t) δ₀`, so `W t r = (1 + t) r`. -/
def grow (t : ℝ) : Measure ℝ := ENNReal.ofReal (1 + t) • Measure.dirac 0

theorem W_grow {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) : W (grow t) r = (1 + t) * r := by
  simp [W, grow, integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ 1 + t by linarith), hr]

example : front grow (1 / 2) = 1 := by
  have : frontSet grow (1 / 2) = {1} := by
    ext r; simp only [frontSet, mem_union, mem_ofPred_eq, mem_singleton_iff, or_iff_right_iff_imp]
    rintro ⟨hr, h⟩
    rw [W_grow le_rfl (by linarith), W_grow (by norm_num) (by linarith)] at h; linarith
  rw [front, this, csSup_singleton]

/-- A measure whose ramp transform has doubled up to `r = 5`. -/
def cut (t : ℝ) : Measure ℝ :=
  if t = 0 then Measure.dirac 0 + (2 : ENNReal) • Measure.dirac 5 else (2 : ENNReal) • Measure.dirac 0

theorem front_cut : front cut 1 = 5 := by
  have : frontSet cut 1 = Icc 1 5 := by
    ext r
    simp only [frontSet, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_Icc]
    have key : 1 ≤ r → (2 * W (cut 0) r ≤ W (cut 1) r ↔ r ≤ 5) := fun hr => by
      simp only [W, cut, ↓reduceIte, one_ne_zero]
      rw [integral_add_measure (integrable_dirac (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp))]
      simp only [integral_smul_measure, integral_dirac, sub_zero, smul_eq_mul,
        max_eq_left (show 0 ≤ r by linarith)]
      norm_num
      constructor
      · intro h; by_contra h'; rw [max_eq_left (by linarith)] at h; linarith
      · intro h; rw [max_eq_right (by linarith)]; linarith
    constructor
    · rintro (⟨hr, h⟩ | rfl)
      · exact ⟨hr, (key hr).1 h⟩
      · norm_num
    · rintro ⟨hr, h⟩; exact Or.inl ⟨hr, (key hr).2 h⟩
  rw [front, this, csSup_Icc (by norm_num)]

/-! ### Self-similar evolution -/

/-- `t = 4`, `ρ = 3/4`: the atom at `1` moves to `16` with mass `2`. -/
example : selfSimilar (3 / 4) (Measure.dirac 1) 4 = (2 : ENNReal) • Measure.dirac 16 := by
  have : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by rw [← Real.sqrt_eq_rpow, s4]
  rw [selfSimilar, gamma_34, beta_34, this, Real.rpow_two, Measure.map_dirac' (by fun_prop)]
  norm_num

/-! ### Weak solutions -/

/-- The zero measure is a (trivial) weak solution and profile. -/
theorem zero_sol (ρ : ℝ) (I : Set ℝ) : IsWeakSolution ρ I fun _ => 0 := by
  refine ⟨fun _ _ => ⟨⟨by simp, by simp⟩, 0, by simp [NormLE, W]⟩, fun _ _ => continuousOn_const,
    fun _ _ _ _ _ => ⟨0, by simp [NormLE, W]⟩, fun _ _ _ _ _ _ _ => by simp [collision, cube]⟩

/-- A constant curve with nonzero collision is no weak solution. -/
theorem const_not_sol {ρ : ℝ} {g : Measure ℝ} {φ : ℝ → ℝ} (hφ : IsTest φ)
    (h : collision g φ ≠ 0) : ¬ IsWeakSolution ρ (Ici 0) fun _ => g := fun hs => by
  have := hs.weak 0 (mem_Ici.2 le_rfl) 1 (mem_Ici.2 zero_le_one) one_pos φ hφ
  simp at this; exact h this.symm

end
end WaveKinetic.Sanity
