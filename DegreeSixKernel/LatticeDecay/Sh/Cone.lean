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
public import DegreeSixKernel.LatticeDecay.Sh.Cross
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Decay by averaging over shears -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Sh

noncomputable section

open Finset MeasureTheory

/-- A narrow cone around the axis `g = 0`. -/
def cone (f g : Pl → ℝ) (t : ℝ) : Set Pl := {ξ | t * |g ξ| ≤ |f ξ| ∧ f ξ ≠ 0}

theorem meas_cone {f g : Pl → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    MeasurableSet (cone f g t) :=
  (measurableSet_le (f := fun ξ ↦ t * |g ξ|) (g := fun ξ ↦ |f ξ|)
    (continuous_const.mul hg.abs).measurable hf.abs.measurable).inter
    (measurableSet_eq_fun hf.measurable (measurable_const (a := (0 : ℝ)))).compl

theorem cone_disj {a b t : ℝ} {i j : ℕ} (ht : 0 < t) (hij : i ≠ j) (ha : a ≠ 0)
    (hi : t * |b + 3 * i / t * a| ≤ |a|) (hj : t * |b + 3 * j / t * a| ≤ |a|) : False := by
  have e : ∀ k : ℕ, t * |b + 3 * k / t * a| = |t * b + 3 * k * a| := fun k ↦ by
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]; congr 1; field_simp
  rw [e] at hi hj
  have h1 : |(3 * ((i : ℝ) - j)) * a| ≤ 2 * |a| := by
    rw [show 3 * ((i : ℝ) - j) * a = (t * b + 3 * i * a) - (t * b + 3 * j * a) by ring]
    linarith [abs_sub (t * b + 3 * i * a) (t * b + 3 * j * a)]
  have h2 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hij))
    exact_mod_cast this
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
  have := abs_pos.2 ha
  nlinarith

namespace Rep

variable {E : Type} [AddCommGroup E] [Module ℝ E] {R : PRep E}

/-- `y` is the image of `x` under a map acting by `A` on the plane and `B` on its dual. -/
def Img (R : PRep E) (A B : Pl → Pl) (x y : E) : Prop :=
  Continuous B ∧ (∀ ξ v, inner ℝ (B ξ) v = inner ℝ ξ (A v)) ∧ ∀ v, R.cf y y v = R.cf x x (A v)

theorem Img.sm {A B : Pl → Pl} {x y : E} (hc : R.Cont) (h : R.Img A B x y) {Ω : Set Pl}
    (hΩ : MeasurableSet Ω) : R.sm y Ω = R.sm x (B ⁻¹' Ω) :=
  sm_map hc h.1.measurable h.2.1 h.2.2 hΩ

theorem Img.n2 {A B : Pl → Pl} {x y : E} (h : R.Img A B x y) (hA : A 0 = 0) :
    R.n2 y = R.n2 x := by
  have := h.2.2 0; rwa [hA, cf_zero, cf_zero] at this

/-- Average. -/
def avg (n : ℕ) (y : ℕ → E) : E := (n : ℝ)⁻¹ • ∑ i ∈ range n, y i

theorem n2_avg_le {G : Type} [Group G] (R : Rep G E) {n : ℕ} (hn : 0 < n) (y : ℕ → E) {M : ℝ}
    (h : ∀ i < n, R.n2 (y i) ≤ M) : R.n2 (avg n y) ≤ M := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [avg, n2_smul]
  have h1 := R.n2_sum_le (range n) y
  have h2 : ∑ i ∈ range n, R.n2 (y i) ≤ n * M := by
    simpa using sum_le_card_nsmul (range n) _ M fun i hi ↦ h i (mem_range.1 hi)
  rw [card_range] at h1
  calc _ ≤ (n : ℝ)⁻¹ ^ 2 * (n * (n * M)) := by gcongr; exact h1.trans (by gcongr)
    _ = M := by field_simp

/-- Averaging over shears makes the mass in a narrow cone small. -/
theorem sm_avg_le (hc : R.Cont) {f g : Pl → ℝ} (hf : Continuous f) (hg : Continuous g) {t : ℝ}
    (ht : 0 < t) {n : ℕ} (hn : 0 < n) (x : E) (y : ℕ → E) (A B : ℕ → Pl → Pl)
    (hI : ∀ i, R.Img (A i) (B i) x (y i)) (h0 : ∀ i ξ, f (B i ξ) = f ξ)
    (h1 : ∀ i ξ, g (B i ξ) = g ξ + 3 * i / t * f ξ) :
    R.sm (avg n y) (cone f g t) ≤ R.n2 x / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := meas_cone hf hg t
  have hsum : ∑ i ∈ range n, R.sm (y i) (cone f g t) ≤ R.n2 x := by
    rw [sum_congr rfl fun i _ ↦ (hI i).sm hc hm]
    unfold sm
    rw [← measureReal_biUnion_finset, ← sm_univ hc x]
    · exact measureReal_mono (Set.subset_univ _)
    · intro i _ j _ hij
      refine Set.disjoint_left.2 fun ξ hi hj ↦ ?_
      simp only [Set.mem_preimage, cone, Set.mem_ofPred_eq, h0, h1] at hi hj
      exact cone_disj ht hij hi.2 hi.1 hj.1
    · exact fun i _ ↦ hm.preimage (hI i).1.measurable
  rw [avg, sm_smul hc, le_div_iff₀ hn']
  have := sm_sum_le hc (range n) y (cone f g t)
  rw [card_range] at this
  calc _ ≤ (n : ℝ)⁻¹ ^ 2 * (n * R.n2 x) * n := by gcongr; exact this.trans (by gcongr)
    _ = _ := by field_simp

/-- Splitting bound. -/
theorem ip_le_split (hc : R.Cont) (x y : E) {Ω : Set Pl} (hΩ : MeasurableSet Ω) {l M N : ℝ}
    (hl : 0 < l) (hx : R.sm x Ω ≤ M / l ^ 2) (hy : R.sm y Ωᶜ ≤ N / l ^ 2)
    (hx' : R.n2 x ≤ M) (hy' : R.n2 y ≤ N) : R.ip x y ≤ (M + N) / l := by
  rw [← tau_add_compl hc x y hΩ]
  have h1 := tau_le_amgm hc x y Ω hl
  have h2 := tau_le_amgm hc y x Ωᶜ hl
  rw [tau_comm hc] at h2
  have h3 := (sm_le hc y Ω).trans hy'
  have h4 := (sm_le hc x Ωᶜ).trans hx'
  have k1 : R.tau x y Ω ≤ (l * (M / l ^ 2) + N / l) / 2 := h1.trans (by gcongr)
  have k2 : R.tau x y Ωᶜ ≤ (l * (N / l ^ 2) + M / l) / 2 := h2.trans (by gcongr)
  calc _ ≤ (l * (M / l ^ 2) + N / l) / 2 + (l * (N / l ^ 2) + M / l) / 2 := add_le_add k1 k2
    _ = _ := by field_simp; ring

end Rep

end

end LatticeDecay.Sh
end
