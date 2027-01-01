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

public import WidomContinuum.Assembly

/-!
# Sanity checks

Checks on the meaning of the definitions in `Challenge.lean`. None of them is selected for
comparison.
-/

@[expose] public section

namespace WidomContinuum.Sanity

open Polynomial MeasureTheory

/-- On a compact set the capacity is the transfinite diameter. -/
theorem tendsto_diameter {K : Set ℂ} (hK : IsCompact K) :
    Filter.Tendsto (Proof.Core.Fekete.diameter K) Filter.atTop (nhds (capacity K)) := by
  have : capacity K = Proof.Core.Fekete.capacity K := Proof.Core.Fekete.logCapacity_eq hK
  rw [this]; exact Proof.Core.Fekete.tendsto_diameter hK

theorem le_maxNorm {K : Set ℂ} (hK : IsCompact K) (p : ℂ[X]) {z : ℂ} (hz : z ∈ K) :
    ‖p.eval z‖ ≤ maxNorm K p :=
  le_csSup (hK.image p.continuous.norm).bddAbove ⟨z, hz, rfl⟩

theorem maxNorm_nonneg (K : Set ℂ) (p : ℂ[X]) : 0 ≤ maxNorm K p :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)

theorem cheb_nonempty (K : Set ℂ) (n : ℕ) :
    {t : ℝ | ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ t = maxNorm K p}.Nonempty :=
  ⟨_, X ^ n, monic_X_pow n, natDegree_X_pow n, rfl⟩

/-- Szegő's lower bound `W_n ≥ 1`. -/
theorem one_le_widom {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hc : 0 < capacity K) (n : ℕ) : 1 ≤ widom K n := by
  unfold widom
  rw [le_div_iff₀ (by positivity), one_mul]
  refine le_csInf (cheb_nonempty K n) ?_
  rintro _ ⟨p, hp, rfl, rfl⟩
  have : capacity K = Proof.Core.Fekete.capacity K := Proof.Core.Fekete.logCapacity_eq hK
  rw [this]
  exact Proof.Core.Fekete.capacity_pow_le_of_monic hK hp (maxNorm_nonneg K p)
    (fun z hz => le_maxNorm hK p hz) hne

/-- The main theorem in a form that uses neither `sInf` nor `sSup` in its conclusion. -/
theorem explicit_form : ∃ C : ℝ, ∀ K : Set ℂ, IsCompact K → IsConnected K → K.Nontrivial →
    0 < capacity K ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ ∀ z ∈ K, ‖p.eval z‖ ≤ C * capacity K ^ n := by
  obtain ⟨C, hC⟩ := Proof.main
  refine ⟨C + 1, fun K hK hKc hK2 => ?_⟩
  obtain ⟨hc, hb⟩ := hC K hK hKc hK2
  refine ⟨hc, fun n hn => ?_⟩
  have hpos : 0 < capacity K ^ n := by positivity
  have h1 : chebyshev K n ≤ C * capacity K ^ n := (div_le_iff₀ hpos).1 (hb n hn)
  have h2 : chebyshev K n < (C + 1) * capacity K ^ n := by nlinarith
  obtain ⟨_, ⟨p, hp, hpn, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (cheb_nonempty K n) h2
  exact ⟨p, hp, hpn, fun z hz => (le_maxNorm hK p hz).trans hlt.le⟩

/-- A compact set of positive capacity has more than one point. -/
theorem nontrivial_of_cap_pos {K : Set ℂ} (hK : IsCompact K) (hc : 0 < capacity K) :
    K.Nontrivial := by
  have : capacity K = Proof.Core.Fekete.capacity K := Proof.Core.Fekete.logCapacity_eq hK
  rw [this] at hc
  by_contra h
  rw [Set.not_nontrivial_iff] at h
  have hd : Proof.Core.Fekete.discriminant K 2 ≤ 0 := by
    refine Proof.Core.Fekete.discriminant_le le_rfl fun w hw => ?_
    have : w 0 = w 1 := h (hw 0) (hw 1)
    simp [Proof.Core.Fekete.pairProduct, Finset.univ_fin2, this]
  have h2 : Proof.Core.Fekete.diameter K 2 ≤ 0 := by
    unfold Proof.Core.Fekete.diameter
    rw [le_antisymm hd (Proof.Core.Fekete.discriminant_nonneg K 2), Real.zero_rpow (by norm_num)]
  linarith [Proof.Core.Fekete.capacity_le_diameter K (le_refl 2)]

/-- Rubin, Problem 5.1: compact connected with positive capacity has bounded `W_n`. -/
theorem bounded_of_capacity_pos (E : Set ℂ) (hE : IsCompact E) (hEc : IsConnected E) (hc : 0 < capacity E) :
    BddAbove ((fun n : ℕ => widom E n) '' Set.Ici 1) := by
  obtain ⟨C, hC⟩ := Proof.main
  exact ⟨C, by rintro _ ⟨n, hn, rfl⟩; exact (hC E hE hEc (nontrivial_of_cap_pos hE hc)).2 n hn⟩

/-- Pommerenke, Problem 4.4: for a plane continuum with `cap E = 1`, `M_n` is bounded. -/
theorem bounded_of_capacity_one (E : Set ℂ) (hE : IsCompact E) (hEc : IsConnected E)
    (hc : capacity E = 1) : ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → chebyshev E n ≤ M := by
  obtain ⟨C, hC⟩ := Proof.main
  refine ⟨C, fun n hn => ?_⟩
  have := (hC E hE hEc (nontrivial_of_cap_pos hE (by rw [hc]; norm_num))).2 n hn
  simpa [widom, hc] using this

/-- `K` has positive capacity and `W_n(K) ≥ 1` for all `n ≥ 1`. -/
def Covered (K : Set ℂ) : Prop := 0 < capacity K ∧ ∀ n : ℕ, 1 ≤ n → 1 ≤ widom K n

theorem covered {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (hK2 : K.Nontrivial) :
    Covered K := by
  obtain ⟨C, hC⟩ := Proof.main
  have hc := (hC K hK hKc hK2).1
  exact ⟨hc, fun n _ => one_le_widom hK hKc.nonempty hc n⟩

/-- A segment, at any position and scale. -/
theorem segment_covered (a b : ℂ) (h : a ≠ b) : Covered (segment ℝ a b) := by
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact covered hc ⟨⟨a, left_mem_segment ℝ a b⟩, (convex_segment a b).isPreconnected⟩
    ⟨a, left_mem_segment ℝ a b, b, right_mem_segment ℝ a b, h⟩

/-- A circle: a continuum with a hole. -/
theorem circle_covered (c : ℂ) {r : ℝ} (hr : 0 < r) : Covered (Metric.sphere c r) := by
  refine covered (isCompact_sphere c r)
    (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) c hr.le)
    ⟨c + r, ?_, c - r, ?_, ?_⟩
  · simp [abs_of_pos hr]
  · simp [abs_of_pos hr]
  · intro h
    have : (2 : ℂ) * r = 0 := by linear_combination h
    simp [hr.ne'] at this

/-- A disc. -/
theorem disc_covered (c : ℂ) {r : ℝ} (hr : 0 < r) : Covered (Metric.closedBall c r) := by
  refine covered (isCompact_closedBall c r) (Metric.isConnected_closedBall hr.le)
    ⟨c, Metric.mem_closedBall_self hr.le, c + r, ?_, ?_⟩
  · simp [abs_of_pos hr]
  · intro h; simp [hr.ne'] at h

/-- The topologist's sine curve: a continuum that is not locally connected. -/
noncomputable def sineGraph : Set ℂ :=
  (fun t : ℝ => (⟨t, Real.sin (1 / t)⟩ : ℂ)) '' Set.Ioc 0 1

theorem sine_curve_covered : Covered (closure sineGraph) := by
  have hcont : ContinuousOn (fun t : ℝ => (⟨t, Real.sin (1 / t)⟩ : ℂ))
      (Set.Ioc 0 1) := by
    have hs : ContinuousOn (fun t : ℝ => Real.sin (1 / t)) (Set.Ioc 0 1) :=
      Real.continuous_sin.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun t ht => ht.1.ne')
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hs)
  have hpre : IsPreconnected sineGraph := isPreconnected_Ioc.image _ hcont
  have hb : Bornology.IsBounded sineGraph := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only
    rw [abs_of_pos ht.1]
    linarith [Real.abs_sin_le_one (1 / t), ht.2]
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have h2 : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine covered (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
    ⟨⟨_, subset_closure ⟨1, h1, rfl⟩⟩, hpre.closure⟩
    ⟨_, subset_closure ⟨1, h1, rfl⟩, _, subset_closure ⟨1 / 2, h2, rfl⟩, ?_⟩
  intro h
  have := congrArg Complex.re h
  norm_num at this

end WidomContinuum.Sanity
