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

public import WidomContinuum.Setting
public import WidomContinuum.Energy
public import WidomContinuum.ExteriorMap

@[expose] public section

/-! # Reduction from a continuum to a lemniscate of capacity one -/

namespace WidomContinuum.Proof.Core

open Finset Filter Topology Polynomial

lemma prodNorm_eq {N : ℕ} (x : Fin N → ℂ) (z : ℂ) :
    prodNorm x z = ‖(Fekete.rootPoly x).eval z‖ := by
  rw [Fekete.rootPoly_eval, norm_prod]; rfl

lemma continuous_prodNorm {N : ℕ} (x : Fin N → ℂ) : Continuous (prodNorm x) := by
  unfold prodNorm; fun_prop

lemma root_mem {N : ℕ} (x : Fin N → ℂ) (i : Fin N) : x i ∈ lemniscate x := by
  show prodNorm x (x i) ≤ 1
  rw [prodNorm, prod_eq_zero (mem_univ i) (by simp)]
  norm_num

lemma isCompact_lemniscate {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℂ) :
    IsCompact (lemniscate x) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_prodNorm x) continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1 + ∑ i, ‖x i‖, fun z hz => ?_⟩
  rw [mem_closedBall_zero_iff]
  by_contra h
  push Not at h
  have hlt : ∀ i, 1 < ‖z - x i‖ := fun i => by
    have h1 : ‖x i‖ ≤ ∑ i, ‖x i‖ :=
      single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    have := norm_sub_norm_le z (x i)
    linarith
  have : (1 : ℝ) < prodNorm x z := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    calc (1 : ℝ) = ∏ _i : Fin N, (1 : ℝ) := by simp
      _ < _ := prod_lt_prod_of_nonempty₀ (fun _ _ => one_pos) (fun i _ => hlt i) univ_nonempty
  exact absurd hz (not_le.2 this)

lemma spread_lemniscate {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℂ) :
    ∃ a ∈ lemniscate x, ∃ b ∈ lemniscate x, (1 / 2 : ℝ) ≤ ‖a - b‖ := by
  let a := x ⟨0, hN⟩
  by_contra h
  push Not at h
  have hfar : ∀ i, ‖x i - a‖ < 1 / 2 := fun i => h _ (root_mem x i) _ (root_mem x _)
  have hz : a + 1 / 2 ∈ lemniscate x := by
    show prodNorm x _ ≤ 1
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    calc ‖a + 1 / 2 - x i‖ = ‖(1 / 2 : ℂ) - (x i - a)‖ := by ring_nf
      _ ≤ ‖(1 / 2 : ℂ)‖ + ‖x i - a‖ := norm_sub_le _ _
      _ ≤ 1 := by have := hfar i; norm_num; linarith
  have := h _ hz _ (root_mem x ⟨0, hN⟩)
  change ‖a + 1 / 2 - a‖ < 1 / 2 at this
  norm_num at this

/-- A piece of the lemniscate that is relatively clopen contains a root. -/
lemma exists_root_of_piece {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℂ) {t t' : Set ℂ}
    (ht : IsClosed t) (ht' : IsClosed t') (hcov : lemniscate x ⊆ t ∪ t')
    (hdis : ∀ z ∈ lemniscate x, z ∈ t → z ∈ t' → False) (hne : (lemniscate x ∩ t').Nonempty) :
    ∃ i, x i ∈ t' := by
  set p := Fekete.rootPoly x
  have hL : ∀ z, z ∈ lemniscate x ↔ ‖p.eval z‖ ≤ 1 := fun z => by
    rw [← prodNorm_eq]; rfl
  obtain ⟨z, ⟨hzL, hzt⟩, hmin⟩ := ((isCompact_lemniscate hN x).inter_right ht').exists_isMinOn
    hne p.continuous.norm.continuousOn
  have hzt0 : z ∉ t := fun h => hdis z hzL h hzt
  have hloc : IsLocalMin (norm ∘ fun w => p.eval w) z := by
    filter_upwards [ht.isOpen_compl.mem_nhds hzt0] with w hw
    show ‖p.eval z‖ ≤ ‖p.eval w‖
    by_cases hwL : w ∈ lemniscate x
    · exact hmin ⟨hwL, (hcov hwL).resolve_left hw⟩
    · rw [hL] at hwL hzL
      linarith [not_le.1 hwL]
  rcases Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm
    (Eventually.of_forall fun w => p.differentiableAt) hloc with hc | h0
  · exfalso
    have hinf : Set.Infinite {w | (p - C (p.eval z)).IsRoot w} := by
      refine infinite_of_mem_nhds z ?_
      filter_upwards [hc] with w hw
      simp [IsRoot, hw]
    have := eq_zero_of_infinite_isRoot _ hinf
    have hd : p.natDegree = N := Fekete.rootPoly_natDegree x
    rw [sub_eq_zero] at this
    rw [this, natDegree_C] at hd
    omega
  · rw [Fekete.rootPoly_eval, prod_eq_zero_iff] at h0
    obtain ⟨i, -, hi⟩ := h0
    exact ⟨i, by rwa [← sub_eq_zero.1 hi]⟩

lemma isConnected_lemniscate {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℂ) {K : Set ℂ}
    (hK : IsPreconnected K) (hx : ∀ i, x i ∈ K) (hKL : K ⊆ lemniscate x) :
    IsConnected (lemniscate x) := by
  let i0 : Fin N := ⟨0, hN⟩
  refine ⟨⟨_, root_mem x i0⟩, isPreconnected_closed_iff.2 ?_⟩
  intro t t' ht ht' hcov h1 h2
  by_contra hno
  have hdis : ∀ z ∈ lemniscate x, z ∈ t → z ∈ t' → False := fun z a b c => hno ⟨z, a, b, c⟩
  have hK' := isPreconnected_closed_iff.1 hK t t' ht ht' (hKL.trans hcov)
  obtain ⟨i, hi⟩ := exists_root_of_piece hN x ht ht' hcov hdis h2
  obtain ⟨j, hj⟩ := exists_root_of_piece hN x ht' ht (by rwa [Set.union_comm])
    (fun z a b c => hdis z a c b) h1
  obtain ⟨z, hz, hzt, hzt'⟩ := hK' ⟨_, hx j, hj⟩ ⟨_, hx i, hi⟩
  exact hdis z (hKL hz) hzt hzt'

lemma exists_setting {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hKc : IsPreconnected K) (hx : ∀ i, x i ∈ K)
    (hp : ∀ z ∈ K, prodNorm x z < 1) : ∃ E : Setting, K ⊆ E.L := by
  obtain ⟨f, hf, hinj, him, hev, hlim⟩ := Fekete.exists_exterior_map hK hKc hN x hx
    (fun z hz => by rw [← prodNorm_eq]; exact hp z hz)
  obtain ⟨h, hh, h0, hfh⟩ := Fekete.exists_inverted hf hlim
  have hKL : K ⊆ lemniscate x := fun z hz => (hp z hz).le
  refine ⟨⟨N, x, f, h, hN, isCompact_lemniscate hN x, isConnected_lemniscate hN x hKc hx hKL,
    spread_lemniscate hN x, hf, hinj, ?_, fun w hw => ?_, hh, h0, hfh⟩, hKL⟩
  · change f '' Fekete.exterior = _
    rw [him]
    ext z
    simp [Fekete.outside, lemniscate, prodNorm_eq]
  · rw [← Fekete.rootPoly_eval]; exact hev w hw

/-- Rescaling a monic polynomial. -/
lemma exists_rescale {q : ℂ[X]} (hq : q.Monic) {n : ℕ} (hn : q.natDegree = n) {R : ℝ}
    (hR : 0 < R) : ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧
      ∀ z, ‖p.eval z‖ = R ^ n * ‖q.eval (z / R)‖ := by
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hlin : (C (R : ℂ)⁻¹ * X).natDegree = 1 := natDegree_C_mul_X _ (inv_ne_zero hR0)
  have hlc : (C (R : ℂ)⁻¹ * X).leadingCoeff = (R : ℂ)⁻¹ := by simp
  have hdeg : (q.comp (C (R : ℂ)⁻¹ * X)).natDegree = n := by rw [natDegree_comp, hlin, hn, mul_one]
  refine ⟨C ((R : ℂ) ^ n) * q.comp (C (R : ℂ)⁻¹ * X), ?_, ?_, fun z => ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hlin]; norm_num),
      hq.leadingCoeff, hlc, hn, one_mul, ← mul_pow, mul_inv_cancel₀ hR0, one_pow]
  · rw [natDegree_C_mul (pow_ne_zero _ hR0), hdeg]
  · rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hR.le, div_eq_inv_mul]

/-- Enclose a rescaled copy of `K` in a lemniscate of capacity one. -/
lemma exists_enclosure {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hK2 : K.Nontrivial) {R : ℝ} (hR : Fekete.capacity K < R) :
    ∃ E : Setting, ∀ z ∈ K, z / R ∈ E.L := by
  have hR0 : 0 < R := (Fekete.capacity_nonneg K).trans_lt hR
  have hinf : K.Infinite := hKc.isPreconnected.infinite_of_nontrivial hK2
  obtain ⟨N, hN, hlt⟩ := Fekete.exists_diameter_lt K hR
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨y, hy, hyle⟩ := Fekete.exists_zeros hK m (by omega)
    (Fekete.discriminant_pos_of_infinite hK hinf _) hKc.nonempty
  have hc : Continuous fun z : ℂ => z / R := by fun_prop
  obtain ⟨E, hE⟩ := exists_setting (N := m) (by omega) (fun i => y i / R)
    (hK.image hc) (hKc.isPreconnected.image _ hc.continuousOn)
    (fun i => ⟨_, hy i, rfl⟩) (by
      rintro _ ⟨z, hz, rfl⟩
      have : prodNorm (fun i => y i / R) (z / R) = (∏ i, ‖z - y i‖) / R ^ m := by
        simp only [prodNorm, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      rw [this, div_lt_one (by positivity)]
      exact (hyle z hz).trans_lt
        (pow_lt_pow_left₀ hlt (Fekete.diameter_nonneg _ _) (by omega)))
  exact ⟨E, fun z hz => hE ⟨z, hz, rfl⟩⟩

lemma chebyshev_le {K : Set ℂ} (hK : K.Nonempty) {p : ℂ[X]} (hp : p.Monic) {n : ℕ}
    (hn : p.natDegree = n) {M : ℝ} (hM : ∀ z ∈ K, ‖p.eval z‖ ≤ M) :
    WidomContinuum.chebyshev K n ≤ M := by
  have h1 : WidomContinuum.maxNorm K p ≤ M :=
    csSup_le (hK.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hM z hz)
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨p, hp, hn, rfl⟩) h1
  rintro _ ⟨q, -, -, rfl⟩
  exact Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)

end WidomContinuum.Proof.Core
