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

/-!
# Duality

Finite duality for the Chebyshev problem and the dual bound on a level line (Section 5).
-/

@[expose] public section

section

/-! # Finite duality for the Chebyshev problem -/

namespace WidomContinuum.Proof.Core

open Finset Polynomial

noncomputable section

/-- Value at `z` of the polynomial with coefficients `c`. -/
def lowEval {n : ℕ} (c : Fin n → ℂ) (z : ℂ) : ℂ := ∑ j : Fin n, c j * z ^ (j : ℕ)

def lowPoly {n : ℕ} (c : Fin n → ℂ) : ℂ[X] := ∑ j : Fin n, C (c j) * X ^ (j : ℕ)

lemma eval_lowPoly {n : ℕ} (c : Fin n → ℂ) (z : ℂ) : (lowPoly c).eval z = lowEval c z := by
  simp [lowPoly, lowEval, eval_finsetSum]

lemma degree_lowPoly {n : ℕ} (c : Fin n → ℂ) : (lowPoly c).degree < n := by
  refine mem_degreeLT.1 (Submodule.sum_mem _ fun j _ => mem_degreeLT.2 ?_)
  rw [← smul_eq_C_mul]
  exact (degree_smul_le _ _).trans_lt (by rw [degree_X_pow]; exact_mod_cast j.2)

lemma coeff_lowPoly {n : ℕ} (c : Fin n → ℂ) (i : Fin n) : (lowPoly c).coeff i = c i := by
  rw [lowPoly, finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, if_neg (fun h => hj (Fin.ext h.symm))]
  · simp

def evalMap {ι : Type*} (n : ℕ) (z : ι → ℂ) : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun c i := lowEval c (z i)
  map_add' a b := by ext i; simp [lowEval, add_mul, sum_add_distrib]
  map_smul' a b := by ext i; simp [lowEval, mul_sum, mul_assoc]

lemma evalMap_apply {ι : Type*} (n : ℕ) (z : ι → ℂ) (c : Fin n → ℂ) (i : ι) :
    evalMap n z c i = lowEval c (z i) := rfl

lemma continuous_lowEval {n : ℕ} (z : ℂ) : Continuous fun c : Fin n → ℂ => lowEval c z := by
  unfold lowEval; fun_prop

/-- If every monic polynomial of degree `n` exceeds `A` somewhere on `L`, this already happens
on a finite subset. -/
lemma exists_finite_witness {L : Set ℂ} (hL : L.Infinite) {n : ℕ} {A : ℝ}
    (hA : ∀ p : ℂ[X], p.Monic → p.natDegree = n → ∃ z ∈ L, A < ‖p.eval z‖) :
    ∃ F : Finset ℂ, (∀ z ∈ F, z ∈ L) ∧
      ∀ c : Fin n → ℂ, ∃ z ∈ F, A < ‖z ^ n + lowEval c z‖ := by
  classical
  have hA' : ∀ c : Fin n → ℂ, ∃ z ∈ L, A < ‖z ^ n + lowEval c z‖ := fun c => by
    have hd := degree_lowPoly c
    obtain ⟨z, hz, h⟩ := hA (X ^ n + lowPoly c) (monic_X_pow_add hd)
      (natDegree_eq_of_degree_eq_some (by
        rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]))
    exact ⟨z, hz, by simpa [eval_lowPoly] using h⟩
  obtain ⟨F0, hF0, hcard⟩ := hL.exists_subset_card_eq n
  let T := evalMap n (fun z : F0 => (z : ℂ))
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h0 : lowPoly c = 0 := by
      refine eq_zero_of_degree_lt_of_eval_finset_eq_zero F0 (by rw [hcard]; exact degree_lowPoly c)
        fun z hz => ?_
      rw [eval_lowPoly]; exact congrFun hc ⟨z, hz⟩
    ext i
    rw [← coeff_lowPoly c i, h0]; simp
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hT
  let S : ℂ → Set (Fin n → ℂ) := fun z => {c | ‖z ^ n + lowEval c z‖ ≤ A}
  have hS : ∀ z, IsClosed (S z) := fun z =>
    isClosed_le (continuous_const.add (continuous_lowEval z)).norm continuous_const
  let S0 : Set (Fin n → ℂ) := ⋂ z ∈ F0, S z
  have hS0c : IsClosed S0 := isClosed_biInter fun z _ => hS z
  have hS0 : IsCompact S0 := by
    refine Metric.isCompact_of_isClosed_isBounded hS0c ?_
    have hb : Bornology.IsBounded (T '' S0) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨max A 0 + ‖fun z : F0 => (z : ℂ) ^ n‖, ?_⟩
      rintro _ ⟨c, hc, rfl⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
      have h1 : ‖(z : ℂ) ^ n + lowEval c z‖ ≤ A := Set.mem_iInter₂.1 hc z z.2
      have h2 : ‖(z : ℂ) ^ n‖ ≤ ‖fun z : F0 => (z : ℂ) ^ n‖ :=
        norm_le_pi_norm (fun z : F0 => (z : ℂ) ^ n) z
      have h3 := norm_sub_le ((z : ℂ) ^ n + lowEval c z) ((z : ℂ) ^ n)
      rw [add_sub_cancel_left] at h3
      change ‖lowEval c z‖ ≤ _
      linarith [le_max_left A 0]
    exact (hK.isBounded_preimage hb).subset (Set.subset_preimage_image _ _)
  obtain ⟨u, hu⟩ := hS0.elim_finite_subfamily_closed (fun z : L => S z) (fun z => hS z) (by
    rw [Set.disjoint_left]
    intro c _ hc
    obtain ⟨z, hz, h⟩ := hA' c
    exact absurd (Set.mem_iInter.1 hc ⟨z, hz⟩) (not_le.2 h))
  refine ⟨F0 ∪ u.image Subtype.val, fun z hz => ?_, fun c => ?_⟩
  · rcases mem_union.1 hz with h | h
    · exact hF0 h
    · obtain ⟨w, -, rfl⟩ := mem_image.1 h; exact w.2
  · by_contra hno
    push Not at hno
    refine Set.disjoint_left.1 hu (Set.mem_iInter₂.2 fun z hz => hno z (mem_union_left _ hz)) ?_
    exact Set.mem_iInter₂.2 fun z hz => hno z (mem_union_right _ (mem_image_of_mem _ hz))

/-- Duality on a finite set. -/
lemma exists_dual_finite {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (z : ι → ℂ) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ c : Fin n → ℂ, ∃ i, A < ‖z i ^ n + lowEval c (z i)‖) :
    ∃ c : ι → ℂ, ∑ i, ‖c i‖ ≤ 1 ∧ (∀ j < n, ∑ i, c i * z i ^ j = 0) ∧
      A ≤ ‖∑ i, c i * z i ^ n‖ := by
  let W : Submodule ℂ (ι → ℂ) := LinearMap.range (evalMap n z)
  let v : ι → ℂ := fun i => z i ^ n
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℂ (Submodule.Quotient.mk v : (ι → ℂ) ⧸ W)
  let ℓ : (ι → ℂ) → ℂ := fun f => g (Submodule.Quotient.mk f)
  have hℓ : ∀ f, ‖ℓ f‖ ≤ ‖f‖ := fun f =>
    (g.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans
      (Submodule.Quotient.norm_mk_le _ f))
  let c : ι → ℂ := fun i => ℓ (fun j => if i = j then 1 else 0)
  have hrep : ∀ f : ι → ℂ, ∑ i, c i * f i = ℓ f := fun f => by
    have := LinearMap.pi_apply_eq_sum_univ (g.toLinearMap ∘ₗ W.mkQ) f
    refine Eq.trans ?_ this.symm
    refine sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
    rfl
  refine ⟨c, ?_, fun j hj => ?_, ?_⟩
  · let u : ι → ℂ := fun i => (starRingEnd ℂ) (c i) / ‖c i‖
    have hu : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      simp only [u, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    have hval : ∑ i, c i * u i = ((∑ i, ‖c i‖ : ℝ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun i _ => ?_
      simp only [u]
      rw [mul_div_assoc', Complex.mul_conj']
      by_cases h : c i = 0
      · simp [h]
      · have : (‖c i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
        field_simp
    have := (hℓ u).trans hu
    rw [← hrep, hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    exact this
  · rw [hrep]
    have : (Submodule.Quotient.mk (fun i => z i ^ j) : (ι → ℂ) ⧸ W) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨Pi.single ⟨j, hj⟩ 1, ?_⟩
      ext i
      simp [evalMap_apply, lowEval, Pi.single_apply]
    simp [ℓ, this]
  · rw [hrep]
    change A ≤ ‖g _‖
    rw [hgv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    refine (QuotientAddGroup.le_norm_iff (S := W.toAddSubgroup)).2 ?_
    intro m hm
    have hm' : m - v ∈ W := (Submodule.Quotient.eq W).1 hm
    obtain ⟨a, ha⟩ := hm'
    obtain ⟨i, hi⟩ := hA a
    have : m i = z i ^ n + lowEval a (z i) := by
      have := congrFun ha i
      rw [evalMap_apply, Pi.sub_apply] at this
      rw [this]; simp [v]
    exact (this ▸ hi).le.trans (norm_le_pi_norm m i)

end

end WidomContinuum.Proof.Core

end

section

/-! # The dual bound on the level line (Section 5) -/

namespace WidomContinuum.Proof.Core

open Finset Filter Topology Metric Real MeasureTheory

lemma wpt_eq (s θ : ℝ) : wpt s θ = circleMap 0 (exp s) θ := by
  rw [wpt, Complex.exp_add, circleMap_zero, Complex.ofReal_exp]

lemma norm_wpt (s θ : ℝ) : ‖wpt s θ‖ = exp s := by
  rw [wpt_eq, norm_circleMap_zero, abs_of_pos (exp_pos _)]

lemma wpt_mem {s : ℝ} (hs : 0 < s) (θ : ℝ) : wpt s θ ∈ ext := by
  show 1 < ‖wpt s θ‖
  rw [norm_wpt]; exact one_lt_exp_iff.2 hs

lemma continuous_wpt (s : ℝ) : Continuous (wpt s) := by
  unfold wpt; fun_prop

lemma inv_mem_ext {u : ℂ} (hu : u ≠ 0) (h : u ∈ ball (0 : ℂ) 1) : u⁻¹ ∈ ext := by
  rw [mem_ball_zero_iff] at h
  show 1 < ‖u⁻¹‖
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.2 hu)).2 h

namespace Setting
variable (E : Setting)

lemma ψ_notMem {w : ℂ} (hw : w ∈ ext) : E.ψ w ∉ E.L := by
  have : E.ψ w ∈ E.ψ '' ext := ⟨w, hw, rfl⟩
  rwa [E.image] at this

lemma continuous_pt {s : ℝ} (hs : 0 < s) : Continuous (E.pt s) :=
  E.holo.continuousOn.comp_continuous (continuous_wpt s) (wpt_mem hs)

lemma continuous_dist {s : ℝ} (hs : 0 < s) : Continuous (E.dist s) :=
  (continuous_infDist_pt _).comp (E.continuous_pt hs)

lemma dist_pos {s : ℝ} (hs : 0 < s) (θ : ℝ) : 0 < E.dist s θ :=
  (E.compact.isClosed.notMem_iff_infDist_pos E.connected.nonempty).1 (E.ψ_notMem (wpt_mem hs θ))

lemma infinite_L : E.L.Infinite := by
  obtain ⟨a, ha, b, hb, hab⟩ := E.spread
  refine E.connected.isPreconnected.infinite_of_nontrivial ⟨a, ha, b, hb, ?_⟩
  rintro rfl
  norm_num at hab

lemma h_sub_ne {z : ℂ} (hz : z ∈ E.L) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : E.h u - z * u ≠ 0 := by
  by_cases h0 : u = 0
  · simp [h0, E.h_zero]
  intro heq
  apply E.ψ_notMem (inv_mem_ext h0 hu)
  rw [E.h_eq _ (inv_mem_ext h0 hu), inv_inv, sub_eq_zero.1 heq, mul_comm z, inv_mul_cancel_left₀ h0]
  exact hz

lemma deriv_ψ {w : ℂ} (hw : w ∈ ext) : deriv E.ψ w = E.h w⁻¹ - w⁻¹ * deriv E.h w⁻¹ := by
  have hw1 : 1 < ‖w‖ := hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw1)
  have hb : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw1
  have hd : HasDerivAt E.h (deriv E.h w⁻¹) w⁻¹ :=
    (E.h_holo.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
  have h2 := (hasDerivAt_id' w).mul (hd.comp w (hasDerivAt_inv hw0))
  have hopen : IsOpen ext := isOpen_lt continuous_const continuous_norm
  have h3 : HasDerivAt E.ψ _ w := h2.congr_of_eventuallyEq
    (by filter_upwards [hopen.mem_nhds hw] with v hv using E.h_eq v hv)
  rw [h3.deriv]
  simp only [Function.comp]
  field_simp
  ring

end Setting

section Dual
variable {ι : Type*} [Fintype ι] {z c : ι → ℂ} {n : ℕ}

lemma annih_poly (hc : ∀ j < n, ∑ i, c i * z i ^ j = 0) {R : Polynomial ℂ}
    (hR : R.natDegree < n) : ∑ i, c i * R.eval (z i) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range' hR, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  calc ∑ i, c i * (R.coeff j * z i ^ j) = R.coeff j * ∑ i, c i * z i ^ j := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hc j (mem_range.1 hj), mul_zero]

/-- Identity (2.2). -/
lemma cauchy_eq (hc : ∀ j < n, ∑ i, c i * z i ^ j = 0) (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : ∀ i, ζ - z i ≠ 0) {Q : Polynomial ℂ} (hQ : Q.natDegree ≤ n) (hQ1 : Q.eval ζ = 1) :
    ∑ i, c i / (ζ - z i) = ∑ i, c i * Q.eval (z i) / (ζ - z i) := by
  obtain ⟨R, hR⟩ : Polynomial.X - Polynomial.C ζ ∣ 1 - Q :=
    Polynomial.dvd_iff_isRoot.2 (by simp [hQ1])
  have hRd : R.natDegree < n := by
    by_cases h0 : R = 0
    · rw [h0]; simpa using (show 0 < n from hn)
    have h1 := (Polynomial.monic_X_sub_C ζ).natDegree_mul' h0
    rw [← hR, Polynomial.natDegree_X_sub_C] at h1
    have h2 : (1 - Q).natDegree ≤ n :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hQ)
    omega
  rw [← sub_eq_zero, ← sum_sub_distrib, ← neg_eq_zero, ← sum_neg_distrib, ← annih_poly hc hRd]
  refine sum_congr rfl fun i _ => ?_
  have h1 := congrArg (Polynomial.eval (z i)) hR
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C] at h1
  have := hζ i
  field_simp
  linear_combination (-c i) * h1

lemma moment_shift (hc : ∀ j < n, ∑ i, c i * z i ^ j = 0) {a u : ℂ}
    (hq : ∀ i, a - z i * u ≠ 0) :
    a ^ n * ∑ i, c i / (a - z i * u) = u ^ n * ∑ i, c i * z i ^ n / (a - z i * u) := by
  rw [mul_sum, mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  have : ∀ i, a ^ n * (c i / (a - z i * u)) - u ^ n * (c i * z i ^ n / (a - z i * u)) =
      ∑ j ∈ range n, (a ^ (n - 1 - j) * u ^ j) * (c i * z i ^ j) := fun i => by
    have h1 := (Commute.all (z i * u) a).geom_sum₂_mul n
    have h2 : a ^ n * (c i / (a - z i * u)) - u ^ n * (c i * z i ^ n / (a - z i * u)) =
        c i * ∑ j ∈ range n, (z i * u) ^ j * a ^ (n - 1 - j) := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff (hq i)]
      linear_combination (c i) * h1
    rw [h2, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [this]
  rw [sum_comm]
  exact sum_eq_zero fun j hj => by rw [← mul_sum, hc j (mem_range.1 hj), mul_zero]

end Dual

lemma log_norm_le_circleAverage {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0 ≠ 0) :
    log ‖f 0‖ ≤ circleAverage (fun u => log ‖f u‖) 0 r := by
  have hf' : AnalyticOnNhd ℂ f (closedBall 0 |r|) := by rwa [abs_of_pos hr]
  rw [hf'.circleAverage_log_norm h0]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ closedBall (0 : ℂ) |r|
  · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf' u) ?_
    by_cases hu0 : u = 0
    · simp [hu0]
    apply log_nonneg
    rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
    rw [abs_of_pos hr, mem_closedBall_zero_iff] at hu
    exact hu
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp

/-- The function `H` of Section 5 in the coordinate `u = 1/w`. -/
lemma exists_H {ι : Type*} [Fintype ι] (E : Setting) {z c : ι → ℂ} {n : ℕ}
    (hz : ∀ i, z i ∈ E.L) (hc : ∀ j < n, ∑ i, c i * z i ^ j = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ H 0 = ∑ i, c i * z i ^ n ∧
      ∀ w ∈ ext, ‖H w⁻¹‖ = ‖w‖ ^ (n + 1) * ‖deriv E.ψ w‖ * ‖∑ i, c i / (E.ψ w - z i)‖ := by
  classical
  let G : ℂ → ℂ := fun u => ∑ i, c i / (E.h u - z i * u)
  let G' : ℂ → ℂ := fun u => (∑ i, c i * z i ^ n / (E.h u - z i * u)) / E.h u ^ n
  let F : ℂ → ℂ := fun u => if u = 0 then G' u else G u / u ^ n
  have hdiff : ∀ u ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ E.h u := fun u hu =>
    E.h_holo.differentiableAt (isOpen_ball.mem_nhds hu)
  have hq : ∀ u ∈ ball (0 : ℂ) 1, ∀ i, DifferentiableAt ℂ (fun u => E.h u - z i * u) u :=
    fun u hu i => (hdiff u hu).sub (differentiableAt_id.const_mul _)
  have hG : ∀ u ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ G u := fun u hu =>
    DifferentiableAt.fun_sum fun i _ =>
      (differentiableAt_const _).fun_div (hq u hu i) (E.h_sub_ne (hz i) hu)
  have hF : ∀ u ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ F u := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0
      have hne : E.h 0 ≠ 0 := by rw [E.h_zero]; exact one_ne_zero
      have hG' : DifferentiableAt ℂ G' 0 :=
        (DifferentiableAt.fun_sum fun i _ =>
          (differentiableAt_const _).fun_div (hq 0 hu i) (E.h_sub_ne (hz i) hu)).fun_div
          ((hdiff 0 hu).fun_pow n) (pow_ne_zero _ hne)
      refine hG'.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hu, (hdiff 0 hu).continuousAt.eventually_ne hne]
        with v hv hv'
      by_cases hv0 : v = 0
      · simp [F, hv0]
      · simp only [F, hv0, if_false, G, G']
        rw [div_eq_div_iff (pow_ne_zero _ hv0) (pow_ne_zero _ hv'), mul_comm,
          moment_shift hc (fun i => E.h_sub_ne (hz i) hv), mul_comm]
    · refine ((hG u hu).fun_div (differentiableAt_id.fun_pow n) (pow_ne_zero _ h0)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds h0] with v hv
      simp [F, hv]
  have hder : DifferentiableOn ℂ (deriv E.h) (ball 0 1) := E.h_holo.deriv isOpen_ball
  refine ⟨fun u => (E.h u - u * deriv E.h u) * F u, fun u hu => ?_, ?_, fun w hw => ?_⟩
  · exact (((hdiff u hu).sub (differentiableAt_id.mul
      (hder.differentiableAt (isOpen_ball.mem_nhds hu)))).mul (hF u hu)).differentiableWithinAt
  · simp [F, G', E.h_zero]
  · have hw1 : 1 < ‖w‖ := hw
    have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw1)
    have hsum : G w⁻¹ = w * ∑ i, c i / (E.ψ w - z i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have : E.ψ w - z i = w * (E.h w⁻¹ - z i * w⁻¹) := by
        rw [E.h_eq w hw]; field_simp
      rw [this, mul_div_assoc', mul_div_mul_left _ _ hw0]
    simp only [F, inv_ne_zero hw0, if_false]
    rw [← E.deriv_ψ hw, hsum, inv_pow, div_inv_eq_mul, norm_mul, norm_mul, norm_mul, norm_pow, pow_succ]
    ring


lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ)
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), |f θ| ≤ M) : IntervalIntegrable f volume 0 (2 * π) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact hM θ (Set.Ioc_subset_Icc_self hθ)

lemma log_le_majorant {t K y Y : ℝ} (hK : 1 ≤ K) (hy : 0 < y) (hY : 0 ≤ Y) (ht : 0 ≤ t)
    (h : t ≤ K * y * Y) : log t ≤ log K + y + Y := by
  have hK0 : 0 ≤ log K := log_nonneg hK
  rcases ht.eq_or_lt with rfl | ht
  · simp; linarith
  have hY0 : 0 < Y := by
    rcases hY.eq_or_lt with rfl | h'
    · simp at h; linarith
    · exact h'
  have hKp : 0 < K := one_pos.trans_le hK
  have h1 := log_le_log ht h
  rw [log_mul (by positivity) hY0.ne', log_mul hKp.ne' hy.ne'] at h1
  linarith [log_le_sub_one_of_pos hy, log_le_sub_one_of_pos hY0]

lemma inv_circleMap (s φ : ℝ) : circleMap 0 (exp (-s)) φ = (wpt s (2 * π - φ))⁻¹ := by
  rw [wpt, ← Complex.exp_neg, circleMap_zero, Complex.ofReal_exp, ← Complex.exp_add]
  have : -((s : ℂ) + ((2 * π - φ : ℝ) : ℂ) * Complex.I) =
      ((-s : ℝ) : ℂ) + φ * Complex.I - 2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_periodic.sub_eq]

theorem dualC : DualC := by
  intro Ck Cd Cw B
  set K : ℝ := max 1 (exp (B + 1) * max Cd 0 * max Ck 0) with hKdef
  have hK : 1 ≤ K := le_max_left _ _
  have hKp : 0 < K := one_pos.trans_le hK
  refine ⟨K * exp ((Cw + Cw) / (2 * π) + 1), fun E n s y hn hs hs2 hB hder hker hwt => ?_⟩
  by_contra hno
  push Not at hno
  set A := K * exp ((Cw + Cw) / (2 * π) + 1) with hAdef
  have hA : 0 < A := by positivity
  classical
  obtain ⟨F, hFL, hF⟩ := exists_finite_witness E.infinite_L hno
  let z : F → ℂ := fun i => i
  obtain ⟨c, hc1, hc, hcA⟩ := exists_dual_finite z hA.le fun a => by
    obtain ⟨w, hw, h⟩ := hF a; exact ⟨⟨w, hw⟩, h⟩
  have hz : ∀ i, z i ∈ E.L := fun i => hFL _ i.2
  obtain ⟨H, hH, hH0, hHw⟩ := exists_H E hz hc
  obtain ⟨hym, ⟨lo, hi, hlo, hyb⟩, hy1, hy2⟩ := hwt
  have hypos : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), 0 < y θ := fun θ hθ => hlo.trans_le (hyb θ hθ).1
  let a : F → ℝ → ℝ := fun i θ => kern (E.pt s) (E.dist s) θ (z i) / y θ
  have hne : ∀ θ i, E.pt s θ - z i ≠ 0 := fun θ i h =>
    E.ψ_notMem (wpt_mem hs θ) (by rw [show E.ψ (wpt s θ) = z i from sub_eq_zero.1 h]; exact hz i)
  have hkc : ∀ i, Continuous fun θ => kern (E.pt s) (E.dist s) θ (z i) := fun i =>
    ((E.continuous_dist hs).div ((E.continuous_pt hs).sub continuous_const).norm
      fun θ => norm_ne_zero_iff.2 (hne θ i)).pow 4
  have hk0 : ∀ i θ, 0 ≤ kern (E.pt s) (E.dist s) θ (z i) := fun i θ => by unfold kern; positivity
  have hk1 : ∀ i θ, kern (E.pt s) (E.dist s) θ (z i) ≤ 1 := fun i θ => by
    refine pow_le_one₀ (div_nonneg infDist_nonneg (norm_nonneg _)) ?_
    rw [div_le_one (norm_pos_iff.2 (hne θ i)), ← dist_eq_norm]
    exact infDist_le_dist_of_mem (hz i)
  have hai : ∀ i, IntervalIntegrable (a i) volume 0 (2 * π) := fun i => by
    refine intervalIntegrable_of_bdd ((hkc i).measurable.div hym) (1 / lo) fun θ hθ => ?_
    rw [abs_of_nonneg (div_nonneg (hk0 i θ) (hypos θ hθ).le)]
    exact div_le_div₀ zero_le_one (hk1 i θ) hlo (hyb θ hθ).1
  have hyi : IntervalIntegrable y volume 0 (2 * π) :=
    intervalIntegrable_of_bdd hym hi fun θ hθ => by
      rw [abs_of_nonneg (hypos θ hθ).le]; exact (hyb θ hθ).2
  let Y : ℝ → ℝ := fun θ => ∑ i, ‖c i‖ / s * a i θ
  have hYi : ∀ i, IntervalIntegrable (fun θ => ‖c i‖ / s * a i θ) volume 0 (2 * π) :=
    fun i => (hai i).const_mul _
  have hY : IntervalIntegrable Y volume 0 (2 * π) := by
    have := IntervalIntegrable.sum univ fun i _ => hYi i
    rwa [Finset.sum_fn] at this
  have hYint : circ Y ≤ Cw := by
    unfold circ
    simp only [Y]
    rw [intervalIntegral.integral_finsetSum fun i _ => hYi i]
    calc ∑ i, ∫ θ in (0 : ℝ)..2 * π, ‖c i‖ / s * a i θ ≤ ∑ i, ‖c i‖ * max Cw 0 := by
          refine sum_le_sum fun i _ => ?_
          rw [intervalIntegral.integral_const_mul, div_mul_eq_mul_div, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [div_le_iff₀ hs]
          exact (hy2 _ (hz i)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
      _ ≤ 1 * max Cw 0 := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc1 (le_max_right _ _)
      _ = Cw := by
          rw [one_mul, max_eq_left]
          have h0 : 0 ≤ circ y := intervalIntegral.integral_nonneg two_pi_pos.le
            fun θ hθ => (hypos θ hθ).le
          exact h0.trans hy1
  -- pointwise bound
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), log ‖H (wpt s θ)⁻¹‖ ≤ log K + y θ + Y θ := by
    intro θ hθ
    have hY0 : 0 ≤ Y θ := sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (div_nonneg (hk0 i θ) (hypos θ hθ).le)
    refine log_le_majorant hK (hypos θ hθ) hY0 (norm_nonneg _) ?_
    obtain ⟨Q, hQd, hQ1, hQb⟩ := hker θ
    rw [hHw _ (wpt_mem hs θ), norm_wpt]
    change _ * ‖∑ i, c i / (E.pt s θ - z i)‖ ≤ _
    rw [cauchy_eq hc hn (hne θ) hQd hQ1]
    set d := E.dist s θ
    have hd : 0 < d := E.dist_pos hs θ
    let S : ℝ := ∑ i, ‖c i‖ * kern (E.pt s) (E.dist s) θ (z i)
    have hS0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hk0 i θ)
    have hyY : y θ * Y θ = S / s := by
      simp only [Y, S, a, mul_sum, sum_div]
      refine sum_congr rfl fun i _ => ?_
      have := (hypos θ hθ).ne'
      field_simp
    have h1 : ‖∑ i, c i * Q.eval (z i) / (E.pt s θ - z i)‖ ≤ max Ck 0 * S / d := by
      refine (norm_sum_le _ _).trans ?_
      simp only [S, mul_sum, sum_div]
      refine sum_le_sum fun i _ => ?_
      rw [norm_div, norm_mul]
      have hρ : 0 < ‖E.pt s θ - z i‖ := norm_pos_iff.2 (hne θ i)
      have h2 : ‖Q.eval (z i)‖ ≤ max Ck 0 * (d / ‖E.pt s θ - z i‖) ^ 3 :=
        (hQb _ (hz i)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc ‖c i‖ * ‖Q.eval (z i)‖ / ‖E.pt s θ - z i‖
          ≤ ‖c i‖ * (max Ck 0 * (d / ‖E.pt s θ - z i‖) ^ 3) / ‖E.pt s θ - z i‖ := by gcongr
        _ = _ := by simp only [kern]; change _ = _ * (_ * (d / _) ^ 4) / _; field_simp
    have h3 : exp s ^ (n + 1) ≤ exp (B + 1) := by
      rw [← exp_nat_mul]; apply exp_le_exp.2; push_cast; linarith
    have h4 : ‖deriv E.ψ (wpt s θ)‖ ≤ max Cd 0 * d / s := by
      rw [le_div_iff₀ hs, mul_comm]
      exact (hder θ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
    calc exp s ^ (n + 1) * ‖deriv E.ψ (wpt s θ)‖ * ‖∑ i, c i * Q.eval (z i) / (E.pt s θ - z i)‖
        ≤ exp (B + 1) * (max Cd 0 * d / s) * (max Ck 0 * S / d) := by gcongr
      _ = exp (B + 1) * max Cd 0 * max Ck 0 * (S / s) := by field_simp
      _ ≤ K * (S / s) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by rw [← hyY, mul_assoc]
  -- submean
  have hr : 0 < exp (-s) := exp_pos _
  have hsub : closedBall (0 : ℂ) (exp (-s)) ⊆ ball 0 1 :=
    closedBall_subset_ball (exp_lt_one_iff.2 (by linarith))
  have han : AnalyticOnNhd ℂ H (closedBall 0 (exp (-s))) :=
    (hH.analyticOnNhd isOpen_ball).mono hsub
  have hH00 : H 0 ≠ 0 := by rw [hH0]; exact norm_pos_iff.1 (hA.trans_le hcA)
  have hmean := log_norm_le_circleAverage hr han hH00
  have hint : IntervalIntegrable (fun φ => log ‖H (circleMap 0 (exp (-s)) φ)‖) volume 0 (2 * π) :=
    (han.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm_of_nonneg hr.le
  let g : ℝ → ℝ := fun θ => log K + y θ + Y θ
  have hg : IntervalIntegrable g volume 0 (2 * π) := ((intervalIntegrable_const (c := log K)).add hyi).add hY
  have hg' : IntervalIntegrable (fun φ => g (2 * π - φ)) volume 0 (2 * π) := by
    simpa using (hg.comp_sub_left (2 * π)).symm
  have hle := intervalIntegral.integral_mono_on two_pi_pos.le hint hg' fun φ hφ => by
    rw [inv_circleMap]
    exact hpt _ ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  rw [intervalIntegral.integral_comp_sub_left g, sub_self, sub_zero] at hle
  have hgint : ∫ θ in (0 : ℝ)..2 * π, g θ ≤ 2 * π * log K + Cw + Cw := by
    simp only [g]
    rw [intervalIntegral.integral_add ((intervalIntegrable_const (c := log K)).add hyi) hY,
      intervalIntegral.integral_add intervalIntegrable_const hyi, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    unfold circ at hy1 hYint
    linarith
  rw [circleAverage_def, smul_eq_mul, hH0] at hmean
  have hfin : log A ≤ log ‖∑ i, c i * z i ^ n‖ := log_le_log hA hcA
  have hlogA : log A = log K + ((Cw + Cw) / (2 * π) + 1) := by
    rw [hAdef, log_mul hKp.ne' (exp_pos _).ne', log_exp]
  have hup : (2 * π)⁻¹ * (2 * π * log K + Cw + Cw) = log K + (Cw + Cw) / (2 * π) := by
    field_simp; ring
  have := mul_le_mul_of_nonneg_left (hle.trans hgint) (inv_nonneg.2 two_pi_pos.le)
  linarith

end WidomContinuum.Proof.Core

end
