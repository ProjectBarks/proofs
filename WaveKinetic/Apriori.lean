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

public import WaveKinetic.Existence

/-!
# Bootstrap and a priori bounds

The bootstrap beyond the front and the a priori bounds on the tail and on the mass.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false

@[expose] public section

section
/-! ## Basic facts on `W`, `P`, `N`. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame

variable {g : Measure ℝ}

theorem ae_nonneg (hg : IsRadon g) : ∀ᵐ x ∂g, 0 ≤ x := by
  rw [ae_iff]; simpa [not_le, Iio_def] using hg.1

theorem sigmaFinite (hg : IsRadon g) : SigmaFinite g :=
  ⟨⟨{ set := fun n => Iic (n : ℝ)
      set_mem := fun _ => trivial
      finite := fun n => (hg.2 n).lt_top
      spanning := iUnion_eq_univ_iff.mpr fun x => exists_nat_ge x }⟩⟩

theorem ne_top_of_sub (hg : IsRadon g) {s : Set ℝ} {R : ℝ} (h : s ⊆ Iic R) : g s ≠ ⊤ :=
  ne_top_of_le_ne_top (hg.2 R) (measure_mono h)

theorem toReal_mono (hg : IsRadon g) {s u : Set ℝ} {R : ℝ} (h : s ⊆ u) (hu : u ⊆ Iic R) :
    (g s).toReal ≤ (g u).toReal :=
  ENNReal.toReal_mono (ne_top_of_sub hg hu) (measure_mono h)

theorem Iic_eq (hg : IsRadon g) (r : ℝ) : g (Iic r) = g (Icc 0 r) := by
  refine measure_congr ?_
  filter_upwards [ae_nonneg hg] with x hx
  simp [hx]

theorem Iio_eq (hg : IsRadon g) (r : ℝ) : g (Iio r) = g (Ico 0 r) := by
  refine measure_congr ?_
  filter_upwards [ae_nonneg hg] with x hx
  simp [hx]

theorem W_nonneg (g : Measure ℝ) (r : ℝ) : 0 ≤ W g r :=
  integral_nonneg fun _ => le_max_right _ _

theorem N_nonneg (g : Measure ℝ) (r : ℝ) : 0 ≤ N g r := ENNReal.toReal_nonneg

theorem integrable_ramp (hg : IsRadon g) (r : ℝ) : Integrable (fun x => max (r - x) 0) g := by
  have : IsFiniteMeasure (g.restrict (Iic r)) := isFiniteMeasure_restrict.mpr (hg.2 r)
  have h : IntegrableOn (fun x => max (r - x) 0) (Iic r) g := by
    refine Integrable.of_bound (by fun_prop) (max r 0) ?_
    filter_upwards [ae_restrict_of_ae (ae_nonneg hg)] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max (by linarith) le_rfl
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp h
  by_contra hx'
  exact hx (max_eq_right (by simp at hx'; linarith))

theorem integrable_ind (hg : IsRadon g) {s : Set ℝ} (hs : MeasurableSet s) {R : ℝ}
    (hR : s ⊆ Iic R) (c : ℝ) : Integrable (s.indicator fun _ => c) g := by
  rw [integrable_indicator_iff hs]
  exact integrableOn_const (ne_top_of_sub hg hR)

theorem integral_ind {s : Set ℝ} (hs : MeasurableSet s) (c : ℝ) :
    ∫ x, s.indicator (fun _ => c) x ∂g = (g s).toReal * c := by
  rw [integral_indicator_const _ hs, smul_eq_mul, measureReal_def]

theorem W_le (hg : IsRadon g) {r : ℝ} (hr : 0 ≤ r) : W g r ≤ r * (g (Iio r)).toReal := by
  rw [mul_comm, ← integral_ind measurableSet_Iio]
  refine integral_mono_ae (integrable_ramp hg r) (integrable_ind hg measurableSet_Iio
    Iio_subset_Iic_self r) ?_
  filter_upwards [ae_nonneg hg] with x hx
  by_cases h : x < r
  · rw [indicator_of_mem (show x ∈ Iio r from h)]; exact max_le (by linarith) hr
  · rw [indicator_of_notMem (show x ∉ Iio r from h)]; exact max_le (by linarith) le_rfl

theorem P_le_Iio (hg : IsRadon g) {r : ℝ} (hr : 0 < r) : P g r ≤ (g (Iio r)).toReal := by
  rw [P, div_le_iff₀' hr]; exact W_le hg hr.le

theorem P_le_N (hg : IsRadon g) {r : ℝ} (hr : 0 < r) : P g r ≤ N g r := by
  rw [N, ← Iic_eq hg]
  exact (P_le_Iio hg hr).trans (toReal_mono hg Iio_subset_Iic_self le_rfl)

theorem N_mono (hg : IsRadon g) {r q : ℝ} (h : r ≤ q) : N g r ≤ N g q :=
  toReal_mono hg (Icc_subset_Icc_right h) Icc_subset_Iic_self

/-- `c * g(s) ≤ W g r` when `x ≤ r - c` on `s`. -/
theorem mul_le_W (hg : IsRadon g) {s : Set ℝ} (hs : MeasurableSet s) {r c R : ℝ}
    (hR : s ⊆ Iic R) (h : ∀ x ∈ s, x ≤ r - c) : c * (g s).toReal ≤ W g r := by
  rw [mul_comm, ← integral_ind hs]
  refine integral_mono (integrable_ind hg hs hR c) (integrable_ramp hg r) fun x => ?_
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]; exact le_max_of_le_left (by linarith [h x hx])
  · rw [indicator_of_notMem hx]; exact le_max_right _ _

theorem N_le_W (hg : IsRadon g) {q : ℝ} (hq : 0 < q) : N g q ≤ W g (2 * q) / q := by
  rw [le_div_iff₀' hq]
  exact mul_le_W hg measurableSet_Icc Icc_subset_Iic_self fun x hx => by linarith [hx.2]

theorem W_mono (hg : IsRadon g) {r q : ℝ} (h : r ≤ q) : W g r ≤ W g q :=
  integral_mono (integrable_ramp hg r) (integrable_ramp hg q) fun x =>
    max_le_max (by linarith) le_rfl

theorem P_mono (hg : IsRadon g) {r q : ℝ} (hr : 0 < r) (h : r ≤ q) : P g r ≤ P g q := by
  have hq := hr.trans_le h
  rw [P, P, div_le_div_iff₀ hr hq, W, W, ← integral_mul_const, ← integral_mul_const]
  refine integral_mono_ae ((integrable_ramp hg r).mul_const _)
    ((integrable_ramp hg q).mul_const _) ?_
  filter_upwards [ae_nonneg hg] with x hx
  rcases le_total (r - x) 0 with h1 | h1
  · rw [max_eq_right h1, zero_mul]; positivity
  · rw [max_eq_left h1, max_eq_left (by linarith)]; nlinarith

/-- Increment of `W` compared with masses. -/
theorem W_sub_le (hg : IsRadon g) {u v : ℝ} (huv : u ≤ v) :
    W g v - W g u ≤ (v - u) * (g (Iio v)).toReal := by
  rw [mul_comm, ← integral_ind measurableSet_Iio, W, W,
    ← integral_sub (integrable_ramp hg v) (integrable_ramp hg u)]
  refine integral_mono ((integrable_ramp hg v).sub (integrable_ramp hg u))
    (integrable_ind hg measurableSet_Iio Iio_subset_Iic_self _) fun x => ?_
  simp only
  by_cases h : x < v
  · rw [indicator_of_mem (show x ∈ Iio v from h)]
    have := le_max_left (u - x) 0; have := le_max_right (u - x) 0
    rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)
  · rw [indicator_of_notMem (show x ∉ Iio v from h), max_eq_right (by linarith),
      max_eq_right (by linarith), sub_self]

theorem le_W_sub (hg : IsRadon g) {u v : ℝ} (huv : u ≤ v) :
    (v - u) * N g u ≤ W g v - W g u := by
  rw [mul_comm, N, ← Iic_eq hg, ← integral_ind measurableSet_Iic, W, W,
    ← integral_sub (integrable_ramp hg v) (integrable_ramp hg u)]
  refine integral_mono (integrable_ind hg measurableSet_Iic le_rfl _)
    ((integrable_ramp hg v).sub (integrable_ramp hg u)) fun x => ?_
  simp only
  by_cases h : x ≤ u
  · rw [indicator_of_mem (show x ∈ Iic u from h), max_eq_left (by linarith),
      max_eq_left (by linarith)]; linarith
  · rw [indicator_of_notMem (show x ∉ Iic u from h)]
    exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)

theorem atom_le_P (hg : IsRadon g) {r : ℝ} (hr : 0 < r) : (g {0}).toReal ≤ P g r := by
  rw [P, le_div_iff₀' hr]
  exact mul_le_W hg (measurableSet_singleton 0) (R := 0) (by simp) fun x hx => by
    rw [mem_singleton_iff.mp hx]; linarith

theorem normLE_nonneg {ρ A : ℝ} (h : NormLE ρ g A) : 0 ≤ A := by
  have := (W_nonneg g 1).trans (h 1 le_rfl); simpa using this

end WaveKinetic.Laws
end

section
/-! ## Abstract bootstrap (Lemma 3.1) and the a priori bounds (1.5), (1.6). -/

namespace WaveKinetic.Laws

open Set

/-- `((x ^ (1 / (2ρ-1))) ^ (2ρ-1)) = x`. -/
theorem rpow_beta_cancel {ρ x : ℝ} (hρ : 1 / 2 < ρ) (hx : 0 ≤ x) :
    (x ^ (1 / (2 * ρ - 1))) ^ (2 * ρ - 1) = x := by
  have : 2 * ρ - 1 ≠ 0 := by linarith
  rw [← Real.rpow_mul hx, one_div_mul_cancel this, Real.rpow_one]

theorem le_rpow_of_beta_le {ρ x r : ℝ} (hρ : 1 / 2 < ρ) (hx : 0 ≤ x)
    (h : x ^ (1 / (2 * ρ - 1)) ≤ r) : x ≤ r ^ (2 * ρ - 1) := by
  have := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h (by linarith : 0 ≤ 2 * ρ - 1)
  rwa [rpow_beta_cancel hρ hx] at this

theorem rpow_tail_mul {ρ r : ℝ} (hr : 0 < r) : r ^ (2 * ρ - 1) * r ^ (3 - 3 * ρ) = r ^ (2 - ρ) := by
  rw [← Real.rpow_add hr]; congr 1; ring

/-- If `c ≤ r ^ (2ρ-1)` then `c r^(3-3ρ) ≤ r^(2-ρ)`. -/
theorem mul_tail_le {ρ c r : ℝ} (hr : 0 < r) (h : c ≤ r ^ (2 * ρ - 1)) :
    c * r ^ (3 - 3 * ρ) ≤ r ^ (2 - ρ) := by
  rw [← rpow_tail_mul (ρ := ρ) hr]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Hypotheses of the abstract bootstrap on `[0, T]`. `K` plays the role of `64 C₀`. -/
structure Drift (ρ K T : ℝ) (W : ℝ → ℝ → ℝ) : Prop where
  bdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ r, 1 ≤ r → W t r ≤ M * r ^ (2 - ρ)
  mono : ∀ s t r, 0 ≤ s → s ≤ t → t ≤ T → 1 ≤ r → W s r ≤ W t r
  grow : ∀ Q U s t, 1 ≤ Q → 0 ≤ U → 0 ≤ s → s ≤ t → t ≤ T →
    (∀ u ∈ Icc s t, ∀ r, Q ≤ r → W u r ≤ U * r ^ (2 - ρ)) →
    ∀ r, Q ≤ r → W t r - W s r ≤ K * U ^ 3 * (t - s) * r ^ (3 - 3 * ρ)

/-- The constant `C₁` of Lemma 3.1. -/
noncomputable def bootK (K : ℝ) : ℝ := max 1 (27 * K)

theorem one_le_bootK (K : ℝ) : 1 ≤ bootK K := le_max_left _ _

/-- Lemma 3.1 at the final time `T`. -/
theorem bootstrap {ρ K T A : ℝ} {W : ℝ → ℝ → ℝ} (hρ : 1 / 2 < ρ) (hT : 0 ≤ T) (hA : 0 < A)
    (hD : Drift ρ K T W) (h0 : ∀ r, 1 ≤ r → W 0 r ≤ A * r ^ (2 - ρ)) {r : ℝ}
    (hr : max 1 ((bootK K * A ^ 2 * T) ^ (1 / (2 * ρ - 1))) ≤ r) :
    0 ≤ W T r - W 0 r ∧ W T r - W 0 r ≤ bootK K * A ^ 3 * T * r ^ (3 - 3 * ρ) := by
  set C := bootK K with hCdef
  have hC1 : 1 ≤ C := one_le_bootK K
  have hCK : 27 * K ≤ C := le_max_right _ _
  set Q := max 1 ((C * A ^ 2 * T) ^ (1 / (2 * ρ - 1))) with hQdef
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQ0 : 0 < Q := by linarith
  have hCQ : C * A ^ 2 * T ≤ Q ^ (2 * ρ - 1) :=
    le_rpow_of_beta_le hρ (by positivity) (le_max_right _ _)
  have hsmall : ∀ r, Q ≤ r → ∀ x, x ≤ C * A ^ 2 * T → x * r ^ (3 - 3 * ρ) ≤ r ^ (2 - ρ) :=
    fun r hr x hx => mul_tail_le (by linarith)
      (hx.trans (hCQ.trans (Real.rpow_le_rpow hQ0.le hr (by linarith))))
  obtain ⟨M, hM⟩ := hD.bdd
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set G := K' * M' ^ 3 + 1 with hG
  have hG0 : 0 < G := by positivity
  set δ := A / G with hδ
  have hδ0 : 0 < δ := by positivity
  have hδG : G * δ = A := mul_div_cancel₀ _ hG0.ne'
  let Good := fun t => ∀ u ∈ Icc 0 t, ∀ r, Q ≤ r → W u r ≤ 3 * A * r ^ (2 - ρ)
  have drift : ∀ t, 0 ≤ t → t ≤ T → Good t → ∀ r, Q ≤ r →
      W t r - W 0 r ≤ C * A ^ 3 * t * r ^ (3 - 3 * ρ) := by
    intro t ht htT hg r hr
    have hr0 : 0 < r := by linarith
    refine (hD.grow Q (3 * A) 0 t hQ1 (by positivity) le_rfl ht htT hg r hr).trans ?_
    rw [sub_zero]
    have : K * (3 * A) ^ 3 ≤ C * A ^ 3 := by
      have := mul_le_mul_of_nonneg_right hCK (by positivity : 0 ≤ A ^ 3)
      linarith
    gcongr
  have two : ∀ t, 0 ≤ t → t ≤ T → Good t → ∀ r, Q ≤ r → W t r ≤ 2 * A * r ^ (2 - ρ) := by
    intro t ht htT hg r hr
    have h1 := drift t ht htT hg r hr
    have h2 := h0 r (hQ1.trans hr)
    have h3 := hsmall r hr (C * A ^ 2 * t) (by gcongr)
    have h4 := mul_le_mul_of_nonneg_left h3 hA.le
    linarith
  have ext : ∀ t, 0 ≤ t → t ≤ T → Good t → Good (min T (t + δ)) := by
    intro t ht htT hg u hu r hr
    rcases le_or_gt u t with hut | hut
    · exact hg u ⟨hu.1, hut⟩ r hr
    have huT : u ≤ T := hu.2.trans (min_le_left _ _)
    have huδ : u - t ≤ δ := by linarith [hu.2.trans (min_le_right _ _)]
    have hr0 : 0 < r := by linarith
    have h1 := two t ht htT hg r hr
    have h2 := hD.grow Q M' t u hQ1 hM'0 ht hut.le huT (fun v hv r hr =>
      (hM v ⟨ht.trans hv.1, hv.2.trans huT⟩ r (hQ1.trans hr)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))) r hr
    have hlen : 0 ≤ u - t := by linarith
    have h3 : K * M' ^ 3 * (u - t) ≤ A := by
      calc K * M' ^ 3 * (u - t) ≤ G * (u - t) := by
            gcongr
            have : K * M' ^ 3 ≤ K' * M' ^ 3 := by gcongr; exact le_max_left _ _
            linarith
        _ ≤ G * δ := by gcongr
        _ = A := hδG
    have h4 : (1 : ℝ) ≤ r ^ (2 * ρ - 1) := Real.one_le_rpow (hQ1.trans hr) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left (mul_tail_le (ρ := ρ) hr0 h4) hA.le
    have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ r ^ (3 - 3 * ρ))
    linarith
  have ind : ∀ n : ℕ, Good (min T (n * δ)) := by
    intro n
    induction n with
    | zero =>
      intro u hu r hr
      have : u = 0 := le_antisymm (by simpa using hu.2.trans (min_le_right _ _)) hu.1
      subst this
      have hr0 : 0 < r := by linarith
      have := h0 r (hQ1.trans hr)
      have : 0 ≤ A * r ^ (2 - ρ) := by positivity
      linarith
    | succ n ih =>
      have := ext (min T (n * δ)) (le_min hT (by positivity)) (min_le_left _ _) ih
      intro u hu
      refine this u ⟨hu.1, le_min (hu.2.trans (min_le_left _ _)) ?_⟩
      have h1 := hu.2.trans (min_le_left _ _)
      have h2 := hu.2.trans (min_le_right _ _)
      push_cast at h2
      rcases min_choice T (n * δ) with h | h <;> rw [h] <;> linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  have hg := ind n
  rw [min_eq_left ((div_le_iff₀ hδ0).mp hn)] at hg
  exact ⟨sub_nonneg.mpr (hD.mono 0 T r le_rfl hT le_rfl (hQ1.trans hr)), drift T hT le_rfl hg r hr⟩

/-- Lemma 3.1 including the case `A = 0`. -/
theorem bootstrap' {ρ K T A : ℝ} {W : ℝ → ℝ → ℝ} (hρ : 1 / 2 < ρ) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hD : Drift ρ K T W) (h0 : ∀ r, 1 ≤ r → W 0 r ≤ A * r ^ (2 - ρ)) {r : ℝ}
    (hr : max 1 ((bootK K * A ^ 2 * T) ^ (1 / (2 * ρ - 1))) ≤ r) :
    0 ≤ W T r - W 0 r ∧ W T r - W 0 r ≤ bootK K * A ^ 3 * T * r ^ (3 - 3 * ρ) := by
  rcases hA.eq_or_lt with rfl | hA
  swap
  · exact bootstrap hρ hT hA hD h0 hr
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  refine ⟨sub_nonneg.mpr (hD.mono 0 T r le_rfl hT le_rfl hr1), ?_⟩
  have hC := one_le_bootK K
  set c := bootK K * T * r ^ (3 - 3 * ρ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hβ : (1 / (2 * ρ - 1)) ≠ 0 := by
    have : 0 < 2 * ρ - 1 := by linarith
    positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set a := min 1 (min (1 / (bootK K * T + 1)) (ε / (c + 1))) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha2 : a ≤ 1 / (bootK K * T + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a ≤ ε / (c + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at ha2 ha3
  have hsq : a ^ 2 ≤ a := by nlinarith
  have hcu : a ^ 3 ≤ a := by nlinarith
  have hCT : 0 ≤ bootK K * T := by positivity
  have hle : bootK K * a ^ 2 * T ≤ 1 := by nlinarith
  have hle' : (bootK K * a ^ 2 * T) ^ (1 / (2 * ρ - 1)) ≤ 1 :=
    Real.rpow_le_one (by positivity) hle (by
      have : 0 < 2 * ρ - 1 := by linarith
      positivity)
  have := (bootstrap hρ hT ha0 hD (fun r hr => (h0 r hr).trans (by
    have : 0 < r := by linarith
    gcongr)) (max_le hr1 (hle'.trans hr1))).2
  have : bootK K * a ^ 3 * T * r ^ (3 - 3 * ρ) = a ^ 3 * c := by rw [hc]; ring
  nlinarith

theorem Drift.restrict {ρ K T t : ℝ} {W : ℝ → ℝ → ℝ} (hD : Drift ρ K T W) (ht : t ≤ T) :
    Drift ρ K t W where
  bdd := hD.bdd.imp fun _ hM u hu => hM u ⟨hu.1, hu.2.trans ht⟩
  mono s t' r hs hst ht' := hD.mono s t' r hs hst (ht'.trans ht)
  grow Q U s t' hQ hU hs hst ht' := hD.grow Q U s t' hQ hU hs hst (ht'.trans ht)

/-- Beyond the front, `W ≤ 2 A r^(2-ρ)`. -/
theorem le_two_mul {ρ K T A : ℝ} {W : ℝ → ℝ → ℝ} (hρ : 1 / 2 < ρ) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hD : Drift ρ K T W) (h0 : ∀ r, 1 ≤ r → W 0 r ≤ A * r ^ (2 - ρ)) {r : ℝ}
    (hr : max 1 ((bootK K * A ^ 2 * T) ^ (1 / (2 * ρ - 1))) ≤ r) :
    W T r ≤ 2 * A * r ^ (2 - ρ) := by
  have hC := one_le_bootK K
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have h1 := (bootstrap' hρ hT hA hD h0 hr).2
  have h2 := le_rpow_of_beta_le hρ (by positivity) ((le_max_right _ _).trans hr)
  have h3 := mul_le_mul_of_nonneg_left (mul_tail_le (ρ := ρ) (by linarith) h2) hA
  have h4 := h0 r hr1
  linarith

theorem two_mul_rpow_le {ρ q : ℝ} (hρ : 0 ≤ ρ) (hq : 0 < q) :
    (2 * q) ^ (2 - ρ) ≤ 4 * q * q ^ (1 - ρ) := by
  rw [Real.mul_rpow (by norm_num) hq.le, show 2 - ρ = 1 + (1 - ρ) by ring, Real.rpow_add hq,
    Real.rpow_one, mul_assoc]
  gcongr
  calc (2 : ℝ) ^ (1 + (1 - ρ)) ≤ 2 ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 4 := by norm_num

/-- The constant `C₂` of (1.6). -/
noncomputable def massC (ρ K : ℝ) : ℝ := 8 * (bootK K ^ (1 / (2 * ρ - 1))) ^ (1 - ρ)

/-- Bound (1.6). -/
theorem mass_le {ρ K T A : ℝ} {W N : ℝ → ℝ → ℝ} (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hD : Drift ρ K T W) (h0 : ∀ r, 1 ≤ r → W 0 r ≤ A * r ^ (2 - ρ))
    (hN : ∀ r q, 0 < r → r ≤ q → N T r ≤ N T q) (hNW : ∀ q, 0 < q → N T q ≤ W T (2 * q) / q)
    {r : ℝ} (hr : 0 < r) :
    N T r ≤ massC ρ K * A * (max (max r 1) ((A ^ 2 * T) ^ (1 / (2 * ρ - 1)))) ^ (1 - ρ) := by
  have hC := one_le_bootK K
  have hβ : 0 < 1 / (2 * ρ - 1) := by
    have : 0 < 2 * ρ - 1 := by linarith
    positivity
  set E := bootK K ^ (1 / (2 * ρ - 1)) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow hC hβ.le
  set Q := max 1 ((bootK K * A ^ 2 * T) ^ (1 / (2 * ρ - 1))) with hQ
  set Λ := (A ^ 2 * T) ^ (1 / (2 * ρ - 1)) with hΛ
  set m := max (max r 1) Λ with hm
  have hm1 : 1 ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hrm : r ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hΛm : Λ ≤ m := le_max_right _ _
  set q := max r Q with hq
  have hq1 : 1 ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hq0 : 0 < q := by linarith
  have hQE : Q ≤ E * m := by
    refine max_le (by nlinarith) ?_
    rw [mul_assoc, Real.mul_rpow (by linarith) (by positivity)]
    exact mul_le_mul_of_nonneg_left hΛm (by linarith)
  have hqE : q ≤ E * m := max_le (by nlinarith) hQE
  have hW := le_two_mul hρ hT hA hD h0 (r := 2 * q) ((le_max_right r Q).trans (by linarith))
  have h2 := mul_le_mul_of_nonneg_left (two_mul_rpow_le (ρ := ρ) (by linarith) hq0)
    (by positivity : 0 ≤ 2 * A)
  calc N T r ≤ N T q := hN r q hr (le_max_left _ _)
    _ ≤ W T (2 * q) / q := hNW q hq0
    _ ≤ 8 * A * q ^ (1 - ρ) := by rw [div_le_iff₀ hq0]; linarith
    _ ≤ 8 * A * (E * m) ^ (1 - ρ) := by gcongr
    _ = massC ρ K * A * m ^ (1 - ρ) := by
      rw [Real.mul_rpow (by linarith) (by linarith), massC, ← hE]; ring

end WaveKinetic.Laws
end

section
/-! ## Bootstrap and a priori bounds. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame

theorem sub_intervalIntegrable {f : ℝ → ℝ} {a b s t : ℝ} (h : IntervalIntegrable f volume a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) : IntervalIntegrable f volume s t :=
  h.mono_set (by
    rw [uIcc_of_le hst, uIcc_of_le (has.trans (hst.trans htb))]
    exact Icc_subset_Icc has htb)

theorem integral_le_const_mul {f : ℝ → ℝ} {s t c : ℝ} (hst : s ≤ t)
    (hf : IntervalIntegrable f volume s t) (h : ∀ u ∈ Icc s t, f u ≤ c) :
    ∫ u in s..t, f u ≤ c * (t - s) := by
  have := intervalIntegral.integral_mono_on hst hf intervalIntegrable_const h
  simpa [mul_comm] using this

/-- Build the abstract drift hypotheses. -/
theorem mkDrift {ρ C₀ T M : ℝ} {g gd : ℝ → Measure ℝ}
    (hU : ∀ (g : Measure ℝ) (A Q : ℝ),
      IsRadon g → 0 ≤ A → 0 < Q → (∀ q, Q ≤ q → W g q ≤ A * q ^ (2 - ρ)) →
      ∀ r, Q ≤ r → Integrable (kr3 r) (cube g) ∧ D g r ≤ C₀ * A ^ 3 * r ^ (3 - 3 * ρ))
    (hg : ∀ t ∈ Icc 0 T, IsRadon (g t) ∧ IsRadon (gd t) ∧ NormLE ρ (g t) M ∧
      ∀ r, 1 ≤ r → W (gd t) r ≤ W (g t) r)
    (hint : ∀ r, 1 ≤ r → IntervalIntegrable (fun τ => D (gd τ) r) volume 0 T)
    (hinc : ∀ s t r, 0 ≤ s → s ≤ t → t ≤ T → 1 ≤ r →
      0 ≤ W (g t) r - W (g s) r ∧ W (g t) r - W (g s) r ≤ ∫ τ in s..t, D (gd τ) r) :
    Drift ρ C₀ T (fun t r => W (g t) r) where
  bdd := ⟨M, fun t ht => (hg t ht).2.2.1⟩
  mono s t r hs hst ht hr := sub_nonneg.mp (hinc s t r hs hst ht hr).1
  grow Q U s t hQ hU0 hs hst ht hb r hr := by
    have hr1 := hQ.trans hr
    refine (hinc s t r hs hst ht hr1).2.trans ?_
    rw [mul_right_comm]
    refine integral_le_const_mul hst (sub_intervalIntegrable (hint r hr1) hs hst ht) ?_
    intro u hu
    have hu' := hg u ⟨hs.trans hu.1, hu.2.trans ht⟩
    exact (hU (gd u) U Q hu'.2.1 hU0 (by linarith)
      (fun q hq => (hu'.2.2.2 q (hQ.trans hq)).trans (hb u hu q hq)) r hr).2

/-- The common constant. -/
noncomputable def tailC' (ρ K : ℝ) : ℝ := max (bootK K) (massC ρ K)

theorem one_le_tailC' (ρ K : ℝ) : 1 ≤ tailC' ρ K := (one_le_bootK K).trans (le_max_left _ _)

theorem tailBounds_of_drift {ρ K T A : ℝ} {g : ℝ → Measure ℝ} (hρ : Adm ρ) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hg : IsRadon (g T)) (hD : Drift ρ K T (fun t r => W (g t) r))
    (h0 : NormLE ρ (g 0) A) : TailBounds ρ (tailC' ρ K) g A T := by
  have hC := one_le_bootK K
  have hβ : 0 ≤ beta ρ := by
    have : 0 < 2 * ρ - 1 := by linarith [hρ.1]
    unfold beta; positivity
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr0 : 0 < r := by linarith
    have hle : (bootK K * A ^ 2 * T) ^ (1 / (2 * ρ - 1)) ≤ r :=
      le_trans (Real.rpow_le_rpow (by positivity) (by gcongr; exact le_max_left _ _) hβ)
        ((le_max_right _ _).trans hr)
    obtain ⟨h1, h2⟩ := bootstrap' hρ.1 hT hA hD h0 (max_le hr1 hle)
    exact ⟨h1, h2.trans (by gcongr; exact le_max_left _ _)⟩
  · refine (mass_le (N := fun t r => N (g t) r) hρ.1 hρ.2 hT hA hD h0
      (fun r q _ h => N_mono hg h) (fun q hq => N_le_W hg hq) hr).trans ?_
    have : 0 ≤ max (max r 1) ((A ^ 2 * T) ^ (1 / (2 * ρ - 1))) :=
      le_max_of_le_left (le_max_of_le_left hr.le)
    unfold Lam beta
    gcongr
    exact le_max_right _ _

theorem bootC (hU : UpperC) : BootC := by
  intro ρ hρ
  obtain ⟨C₀, -, hC₀⟩ := hU ρ hρ
  refine ⟨tailC' ρ C₀, one_le_tailC' _ _, fun g gd A T M hA _ h0 hg hint hinc t ht => ?_⟩
  exact tailBounds_of_drift hρ ht.1 hA.le (hg t ht).1
    ((mkDrift hC₀ hg hint hinc).restrict ht.2) h0

/-! ### Ramp solutions on `[0, ∞)` -/

section ramp
variable {ρ : ℝ} {I : Set ℝ} {g : ℝ → Measure ℝ}

theorem ramp_eq (h : RampSol ρ I g) {s t r : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t)
    (hr : 0 < r) : W (g t) r - W (g s) r = ∫ τ in s..t, D (g τ) r := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  · exact h.ramp s hs t ht hlt r hr

theorem ramp_int (h : RampSol ρ I g) {s t r : ℝ} (hsub : Icc s t ⊆ I) (hst : s ≤ t)
    (hr : 0 < r) : IntervalIntegrable (fun τ => D (g τ) r) volume s t :=
  ((h.dcont r hr).mono hsub).intervalIntegrable_of_Icc hst

theorem ramp_mono (hF : FinC) (hρ : Adm ρ) (h : RampSol ρ I g) {s t r : ℝ}
    (hsub : Icc s t ⊆ I) (hst : s ≤ t) (hr : 0 < r) : W (g s) r ≤ W (g t) r := by
  rw [← sub_nonneg, ramp_eq h (hsub ⟨le_rfl, hst⟩) (hsub ⟨hst, le_rfl⟩) hst hr]
  exact intervalIntegral.integral_nonneg hst fun u hu => ((hF ρ hρ _ (h.mem u (hsub hu))).1 r hr).2

theorem radon_of (h : RampSol ρ I g) {t : ℝ} (ht : t ∈ I) : IsRadon (g t) := (h.mem t ht).1

theorem Icc_sub_Ici {s t : ℝ} (hs : 0 ≤ s) : Icc s t ⊆ Ici 0 := fun _ hu => hs.trans hu.1

end ramp

theorem aprioriC (hU : UpperC) (hF : FinC) : AprioriC := by
  intro ρ hρ
  obtain ⟨C₀, -, hC₀⟩ := hU ρ hρ
  refine ⟨tailC' ρ C₀, by linarith [one_le_tailC' ρ C₀], fun g A h h0 t ht => ?_⟩
  have h0I : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  obtain ⟨M, hM⟩ := h.bdd 0 h0I t ht ht
  have hD := mkDrift (T := t) (g := g) (gd := g) hC₀
    (fun u hu => ⟨radon_of h hu.1, radon_of h hu.1, hM u hu, fun _ _ => le_rfl⟩)
    (fun r hr => ramp_int h (Icc_sub_Ici le_rfl) ht (by linarith))
    (fun s u r hs hsu _ hr => ⟨sub_nonneg.mpr (ramp_mono hF hρ h (Icc_sub_Ici hs) hsu
      (by linarith)), (ramp_eq h hs (hs.trans hsu) hsu (by linarith)).le⟩)
  exact tailBounds_of_drift hρ ht (normLE_nonneg h0) (radon_of h ht) hD h0

end WaveKinetic.Laws
end

end
