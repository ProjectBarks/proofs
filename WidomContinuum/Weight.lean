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
# The multiscale weight

The weight of Section 4, the two estimates of Proposition 9, and the abstract form of Lemma 8.
-/

@[expose] public section

section

/-!
# The multiscale weight (Proposition 9), in abstract form

`lam` is the measure `dλ = dθ / s` on the parameter space of the level line,
`ζ θ` the point of the level line and `d θ` its distance to `K`.
`μ` is the charge already divided by `s`, so that `U c r = ∫ κ_r(c, v) dμ`.
The scales are `R * 2 ^ k` for `k < N`.
-/

namespace WidomContinuum.Proof.Wt

open MeasureTheory Finset Real
open scoped ENNReal

noncomputable section

/-- The smoothing kernel `(1 + |c - v| / r) ^ (-6)`. -/
def kap (r : ℝ) (c v : ℂ) : ℝ := (r / (r + dist c v)) ^ 6

/-- The smoothed charge. -/
def sm (μ : Measure ℂ) (r : ℝ) (c : ℂ) : ℝ := ∫ v, kap r c v ∂μ

/-- The `k`-th scale. -/
def sc (R : ℝ) (k : ℕ) : ℝ := R * 2 ^ k

/-- `(d / r) ^ 2` when `d ≤ r`, else `0`. -/
def cf (d r : ℝ) : ℝ := if d ≤ r then (d / r) ^ 2 else 0

/-- The multiscale weight at a point `c` with distance `d`. -/
def wt (μ : Measure ℂ) (R : ℝ) (N : ℕ) (c : ℂ) (d : ℝ) : ℝ :=
  ∑ k ∈ range N, cf d (sc R k) * √(sm μ (sc R k) c)

/-- The charge density of the weight. -/
def dens (μ : Measure ℂ) (R : ℝ) (N : ℕ) (c : ℂ) (d : ℝ) (v : ℂ) : ℝ :=
  ∑ k ∈ range N, cf d (sc R k) / √(sm μ (sc R k) c) * kap (sc R k) c v

/-- The common majorant. -/
def maj (R : ℝ) (N : ℕ) (β : ℕ → ℝ) (c : ℂ) (d : ℝ) (v : ℂ) : ℝ :=
  ∑ k ∈ range N, if dist c v ≤ sc R k then (d / sc R k) ^ 2 * β k else 0

/-! ### Kernel comparisons -/

lemma kap_pos {r : ℝ} (hr : 0 < r) (c v : ℂ) : 0 < kap r c v := by
  unfold kap; positivity

lemma kap_le_one {r : ℝ} (hr : 0 < r) (c v : ℂ) : kap r c v ≤ 1 := by
  unfold kap
  apply pow_le_one₀ (by positivity)
  rw [div_le_one (by positivity)]
  linarith [dist_nonneg (x := c) (y := v)]

lemma continuous_kap {r : ℝ} (hr : 0 < r) : Continuous fun p : ℂ × ℂ => kap r p.1 p.2 := by
  unfold kap
  exact (continuous_const.div (continuous_const.add (continuous_fst.dist continuous_snd))
    (fun p => (add_pos_of_pos_of_nonneg hr dist_nonneg).ne')).pow 6

lemma continuous_kap_right {r : ℝ} (hr : 0 < r) (c : ℂ) : Continuous (kap r c) := by
  unfold kap
  exact (continuous_const.div (continuous_const.add (continuous_const.dist continuous_id))
    (fun p => (add_pos_of_pos_of_nonneg hr dist_nonneg).ne')).pow 6

lemma continuous_kap_left {r : ℝ} (hr : 0 < r) (v : ℂ) : Continuous fun c => kap r c v := by
  unfold kap
  exact (continuous_const.div (continuous_const.add (continuous_id.dist continuous_const))
    (fun p => (add_pos_of_pos_of_nonneg hr dist_nonneg).ne')).pow 6

lemma kap_le_mul {r t q : ℝ} {c c' v : ℂ} (hr : 0 < r) (ht : 0 < t) (hq : 0 ≤ q)
    (h : r * (t + dist c' v) ≤ q * (t * (r + dist c v))) : kap r c v ≤ q ^ 6 * kap t c' v := by
  unfold kap
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Moving the centre by at most `r` costs a factor `2 ^ 6`. -/
lemma kap_shift {r : ℝ} (hr : 0 < r) {c c' : ℂ} (h : dist c c' ≤ r) (v : ℂ) :
    kap r c v ≤ 2 ^ 6 * kap r c' v := by
  apply kap_le_mul hr hr (by norm_num)
  have := dist_triangle c' c v
  rw [dist_comm c' c] at this
  have : r + dist c' v ≤ 2 * (r + dist c v) := by linarith [dist_nonneg (x := c) (y := v)]
  nlinarith

/-- Enlarging the scale costs at most the sixth power of the ratio. -/
lemma kap_scale {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (c v : ℂ) :
    kap t c v ≤ (t / r) ^ 6 * kap r c v := by
  have ht : 0 < t := hr.trans_le hrt
  apply kap_le_mul ht hr (by positivity)
  have : t / r * (r * (t + dist c v)) = t * (t + dist c v) := by field_simp
  rw [this]
  gcongr

lemma kap_mono {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (c v : ℂ) : kap r c v ≤ kap t c v := by
  have ht : 0 < t := hr.trans_le hrt
  have := kap_le_mul (q := 1) (c := c) (c' := c) (v := v) hr ht (by norm_num)
    (by nlinarith [dist_nonneg (x := c) (y := v)])
  simpa using this

lemma kap_far {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {c v : ℂ} (h : t ≤ 2 * dist c v) :
    kap r c v ≤ (2 * (r / t)) ^ 6 := by
  unfold kap
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have : 2 * (r / t) * (r + dist c v) = r * ((2 * r + 2 * dist c v) / t) := by field_simp
  rw [this]
  apply le_mul_of_one_le_right hr.le
  rw [le_div_iff₀ ht]; linarith

/-! ### The smoothed charge -/

section charge
variable {μ : Measure ℂ} [IsFiniteMeasure μ]

lemma integrable_kap {r : ℝ} (hr : 0 < r) (c : ℂ) : Integrable (kap r c) μ :=
  Integrable.of_bound (C := 1) (continuous_kap_right hr c).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (kap_pos hr c v).le]; exact kap_le_one hr c v)

lemma sm_nonneg {r : ℝ} (hr : 0 < r) (c : ℂ) : 0 ≤ sm μ r c :=
  integral_nonneg fun v => (kap_pos hr c v).le

lemma sm_le_mul {r t q : ℝ} {c c' : ℂ} (hr : 0 < r) (ht : 0 < t)
    (h : ∀ v, kap r c v ≤ q * kap t c' v) : sm μ r c ≤ q * sm μ t c' := by
  unfold sm
  rw [← integral_const_mul]
  exact integral_mono (integrable_kap hr c) ((integrable_kap ht c').const_mul q) h

lemma continuous_sm {r : ℝ} (hr : 0 < r) : Continuous (sm μ r) := by
  unfold sm
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun c => (continuous_kap_right hr c).aestronglyMeasurable) (fun c => ?_)
    (integrable_const 1) (Filter.Eventually.of_forall fun v => continuous_kap_left hr v)
  exact Filter.Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (kap_pos hr c v).le]; exact kap_le_one hr c v

end charge

/-! ### Scales -/

lemma sc_pos {R : ℝ} (hR : 0 < R) (k : ℕ) : 0 < sc R k := by unfold sc; positivity

lemma sc_mono {R : ℝ} (hR : 0 < R) : Monotone (sc R) := fun i j h => by
  unfold sc; gcongr; norm_num

lemma cf_nonneg (d r : ℝ) : 0 ≤ cf d r := by unfold cf; split_ifs <;> positivity

lemma cf_le (d r : ℝ) : cf d r ≤ (d / r) ^ 2 := by
  unfold cf; split_ifs
  · exact le_rfl
  · positivity

lemma measurable_cf (r : ℝ) : Measurable fun d => cf d r := by
  unfold cf
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

/-- A scale comparable to a given distance. -/
lemma exists_scale {R ρ : ℝ} {N : ℕ} (hR : 0 < R) (h1 : R ≤ 2 * ρ) (h2 : ρ ≤ sc R (N - 1))
    (hN : 0 < N) : ∃ l < N, ρ ≤ sc R l ∧ sc R l ≤ 2 * ρ := by
  classical
  have hex : ∃ l, ρ ≤ sc R l := ⟨_, h2⟩
  refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex h2) (by omega), Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; simpa [sc] using h1
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have := Nat.find_min hex (m := j) (by omega)
    rw [hj]; unfold sc at *; rw [pow_succ]; linarith

lemma sum_geom_half (n : ℕ) : ∑ j ∈ range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have : ∀ n : ℕ, ∑ j ∈ range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [this]; have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

/-- Sum of `min (r_k / r_l) (r_l / r_k)` over scales. -/
lemma sum_ratio_le {R : ℝ} (hR : 0 < R) (N l : ℕ) :
    ∑ k ∈ range N, min (sc R k / sc R l) (sc R l / sc R k) ≤ 4 := by
  have key : ∀ k, min (sc R k / sc R l) (sc R l / sc R k) ≤
      (if k ≤ l then (1 / 2 : ℝ) ^ (l - k) else 0) + (if l < k then (1 / 2 : ℝ) ^ (k - l) else 0) := by
    intro k
    rcases le_or_gt k l with h | h
    · simp only [h, ite_true, not_lt.2 h, ite_false, add_zero]
      apply min_le_of_left_le
      apply le_of_eq
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.add_sub_cancel_left, sc, pow_add, one_div, inv_pow]
      field_simp
    · simp only [h, ite_true, not_le.2 h, ite_false, zero_add]
      apply min_le_of_right_le
      apply le_of_eq
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.le
      simp only [Nat.add_sub_cancel_left, sc, pow_add, one_div, inv_pow]
      field_simp
  refine (sum_le_sum fun k _ => key k).trans ?_
  rw [sum_add_distrib]
  have A : ∑ k ∈ range N, (if k ≤ l then (1 / 2 : ℝ) ^ (l - k) else 0) ≤ 2 := by
    rw [← sum_filter]
    calc _ ≤ ∑ k ∈ range (l + 1), (1 / 2 : ℝ) ^ (l - k) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp at hk ⊢; omega
          · intros; positivity
      _ = ∑ k ∈ range (l + 1), (1 / 2 : ℝ) ^ k := by
          rw [← sum_range_reflect (fun k => (1 / 2 : ℝ) ^ k)]
          simp
      _ ≤ 2 := sum_geom_half _
  have B : ∑ k ∈ range N, (if l < k then (1 / 2 : ℝ) ^ (k - l) else 0) ≤ 2 := by
    rw [← sum_filter]
    calc _ = ∑ j ∈ ((range N).filter (l < ·)).image (· - l), (1 / 2 : ℝ) ^ j := by
          rw [sum_image]
          intro a ha b hb hab
          simp at ha hb hab; omega
      _ ≤ ∑ j ∈ range N, (1 / 2 : ℝ) ^ j := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj; simp at hj ⊢; obtain ⟨k, ⟨hk, _⟩, rfl⟩ := hj; omega
          · intros; positivity
      _ ≤ 2 := sum_geom_half _
  linarith

end
end WidomContinuum.Proof.Wt

end

section

/-! # The two estimates for the multiscale weight -/

namespace WidomContinuum.Proof.Wt

open MeasureTheory Finset Real
open scoped ENNReal

noncomputable section

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ} {N : ℕ} {β : ℕ → ℝ} {c v : ℂ} {d : ℝ}

lemma maj_nonneg (hβ : ∀ k, 0 ≤ β k) (c : ℂ) (d : ℝ) (v : ℂ) : 0 ≤ maj R N β c d v := by
  unfold maj; apply sum_nonneg; intro k _
  have := hβ k; split_ifs <;> positivity

lemma le_maj (hβ : ∀ k, 0 ≤ β k) {l : ℕ} (hl : l < N) (h : dist c v ≤ sc R l) :
    (d / sc R l) ^ 2 * β l ≤ maj R N β c d v := by
  unfold maj
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k =>
    if dist c v ≤ sc R k then (d / sc R k) ^ 2 * β k else 0) (fun k _ => ?_) (mem_range.2 hl))
  · simp [h]
  · have := hβ k; split_ifs <;> positivity

/-- Lower bound for `√U` near `v`. -/
lemma one_le_sqrt_sm {r b : ℝ} (hr : 0 < r) (h : dist c v ≤ r) (hb : 1 ≤ b * √(sm μ r v)) :
    1 ≤ 8 * b * √(sm μ r c) := by
  have h1 : sm μ r v ≤ 8 ^ 2 * sm μ r c := by
    have := sm_le_mul (μ := μ) hr hr (fun w => kap_shift hr (c := v) (c' := c)
      (by rwa [dist_comm]) w)
    norm_num at this ⊢; exact this
  have h2 : √(sm μ r v) ≤ 8 * √(sm μ r c) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 8 by norm_num), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt h1
  have hb0 : 0 ≤ b := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hn).le (Real.sqrt_nonneg (sm μ r v))
    linarith
  nlinarith

lemma wt_nonneg (c : ℂ) (d : ℝ) : 0 ≤ wt μ R N c d :=
  sum_nonneg fun _ _ => mul_nonneg (cf_nonneg _ _) (Real.sqrt_nonneg _)

lemma le_wt {l : ℕ} (hl : l < N) (h : d ≤ sc R l) :
    (d / sc R l) ^ 2 * √(sm μ (sc R l) c) ≤ wt μ R N c d := by
  unfold wt
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k =>
    cf d (sc R k) * √(sm μ (sc R k) c))
    (fun k _ => mul_nonneg (cf_nonneg _ _) (Real.sqrt_nonneg _)) (mem_range.2 hl))
  simp [cf, h]

/-- Hypotheses at one pair of points. -/
structure Pair (μ : Measure ℂ) (R : ℝ) (N : ℕ) (β : ℕ → ℝ) (c : ℂ) (d : ℝ) (v : ℂ) : Prop where
  hR : 0 < R
  hN : 0 < N
  hd : 0 < d
  hdv : d ≤ dist c v
  hlo : R ≤ 2 * d
  hhi : dist c v ≤ sc R (N - 1)
  hβ : ∀ k, 0 ≤ β k
  hb : ∀ k < N, dist c v ≤ sc R k → 1 ≤ β k * √(sm μ (sc R k) v)

lemma Pair.scale (P : Pair μ R N β c d v) :
    ∃ l < N, dist c v ≤ sc R l ∧ sc R l ≤ 2 * dist c v ∧ 1 ≤ 8 * β l * √(sm μ (sc R l) c) := by
  obtain ⟨l, hl, h1, h2⟩ := exists_scale P.hR (by linarith [P.hlo, P.hdv]) P.hhi P.hN
  exact ⟨l, hl, h1, h2, one_le_sqrt_sm (sc_pos P.hR l) h1 (P.hb l hl h1)⟩

lemma pos_of_one_le {b u : ℝ} (hb : 0 ≤ b) (h : 1 ≤ 8 * b * √u) : 0 < √u := by
  rcases (Real.sqrt_nonneg u).lt_or_eq with h' | h'
  · exact h'
  · rw [← h'] at h; linarith

lemma Pair.wt_pos (P : Pair μ R N β c d v) : 0 < wt μ R N c d := by
  obtain ⟨l, hl, h1, -, h3⟩ := P.scale
  have := sc_pos P.hR l
  have := P.hd
  have := pos_of_one_le (P.hβ l) h3
  exact lt_of_lt_of_le (by positivity) (le_wt hl (P.hdv.trans h1))

/-- Pointwise form of the second estimate. -/
lemma Pair.ratio_le (P : Pair μ R N β c d v) :
    (d / dist c v) ^ 4 / wt μ R N c d ≤ 128 * maj R N β c d v := by
  obtain ⟨l, hl, h1, h2, h3⟩ := P.scale
  have hr := sc_pos P.hR l
  have hd := P.hd
  have hρ : 0 < dist c v := hd.trans_le P.hdv
  have hu := pos_of_one_le (P.hβ l) h3
  have hb := P.hβ l
  have hw := le_wt (μ := μ) (c := c) hl (P.hdv.trans h1)
  have hm := le_maj (d := d) P.hβ hl h1
  rw [div_le_iff₀ P.wt_pos]
  have hx : d / dist c v ≤ 2 * (d / sc R l) := by
    rw [mul_div_assoc', div_le_div_iff₀ hρ hr]; nlinarith
  calc (d / dist c v) ^ 4 ≤ (2 * (d / sc R l)) ^ 4 := by gcongr
    _ = 16 * (d / sc R l) ^ 4 * 1 := by ring
    _ ≤ 16 * (d / sc R l) ^ 4 * (8 * β l * √(sm μ (sc R l) c)) := by gcongr
    _ = 128 * ((d / sc R l) ^ 2 * β l) * ((d / sc R l) ^ 2 * √(sm μ (sc R l) c)) := by ring
    _ ≤ _ := by
        have := maj_nonneg (R := R) (N := N) P.hβ c d v
        gcongr

/-- Pure algebra for one term of the density. -/
lemma term_le {d r t b u u' κ : ℝ} (hr : 0 < r) (ht : 0 < t) (hb : 0 ≤ b) (hκ : 0 ≤ κ)
    (h3 : 1 ≤ 8 * b * u') (hle : r ≤ t → u' ≤ (t / r) ^ 3 * u) (hge : t ≤ r → u' ≤ u)
    (hκ1 : κ ≤ 1) (hκ2 : κ ≤ (2 * (r / t)) ^ 6) (hu : 0 ≤ u) :
    (d / r) ^ 2 / u * κ ≤ 512 * min (r / t) (t / r) * ((d / t) ^ 2 * b) := by
  have hu' : 0 < u' := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8 * b by positivity) (not_lt.1 hn)
    linarith
  rcases le_total r t with h | h
  · have hq : 0 < r / t := by positivity
    have hq1 : r / t ≤ 1 := (div_le_one ht).2 h
    rw [min_eq_left (hq1.trans ((one_le_div hr).2 h))]
    have e : t / r = 1 / (r / t) := by field_simp
    have e2 : d / r = (d / t) / (r / t) := by field_simp
    have h4 := hle h
    rw [e] at h4
    rw [e2]
    generalize r / t = q at *
    have h5 : u' * q ^ 3 ≤ u := by
      have : (1 / q) ^ 3 * u = u / q ^ 3 := by ring
      rw [this] at h4; rwa [le_div_iff₀ (by positivity)] at h4
    have hup : 0 < u := lt_of_lt_of_le (by positivity) h5
    have h6 : q ^ 3 / u ≤ 8 * b := by
      rw [div_le_iff₀ hup]
      calc q ^ 3 = 1 * q ^ 3 := by ring
        _ ≤ 8 * b * u' * q ^ 3 := by gcongr
        _ = 8 * b * (u' * q ^ 3) := by ring
        _ ≤ _ := by gcongr
    calc (d / t / q) ^ 2 / u * κ ≤ (d / t / q) ^ 2 / u * (2 * q) ^ 6 := by gcongr
      _ = 64 * q * (d / t) ^ 2 * (q ^ 3 / u) := by field_simp; ring
      _ ≤ 64 * q * (d / t) ^ 2 * (8 * b) := by gcongr
      _ = _ := by ring
  · have hq : 0 < t / r := by positivity
    have hq1 : t / r ≤ 1 := (div_le_one hr).2 h
    rw [min_eq_right (hq1.trans ((one_le_div ht).2 h))]
    have h4 := hge h
    have hup : 0 < u := hu'.trans_le h4
    have h6 : 1 / u ≤ 8 * b := by
      rw [div_le_iff₀ hup]; nlinarith
    have e2 : d / r = (d / t) * (t / r) := by field_simp
    rw [e2]
    generalize t / r = q at *
    calc (d / t * q) ^ 2 / u * κ ≤ (d / t * q) ^ 2 / u * 1 := by gcongr
      _ = q * q * (d / t) ^ 2 * (1 / u) := by ring
      _ ≤ 64 * q * (d / t) ^ 2 * (8 * b) := by gcongr; linarith
      _ = _ := by ring

lemma dens_nonneg (hR : 0 < R) (c : ℂ) (d : ℝ) (v : ℂ) : 0 ≤ dens μ R N c d v :=
  sum_nonneg fun k _ => mul_nonneg (div_nonneg (cf_nonneg _ _) (Real.sqrt_nonneg _))
    (kap_pos (sc_pos hR k) c v).le

/-- Pointwise form of the first estimate. -/
lemma Pair.dens_le (P : Pair μ R N β c d v) : dens μ R N c d v ≤ 2048 * maj R N β c d v := by
  obtain ⟨l, hl, h1, h2, h3⟩ := P.scale
  have ht := sc_pos P.hR l
  have hb := P.hβ l
  have hm := le_maj (d := d) P.hβ hl h1
  have hterm : ∀ k ∈ range N, cf d (sc R k) / √(sm μ (sc R k) c) * kap (sc R k) c v ≤
      512 * min (sc R k / sc R l) (sc R l / sc R k) * ((d / sc R l) ^ 2 * β l) := by
    intro k _
    have hr := sc_pos P.hR k
    have hκ := (kap_pos hr c v).le
    refine le_trans ?_ (term_le (d := d) (u := √(sm μ (sc R k) c)) hr ht hb hκ h3 (fun h => ?_) (fun h => ?_) (kap_le_one hr c v)
      (kap_far hr ht h2) (Real.sqrt_nonneg _))
    · gcongr; exact cf_le _ _
    · rw [← Real.sqrt_sq (show 0 ≤ (sc R l / sc R k) ^ 3 by positivity),
        ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [← pow_mul]
      exact sm_le_mul ht hr (kap_scale hr h c)
    · apply Real.sqrt_le_sqrt
      exact integral_mono (integrable_kap ht c) (integrable_kap hr c) (kap_mono ht h c)
  calc dens μ R N c d v ≤ _ := sum_le_sum hterm
    _ = 512 * (∑ k ∈ range N, min (sc R k / sc R l) (sc R l / sc R k)) *
          ((d / sc R l) ^ 2 * β l) := by rw [mul_sum, sum_mul]
    _ ≤ 512 * 4 * ((d / sc R l) ^ 2 * β l) := by gcongr; exact sum_ratio_le P.hR N l
    _ ≤ _ := by linarith

lemma integrable_dens (hR : 0 < R) (c : ℂ) (d : ℝ) : Integrable (dens μ R N c d) μ :=
  integrable_finsetSum _ fun k _ => (integrable_kap (sc_pos hR k) c).const_mul _

lemma wt_eq (hR : 0 < R) (c : ℂ) (d : ℝ) : wt μ R N c d = ∫ v, dens μ R N c d v ∂μ := by
  unfold wt dens
  rw [integral_finsetSum _ fun k _ => (integrable_kap (sc_pos hR k) c).const_mul _]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  change _ = _ * sm μ (sc R k) c
  rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]

end
end WidomContinuum.Proof.Wt

end

section

/-! # Proposition 9 in abstract form -/

namespace WidomContinuum.Proof.Wt

open MeasureTheory Finset Real
open scoped ENNReal

noncomputable section

/-- Data for the abstract form of Proposition 9. -/
structure Setting {Θ : Type*} [MeasurableSpace Θ] (lam : Measure Θ) (ζ : Θ → ℂ) (d : Θ → ℝ)
    (μ : Measure ℂ) (K : Set ℂ) (R : ℝ) (N : ℕ) (β : ℂ → ℕ → ℝ) (Pk B : ℝ) : Prop where
  hR : 0 < R
  hN : 0 < N
  hζ : Measurable ζ
  hdm : Measurable d
  hμ : ∀ᵐ v ∂μ, v ∈ K
  hd : ∀ θ, 0 < d θ
  hlo : ∀ θ, R ≤ 2 * d θ
  hdv : ∀ θ, ∀ v ∈ K, d θ ≤ dist (ζ θ) v
  hhi : ∀ θ, ∀ v ∈ K, dist (ζ θ) v ≤ sc R (N - 1)
  hβ : ∀ v k, 0 ≤ β v k
  hb : ∀ θ, ∀ v ∈ K, ∀ k < N, dist (ζ θ) v ≤ sc R k → 1 ≤ β v k * √(sm μ (sc R k) v)
  hB : ∀ v ∈ K, ∑ k ∈ range N, β v k ≤ B
  hPk : 0 ≤ Pk
  pack : ∀ v ∈ K, ∀ k < N,
    ∫⁻ θ, ENNReal.ofReal (if dist (ζ θ) v ≤ sc R k then d θ ^ 2 else 0) ∂lam ≤
      ENNReal.ofReal (Pk * sc R k ^ 2)

lemma measurable_wt {Θ : Type*} [MeasurableSpace Θ] {ζ : Θ → ℂ} {d : Θ → ℝ}
    {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ} (N : ℕ) (hR : 0 < R)
    (hζ : Measurable ζ) (hd : Measurable d) : Measurable fun θ => wt μ R N (ζ θ) (d θ) := by
  unfold wt
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((measurable_cf _).comp hd).mul
    (((continuous_sm (sc_pos hR k)).measurable.comp hζ).sqrt)

lemma measurable_dens {Θ : Type*} [MeasurableSpace Θ] {ζ : Θ → ℂ} {d : Θ → ℝ}
    {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ} (N : ℕ) (hR : 0 < R)
    (hζ : Measurable ζ) (hd : Measurable d) :
    Measurable fun p : Θ × ℂ => dens μ R N (ζ p.1) (d p.1) p.2 := by
  unfold dens
  refine Finset.measurable_sum _ fun k _ => ?_
  have hr := sc_pos hR k
  have h1 : Measurable fun p : Θ × ℂ => ζ p.1 := hζ.comp measurable_fst
  have h2 : Measurable fun p : Θ × ℂ => cf (d p.1) (sc R k) :=
    (measurable_cf _).comp (hd.comp measurable_fst)
  have h3 : Measurable fun p : Θ × ℂ => √(sm μ (sc R k) (ζ p.1)) :=
    ((continuous_sm (μ := μ) hr).measurable.comp h1).sqrt
  have h4 : Measurable fun p : Θ × ℂ => kap (sc R k) (ζ p.1) p.2 := by
    unfold kap
    exact (measurable_const.div (measurable_const.add (h1.dist measurable_snd))).pow_const 6
  exact (h2.div h3).mul h4

namespace Setting
variable {Θ : Type*} [MeasurableSpace Θ] {lam : Measure Θ} {ζ : Θ → ℂ} {d : Θ → ℝ}
    {μ : Measure ℂ} {K : Set ℂ} {R : ℝ} {N : ℕ} {β : ℂ → ℕ → ℝ} {Pk B : ℝ}
    (S : Setting lam ζ d μ K R N β Pk B)
include S

lemma pair (θ : Θ) {v : ℂ} (hv : v ∈ K) : Pair μ R N (β v) (ζ θ) (d θ) v :=
  ⟨S.hR, S.hN, S.hd θ, S.hdv θ v hv, S.hlo θ, S.hhi θ v hv, S.hβ v, S.hb θ v hv⟩

lemma lintegral_maj_le {v : ℂ} (hv : v ∈ K) :
    ∫⁻ θ, ENNReal.ofReal (maj R N (β v) (ζ θ) (d θ) v) ∂lam ≤ ENNReal.ofReal (Pk * B) := by
  let f : ℕ → Θ → ℝ := fun k θ => if dist (ζ θ) v ≤ sc R k then d θ ^ 2 else 0
  let g : ℕ → ℝ := fun k => β v k / sc R k ^ 2
  have hg : ∀ k, 0 ≤ g k := fun k => div_nonneg (S.hβ v k) (sq_nonneg _)
  have hf : ∀ k, Measurable (f k) := fun k =>
    Measurable.ite (measurableSet_le (S.hζ.dist measurable_const) measurable_const)
      (S.hdm.pow_const 2) measurable_const
  have e : ∀ θ, ENNReal.ofReal (maj R N (β v) (ζ θ) (d θ) v) =
      ∑ k ∈ range N, ENNReal.ofReal (g k) * ENNReal.ofReal (f k θ) := by
    intro θ
    unfold maj
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := S.hβ v k; split_ifs <;> positivity)]
    refine sum_congr rfl fun k _ => ?_
    rw [← ENNReal.ofReal_mul (hg k)]
    congr 1
    simp only [f, g]
    split_ifs <;> ring
  simp_rw [e]
  rw [lintegral_finsetSum _ fun k _ => (hf k).ennreal_ofReal.const_mul _]
  calc _ ≤ ∑ k ∈ range N, ENNReal.ofReal (Pk * β v k) := by
        refine sum_le_sum fun k hk => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right (S.pack v hv k (mem_range.1 hk)) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (hg k)]
        congr 1
        have := (sc_pos S.hR k).ne'
        simp only [g]; field_simp
    _ = ENNReal.ofReal (Pk * ∑ k ∈ range N, β v k) := by
        rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg S.hPk (S.hβ v k)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (S.hB v hv) S.hPk)

lemma lintegral_le_of_maj {v : ℂ} (hv : v ∈ K) {C : ℝ} (hC : 0 ≤ C) {F : Θ → ℝ}
    (hF : ∀ θ, F θ ≤ C * maj R N (β v) (ζ θ) (d θ) v) :
    ∫⁻ θ, ENNReal.ofReal (F θ) ∂lam ≤ ENNReal.ofReal (C * (Pk * B)) := by
  rw [ENNReal.ofReal_mul hC]
  calc _ ≤ ∫⁻ θ, ENNReal.ofReal C * ENNReal.ofReal (maj R N (β v) (ζ θ) (d θ) v) ∂lam :=
        lintegral_mono fun θ => by
          rw [← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal (hF θ)
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (S.lintegral_maj_le hv) _

variable [IsFiniteMeasure μ]

lemma wt_pos (θ : Θ) {v : ℂ} (hv : v ∈ K) : 0 < wt μ R N (ζ θ) (d θ) := (S.pair θ hv).wt_pos

/-- Second estimate of Proposition 9. -/
theorem ratio_bound {v : ℂ} (hv : v ∈ K) :
    ∫⁻ θ, ENNReal.ofReal ((d θ / dist (ζ θ) v) ^ 4 / wt μ R N (ζ θ) (d θ)) ∂lam ≤
      ENNReal.ofReal (128 * (Pk * B)) :=
  S.lintegral_le_of_maj hv (by norm_num) fun θ => (S.pair θ hv).ratio_le

/-- First estimate of Proposition 9. -/
theorem wt_bound [SFinite lam] :
    ∫⁻ θ, ENNReal.ofReal (wt μ R N (ζ θ) (d θ)) ∂lam ≤
      ENNReal.ofReal (2048 * (Pk * B)) * μ Set.univ := by
  have e : ∀ θ, ENNReal.ofReal (wt μ R N (ζ θ) (d θ)) =
      ∫⁻ v, ENNReal.ofReal (dens μ R N (ζ θ) (d θ) v) ∂μ := fun θ => by
    rw [wt_eq S.hR]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_dens S.hR _ _)
      (Filter.Eventually.of_forall fun v => dens_nonneg S.hR _ _ _)
  simp_rw [e]
  rw [lintegral_lintegral_swap
    (f := fun θ v => ENNReal.ofReal (dens μ R N (ζ θ) (d θ) v))
    (measurable_dens N S.hR S.hζ S.hdm).ennreal_ofReal.aemeasurable, ← lintegral_const]
  exact lintegral_mono_ae (S.hμ.mono fun v hv =>
    S.lintegral_le_of_maj hv (by norm_num) fun θ => (S.pair θ hv).dens_le)

end Setting
end
end WidomContinuum.Proof.Wt

end

section

/-! # Proposition 9 for an atomic measure -/

namespace WidomContinuum.Proof.Wt

open MeasureTheory Finset Real Set
open scoped ENNReal NNReal
open WidomContinuum.Proof.Core (circ smooth scale Active Packing MassData kern GoodWeight WeightC)

noncomputable section

/-- The atomic measure `∑ (ω i / s) δ_{v i}`. -/
def atoms {k : ℕ} (v : Fin k → ℂ) (ω : Fin k → ℝ) (s : ℝ) : Measure ℂ :=
  ∑ i, (ω i / s).toNNReal • Measure.dirac (v i)

instance {k : ℕ} (v : Fin k → ℂ) (ω : Fin k → ℝ) (s : ℝ) : IsFiniteMeasure (atoms v ω s) := by
  unfold atoms; infer_instance

lemma integral_atoms {k : ℕ} (v : Fin k → ℂ) {ω : Fin k → ℝ} {s : ℝ} (hs : 0 < s)
    (hω : ∀ i, 0 ≤ ω i) (f : ℂ → ℝ) : ∫ x, f x ∂atoms v ω s = ∑ i, ω i / s * f (v i) := by
  unfold atoms
  rw [integral_finsetSum_measure fun i _ =>
    (integrable_dirac (by simp)).smul_measure_nnreal]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (div_nonneg (hω i) hs.le)]

lemma kap_eq {r : ℝ} (hr : 0 < r) (c v : ℂ) : kap r c v = 1 / (1 + ‖c - v‖ / r) ^ 6 := by
  unfold kap
  rw [one_div, ← inv_pow, dist_eq_norm]
  congr 1
  field_simp

lemma sm_atoms {k : ℕ} (v : Fin k → ℂ) {ω : Fin k → ℝ} {s r : ℝ} (hs : 0 < s)
    (hω : ∀ i, 0 ≤ ω i) (hr : 0 < r) (c : ℂ) : sm (atoms v ω s) r c = smooth v ω c r / s := by
  unfold sm smooth
  rw [integral_atoms v hs hω, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [kap_eq hr]; ring

lemma sm_le_mass {μ : Measure ℂ} [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r) (c : ℂ) :
    sm μ r c ≤ μ.real univ := by
  have := integral_mono (integrable_kap (μ := μ) hr c) (integrable_const (1 : ℝ))
    (kap_le_one hr c)
  simpa [sm] using this

/-- Clamp to one period. -/
def cl (θ : ℝ) : ℝ := max 0 (min (2 * π) θ)

lemma cl_mem (θ : ℝ) : cl θ ∈ Icc 0 (2 * π) :=
  ⟨le_max_left _ _, max_le two_pi_pos.le (min_le_left _ _)⟩

lemma cl_eq {θ : ℝ} (h : θ ∈ Icc 0 (2 * π)) : cl θ = θ := by
  unfold cl; rw [min_eq_right h.2, max_eq_right h.1]

lemma continuous_cl : Continuous cl := by unfold cl; fun_prop

/-- Lebesgue measure on one period. -/
def per : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

instance : SFinite per := by unfold per; infer_instance

lemma circ_eq {f : ℝ → ℝ} : circ f = ∫ θ, f θ ∂per :=
  intervalIntegral.integral_of_le two_pi_pos.le

lemma circ_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Measurable f) (h0 : ∀ θ, 0 ≤ f θ)
    (h : ∫⁻ θ, ENNReal.ofReal (f θ) ∂per ≤ ENNReal.ofReal C) : circ f ≤ C := by
  rw [circ_eq, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
    hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC h

lemma circ_congr {f g : ℝ → ℝ} (h : ∀ θ ∈ Icc 0 (2 * π), f θ = g θ) : circ f = circ g :=
  intervalIntegral.integral_congr fun θ hθ => h θ (by rwa [uIcc_of_le two_pi_pos.le] at hθ)

lemma intervalIntegrable_ite {ζ : ℝ → ℂ} {d : ℝ → ℝ} (hζ : Continuous ζ) (hd : Continuous d)
    (c : ℂ) (R : ℝ) :
    IntervalIntegrable (fun θ => if ‖ζ θ - c‖ ≤ R ∧ d θ ≤ R then d θ ^ 2 else 0) volume 0
      (2 * π) := by
  have hm : MeasurableSet {θ | ‖ζ θ - c‖ ≤ R ∧ d θ ≤ R} :=
    (measurableSet_le (f := fun θ => ‖ζ θ - c‖) (hζ.sub continuous_const).norm.measurable
      measurable_const).inter
      (measurableSet_le hd.measurable measurable_const)
  have := ((hd.pow 2).intervalIntegrable (μ := volume) 0 (2 * π))
  have h2 : IntervalIntegrable ({θ | ‖ζ θ - c‖ ≤ R ∧ d θ ≤ R}.indicator fun θ => d θ ^ 2)
      volume 0 (2 * π) := ⟨this.1.indicator hm, this.2.indicator hm⟩
  convert h2 using 2 with θ
  simp [Set.indicator]

lemma lintegral_per_le {f : ℝ → ℝ} {C : ℝ} (hf : IntervalIntegrable f volume 0 (2 * π))
    (h0 : ∀ θ, 0 ≤ f θ) (h : circ f ≤ C) :
    ∫⁻ θ, ENNReal.ofReal (f θ) ∂per ≤ ENNReal.ofReal C := by
  rw [circ_eq] at h
  rw [per, ← ofReal_integral_eq_lintegral_ofReal hf.1 (Filter.Eventually.of_forall h0)]
  exact ENNReal.ofReal_le_ofReal h

lemma scale_add (j : ℤ) (k : ℕ) : sc (scale j) k = scale (j + k) := by
  unfold sc scale
  rw [zpow_add₀ two_ne_zero, zpow_natCast]

lemma scale_pos (j : ℤ) : 0 < scale j := zpow_pos two_pos j

/-- A finite dyadic grid ending at `2 ^ J` and starting below `m`. -/
lemma exists_grid (J : ℤ) {m : ℝ} (hm : 0 < m) :
    ∃ (j : ℤ) (n : ℕ), j + n = J ∧ scale j ≤ m := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hm (scale_pos J)) (by norm_num : (1/2:ℝ) < 1)
  refine ⟨J - n, n, by ring, ?_⟩
  have : scale (J - n) = scale J * (1 / 2) ^ n := by
    unfold scale
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
  rw [this]
  rw [lt_div_iff₀ (scale_pos J)] at hn
  linarith

lemma one_le_mul_sqrt {b s U : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (h : s ≤ b ^ 2 * U) :
    1 ≤ b * √(U / s) := by
  have h1 : 1 ≤ b ^ 2 * (U / s) := by rw [mul_div_assoc', le_div_iff₀ hs]; linarith
  have := sqrt_le_sqrt h1
  rwa [sqrt_one, sqrt_mul (sq_nonneg b), sqrt_sq hb] at this

/-- Uniform bounds for the weight. -/
lemma wt_bounds {μ : Measure ℂ} [IsFiniteMeasure μ] {R m : ℝ} {n : ℕ} {c z : ℂ} {d : ℝ}
    (hR : 0 < R) (hm : 0 < m) (hmd : m ≤ d) (hdz : d ≤ dist c z) (hz : dist c z ≤ sc R n)
    (hU : 0 < sm μ (sc R n) z) :
    (m / sc R n) ^ 2 * (√(sm μ (sc R n) z) / 8) ≤ wt μ R (n + 1) c d ∧
      wt μ R (n + 1) c d ≤ (n + 1) * √(μ.real univ) := by
  have ht := sc_pos hR n
  have hd : 0 < d := hm.trans_le hmd
  constructor
  · refine le_trans ?_ (le_wt (Nat.lt_succ_self n) (hdz.trans hz))
    have h1 : sm μ (sc R n) z ≤ 8 ^ 2 * sm μ (sc R n) c := by
      have := sm_le_mul (μ := μ) ht ht (fun w => kap_shift ht (c := z) (c' := c)
        (by rwa [dist_comm]) w)
      norm_num at this ⊢; exact this
    have h2 : √(sm μ (sc R n) z) ≤ 8 * √(sm μ (sc R n) c) := by
      rw [← sqrt_sq (show (0 : ℝ) ≤ 8 by norm_num), ← sqrt_mul (by norm_num)]
      exact sqrt_le_sqrt h1
    gcongr
    linarith
  · unfold wt
    calc _ ≤ ∑ _k ∈ range (n + 1), √(μ.real univ) := by
          refine sum_le_sum fun k _ => ?_
          have hr := sc_pos hR k
          have hc : cf d (sc R k) ≤ 1 := by
            unfold cf; split_ifs with h
            · exact pow_le_one₀ (by positivity) ((div_le_one hr).2 h)
            · exact zero_le_one
          calc _ ≤ 1 * √(μ.real univ) :=
                mul_le_mul hc (sqrt_le_sqrt (sm_le_mass hr c)) (sqrt_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = _ := by simp

open Classical in
/-- `β` restricted to active scales. -/
def betaOf (ζ : ℝ → ℂ) (j : ℤ) (β : ℤ → ℝ) (x : ℂ) (k : ℕ) : ℝ :=
  if Active ζ x (scale (j + k)) then max (β (j + k)) 0 else 0

lemma betaOf_nonneg (ζ : ℝ → ℂ) (j : ℤ) (β : ℤ → ℝ) (x : ℂ) (k : ℕ) :
    0 ≤ betaOf ζ j β x k := by
  unfold betaOf; split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma sum_betaOf_le {ζ : ℝ → ℂ} {j J : ℤ} {n : ℕ} {β : ℤ → ℝ} {x : ℂ} {C : ℝ}
    (hj : j + n = J) (h0 : ∀ i, 0 ≤ β i)
    (h : ∀ F : Finset ℤ, (∀ i ∈ F, i ≤ J ∧ Active ζ x (scale i)) → ∑ i ∈ F, β i ≤ C) :
    ∑ k ∈ range (n + 1), betaOf ζ j β x k ≤ C := by
  classical
  let e : ℕ ↪ ℤ := ⟨fun k => j + k, fun a b hab => by simpa using hab⟩
  have := h ((range (n + 1)).map e |>.filter fun i => Active ζ x (scale i)) fun i hi => by
    simp only [mem_filter, mem_map, Finset.mem_range] at hi
    obtain ⟨⟨k, hk, rfl⟩, ha⟩ := hi
    exact ⟨by change j + k ≤ J; omega, ha⟩
  rw [sum_filter, sum_map] at this
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) this
  unfold betaOf
  simp only [max_eq_left (h0 _)]
  rfl

/-- **Proposition 9.** -/
theorem weightC : WeightC := by
  intro Cp Cg D
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt D one_lt_two
  have hJD : D ≤ scale J := by unfold scale; rw [zpow_natCast]; exact hJ.le
  set P := max Cp 0
  set B := max Cg 0
  have hP : 0 ≤ P := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨J, 2048 * (P * B), ?_⟩
  intro s L ζ d k v ω hs _ hL hζ hd hdL hD hpack ⟨hv, hω, hsum, hβ⟩
  classical
  obtain ⟨z0, hz0⟩ := hL
  obtain ⟨θ0, -, hθ0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 two_pi_pos.le)
    hd.continuousOn
  have hm : 0 < d θ0 := (hdL θ0).1
  obtain ⟨j, n, hj, hjm⟩ := exists_grid J hm
  have hR := scale_pos j
  have htop : sc (scale j) n = scale J := by rw [scale_add, hj]
  have hdist : ∀ θ, ∀ z ∈ L, d θ ≤ dist (ζ θ) z := fun θ z hz => by
    rw [(hdL θ).2]; exact Metric.infDist_le_dist_of_mem hz
  have hfar : ∀ θ, ∀ z ∈ L, dist (ζ θ) z ≤ sc (scale j) n := fun θ z hz => by
    rw [htop, dist_eq_norm]; exact (hD θ z hz).trans hJD
  -- choose `β`
  choose! β hβ0 hβ1 hβ2 using hβ
  set μ := atoms v ω s with hμ
  have hb : ∀ x ∈ L, ∀ i < n + 1, Active ζ x (sc (scale j) i) →
      1 ≤ betaOf ζ j (β x) x i * √(sm μ (sc (scale j) i) x) := by
    intro x hx i hi ha
    rw [sm_atoms v hs hω (sc_pos hR i), scale_add]
    rw [scale_add] at ha
    unfold betaOf; rw [ite_eq_left ha, max_eq_left (hβ0 x hx _)]
    exact one_le_mul_sqrt (hβ0 x hx _) hs (hβ1 x hx _ (by omega) ha)
  have hact : ∀ θ x r, dist (ζ θ) x ≤ r → Active ζ x r := fun θ x r h =>
    ⟨θ, by rwa [← dist_eq_norm]⟩
  have hmass : ∀ᵐ x ∂μ, x ∈ L := by
    rw [hμ, atoms, ae_finsetSum_measure_iff]
    intro i _
    exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact hv i) _
  have hmin : ∀ θ, d θ0 ≤ d (cl θ) := fun θ => hθ0 (cl_mem θ)
  have S : Setting per (fun θ => ζ (cl θ)) (fun θ => d (cl θ)) μ L (scale j) (n + 1)
      (fun x => betaOf ζ j (β x) x) (P * s) B :=
    { hR := hR
      hN := n.succ_pos
      hζ := (hζ.comp continuous_cl).measurable
      hdm := (hd.comp continuous_cl).measurable
      hμ := hmass
      hd := fun θ => (hdL _).1
      hlo := fun θ => by linarith [hmin θ]
      hdv := fun θ => hdist _
      hhi := fun θ => hfar _
      hβ := fun x i => betaOf_nonneg _ _ _ _ _
      hb := fun θ x hx i hi h => hb x hx i hi (hact _ _ _ h)
      hB := fun x hx => (sum_betaOf_le hj (hβ0 x hx) (hβ2 x hx)).trans (le_max_left _ _)
      hPk := by positivity
      pack := fun x hx i _ => by
        have hr := sc_pos hR i
        refine le_trans (le_of_eq ?_) (lintegral_per_le (intervalIntegrable_ite hζ hd x _)
          (fun θ => by split_ifs <;> positivity)
          ((hpack x _ hr).trans (show Cp * s * sc (scale j) i ^ 2 ≤ P * s * sc (scale j) i ^ 2 by
            gcongr; exact le_max_left _ _)))
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        simp only [cl_eq (Ioc_subset_Icc_self hθ), ← dist_eq_norm]
        congr 1
        by_cases h : dist (ζ θ) x ≤ sc (scale j) i
        · simp [h, (hdist θ x hx).trans h]
        · simp [h] }
  have hU : 0 < sm μ (sc (scale j) n) z0 := by
    have := hb z0 hz0 n n.lt_succ_self (hact 0 _ _ (hfar 0 z0 hz0))
    by_contra hn
    rw [sqrt_eq_zero_of_nonpos (not_lt.1 hn)] at this; linarith
  have hbd := fun θ => wt_bounds hR hm (hmin θ) (hdist (cl θ) z0 hz0) (hfar (cl θ) z0 hz0) hU
  have hmeas := measurable_wt (μ := μ) (n + 1) hR S.hζ S.hdm
  refine ⟨fun θ => wt μ (scale j) (n + 1) (ζ (cl θ)) (d (cl θ)), hmeas, ⟨_, _, ?_, fun θ _ => hbd θ⟩, ?_, ?_⟩
  · have := sc_pos hR n; positivity
  · refine circ_le (by positivity) hmeas (fun θ => wt_nonneg _ _) (S.wt_bound.trans ?_)
    have hμ1 : μ univ ≤ ENNReal.ofReal (1 / s) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      apply ENNReal.ofReal_le_ofReal
      have : ∫ _x, (1 : ℝ) ∂μ = μ.real univ := by simp
      rw [← measureReal_def, ← this, hμ, integral_atoms v hs hω]
      simp only [mul_one, ← sum_div]
      gcongr
    refine (mul_le_mul_right hμ1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  · intro z hz
    rw [circ_congr (g := fun θ => (d (cl θ) / dist (ζ (cl θ)) z) ^ 4 /
      wt μ (scale j) (n + 1) (ζ (cl θ)) (d (cl θ))) fun θ hθ => by
        simp only [cl_eq hθ, kern, dist_eq_norm]]
    refine circ_le (by positivity) ?_ (fun θ => div_nonneg (by positivity) (wt_nonneg _ _))
      ((S.ratio_bound hz).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact ((S.hdm.div (S.hζ.dist measurable_const)).pow_const 4).div hmeas
    · have : 0 ≤ P * B * s := by positivity
      nlinarith

end
end WidomContinuum.Proof.Wt

end

section

/-! # Proposition 9 with the top scale chosen first

A variant of `WidomContinuum.Proof.Wt.weightC` in which the top scale `J` is chosen before the constant `Cg`. -/

namespace WidomContinuum.Proof.Core.Glue
open WidomContinuum.Proof.Wt
open MeasureTheory Finset Real Set
open scoped ENNReal NNReal
open WidomContinuum.Proof.Core (circ smooth scale Active Packing MassData kern GoodWeight WeightC)

noncomputable section

/-- **Proposition 9.** -/
theorem weightC' (Cp D : ℝ) : ∃ J : ℤ, ∀ Cg : ℝ, ∃ C : ℝ,
    ∀ (s : ℝ) (L : Set ℂ) (ζ : ℝ → ℂ) (d : ℝ → ℝ) (k : ℕ) (v : Fin k → ℂ) (ω : Fin k → ℝ),
      0 < s → s ≤ 1 / 2 → L.Nonempty → Continuous ζ → Continuous d →
      (∀ θ, 0 < d θ ∧ d θ = Metric.infDist (ζ θ) L) →
      (∀ θ, ∀ z ∈ L, ‖ζ θ - z‖ ≤ D) →
      Packing Cp s ζ d → MassData Cg s J L ζ v ω →
      ∃ y : ℝ → ℝ, GoodWeight C s L ζ d y := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt D one_lt_two
  have hJD : D ≤ scale J := by unfold scale; rw [zpow_natCast]; exact hJ.le
  refine ⟨J, fun Cg => ?_⟩
  set P := max Cp 0
  set B := max Cg 0
  have hP : 0 ≤ P := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨2048 * (P * B), ?_⟩
  intro s L ζ d k v ω hs _ hL hζ hd hdL hD hpack ⟨hv, hω, hsum, hβ⟩
  classical
  obtain ⟨z0, hz0⟩ := hL
  obtain ⟨θ0, -, hθ0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 two_pi_pos.le)
    hd.continuousOn
  have hm : 0 < d θ0 := (hdL θ0).1
  obtain ⟨j, n, hj, hjm⟩ := exists_grid J hm
  have hR := scale_pos j
  have htop : sc (scale j) n = scale J := by rw [scale_add, hj]
  have hdist : ∀ θ, ∀ z ∈ L, d θ ≤ dist (ζ θ) z := fun θ z hz => by
    rw [(hdL θ).2]; exact Metric.infDist_le_dist_of_mem hz
  have hfar : ∀ θ, ∀ z ∈ L, dist (ζ θ) z ≤ sc (scale j) n := fun θ z hz => by
    rw [htop, dist_eq_norm]; exact (hD θ z hz).trans hJD
  -- choose `β`
  choose! β hβ0 hβ1 hβ2 using hβ
  set μ := atoms v ω s with hμ
  have hb : ∀ x ∈ L, ∀ i < n + 1, Active ζ x (sc (scale j) i) →
      1 ≤ betaOf ζ j (β x) x i * √(sm μ (sc (scale j) i) x) := by
    intro x hx i hi ha
    rw [sm_atoms v hs hω (sc_pos hR i), scale_add]
    rw [scale_add] at ha
    unfold betaOf; rw [ite_eq_left ha, max_eq_left (hβ0 x hx _)]
    exact one_le_mul_sqrt (hβ0 x hx _) hs (hβ1 x hx _ (by omega) ha)
  have hact : ∀ θ x r, dist (ζ θ) x ≤ r → Active ζ x r := fun θ x r h =>
    ⟨θ, by rwa [← dist_eq_norm]⟩
  have hmass : ∀ᵐ x ∂μ, x ∈ L := by
    rw [hμ, atoms, ae_finsetSum_measure_iff]
    intro i _
    exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact hv i) _
  have hmin : ∀ θ, d θ0 ≤ d (cl θ) := fun θ => hθ0 (cl_mem θ)
  have S : WidomContinuum.Proof.Wt.Setting per (fun θ => ζ (cl θ)) (fun θ => d (cl θ)) μ L (scale j) (n + 1)
      (fun x => betaOf ζ j (β x) x) (P * s) B :=
    { hR := hR
      hN := n.succ_pos
      hζ := (hζ.comp continuous_cl).measurable
      hdm := (hd.comp continuous_cl).measurable
      hμ := hmass
      hd := fun θ => (hdL _).1
      hlo := fun θ => by linarith [hmin θ]
      hdv := fun θ => hdist _
      hhi := fun θ => hfar _
      hβ := fun x i => betaOf_nonneg _ _ _ _ _
      hb := fun θ x hx i hi h => hb x hx i hi (hact _ _ _ h)
      hB := fun x hx => (sum_betaOf_le hj (hβ0 x hx) (hβ2 x hx)).trans (le_max_left _ _)
      hPk := by positivity
      pack := fun x hx i _ => by
        have hr := sc_pos hR i
        refine le_trans (le_of_eq ?_) (lintegral_per_le (intervalIntegrable_ite hζ hd x _)
          (fun θ => by split_ifs <;> positivity)
          ((hpack x _ hr).trans (show Cp * s * sc (scale j) i ^ 2 ≤ P * s * sc (scale j) i ^ 2 by
            gcongr; exact le_max_left _ _)))
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        simp only [cl_eq (Ioc_subset_Icc_self hθ), ← dist_eq_norm]
        congr 1
        by_cases h : dist (ζ θ) x ≤ sc (scale j) i
        · simp [h, (hdist θ x hx).trans h]
        · simp [h] }
  have hU : 0 < sm μ (sc (scale j) n) z0 := by
    have := hb z0 hz0 n n.lt_succ_self (hact 0 _ _ (hfar 0 z0 hz0))
    by_contra hn
    rw [sqrt_eq_zero_of_nonpos (not_lt.1 hn)] at this; linarith
  have hbd := fun θ => wt_bounds hR hm (hmin θ) (hdist (cl θ) z0 hz0) (hfar (cl θ) z0 hz0) hU
  have hmeas := measurable_wt (μ := μ) (n + 1) hR S.hζ S.hdm
  refine ⟨fun θ => wt μ (scale j) (n + 1) (ζ (cl θ)) (d (cl θ)), hmeas, ⟨_, _, ?_, fun θ _ => hbd θ⟩, ?_, ?_⟩
  · have := sc_pos hR n; positivity
  · refine circ_le (by positivity) hmeas (fun θ => wt_nonneg _ _) (S.wt_bound.trans ?_)
    have hμ1 : μ univ ≤ ENNReal.ofReal (1 / s) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      apply ENNReal.ofReal_le_ofReal
      have : ∫ _x, (1 : ℝ) ∂μ = μ.real univ := by simp
      rw [← measureReal_def, ← this, hμ, integral_atoms v hs hω]
      simp only [mul_one, ← sum_div]
      gcongr
    refine (mul_le_mul_right hμ1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  · intro z hz
    rw [circ_congr (g := fun θ => (d (cl θ) / dist (ζ (cl θ)) z) ^ 4 /
      wt μ (scale j) (n + 1) (ζ (cl θ)) (d (cl θ))) fun θ hθ => by
        simp only [cl_eq hθ, kern, dist_eq_norm]]
    refine circ_le (by positivity) ?_ (fun θ => div_nonneg (by positivity) (wt_nonneg _ _))
      ((S.ratio_bound hz).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact ((S.hdm.div (S.hζ.dist measurable_const)).pow_const 4).div hmeas
    · have : 0 ≤ P * B * s := by positivity
      nlinarith

end
end WidomContinuum.Proof.Core.Glue

end

section

/-! # Lemma 8 in abstract form -/

namespace WidomContinuum.Proof.Wt

open MeasureTheory Finset Real

noncomputable section

/-- A sequence bounded by `G` that halves every `q` steps has sum at most `2 q G`. -/
lemma sum_halving_le {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∀ (G : ℝ) (h : ℕ → ℝ), 0 ≤ G → (∀ k < n, h k ≤ G) → (∀ k, k + q < n → h (k + q) ≤ h k / 2) →
      ∑ k ∈ range n, h k ≤ 2 * q * G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G h hG hle hhalf
    have hq0 : (0 : ℝ) ≤ q := by positivity
    rcases le_total n q with hn | hn
    · calc ∑ k ∈ range n, h k ≤ ∑ k ∈ range n, G := sum_le_sum fun k hk => hle k (mem_range.1 hk)
        _ = n * G := by simp
        _ ≤ q * G := by gcongr
        _ ≤ _ := by nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [sum_range_add]
      have h1 : ∑ k ∈ range q, h k ≤ q * G := by
        calc _ ≤ ∑ k ∈ range q, G := sum_le_sum fun k hk => hle k (by simp at hk; omega)
          _ = _ := by simp
      have h2 := ih m (by omega) (G / 2) (fun k => h (q + k)) (by positivity)
        (fun k hk => by
          have := hhalf k (by omega)
          have := hle k (by omega)
          rw [add_comm]; linarith)
        (fun k hk => by
          have := hhalf (q + k) (by omega)
          simpa [add_assoc] using this)
      linarith

/-- The weight `β` of Lemma 8. Scales `k < n` are small, scales `k ≥ n` are large. -/
def beta (M : ℕ → ℝ) (n : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ M k then (if k < n then 1 / √(c * M k) else 1 / √c) else 0

lemma beta_nonneg (M : ℕ → ℝ) (n : ℕ) (c : ℝ) (k : ℕ) : 0 ≤ beta M n c k := by
  unfold beta; split_ifs <;> positivity

lemma one_le_beta_mul {M : ℕ → ℝ} {n k : ℕ} {c U : ℝ} (hc : 0 < c) (hM : 1 ≤ M k)
    (hsmall : k < n → c * M k ≤ U) (hlarge : n ≤ k → c ≤ U) : 1 ≤ beta M n c k * √U := by
  have key : ∀ a, 0 < a → a ≤ U → 1 ≤ 1 / √a * √U := fun a ha hU => by
    rw [one_div_mul_eq_div, one_le_div (sqrt_pos.2 ha)]; exact sqrt_le_sqrt hU
  unfold beta
  rw [ite_eq_left hM]
  split_ifs with hk
  · exact key _ (by positivity) (hsmall hk)
  · exact key _ hc (hlarge (not_lt.1 hk))

lemma inv_sqrt_halves {a b : ℝ} (ha : 0 < a) (h : 4 * a ≤ b) : 1 / √b ≤ 1 / √a / 2 := by
  have : 2 * √a ≤ √b := by
    have : √(4 * a) = 2 * √a := by
      rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [← this]; exact sqrt_le_sqrt h
  have := sqrt_pos.2 ha
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Summability of `β`. -/
lemma sum_beta_le {M : ℕ → ℝ} {n N q : ℕ} {c : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hmono : Monotone M) (hgrow : ∀ k, k + q < n → 4 * M k ≤ M (k + q)) :
    ∑ k ∈ range N, beta M n c k ≤ (2 * q + (N - n : ℕ)) * (1 / √c) := by
  classical
  have hcs : 0 < √c := sqrt_pos.2 hc
  have hsplit : ∑ k ∈ range N, beta M n c k =
      ∑ k ∈ range (min n N), beta M n c k + ∑ k ∈ Ico (min n N) N, beta M n c k :=
    (sum_range_add_sum_Ico _ (min_le_right n N)).symm
  rw [hsplit, add_mul]
  apply add_le_add
  · set m := min n N
    have hm : m ≤ n := min_le_left _ _
    by_cases hex : ∃ k, 1 ≤ M k
    · set k0 := Nat.find hex
      have hk0 : ∀ k, k0 ≤ k → 1 ≤ M k := fun k hk => (Nat.find_spec hex).trans (hmono hk)
      have hz : ∀ k < k0, beta M n c k = 0 := fun k hk => by
        unfold beta; rw [ite_eq_right (Nat.find_min hex hk)]
      rcases le_total m k0 with hle | hle
      · rw [sum_eq_zero fun k hk => hz k (lt_of_lt_of_le (mem_range.1 hk) hle)]; positivity
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
        rw [hj, sum_range_add, sum_eq_zero fun k hk => hz k (mem_range.1 hk), zero_add]
        have e : ∀ i < j, beta M n c (k0 + i) = 1 / √(c * M (k0 + i)) := fun i hi => by
          unfold beta; rw [ite_eq_left (hk0 _ (by omega)), ite_eq_left (by omega)]
        refine sum_halving_le hq j _ _ (by positivity) (fun i hi => ?_) (fun i hi => ?_)
        · rw [e i hi]
          gcongr
          exact le_mul_of_one_le_right hc.le (hk0 _ (by omega))
        · rw [e i (by omega), e _ hi]
          have h1 := hk0 (k0 + i) (by omega)
          apply inv_sqrt_halves (by positivity)
          have := hgrow (k0 + i) (by omega)
          rw [← add_assoc]; nlinarith
    · rw [sum_eq_zero fun k _ => by unfold beta; rw [ite_eq_right (fun h => hex ⟨k, h⟩)]]
      positivity
  · calc _ ≤ ∑ k ∈ Ico (min n N) N, 1 / √c := by
          refine sum_le_sum fun k hk => ?_
          rw [mem_Ico] at hk
          unfold beta
          rw [ite_eq_right (show ¬ k < n by omega)]
          split_ifs
          · exact le_rfl
          · positivity
      _ = _ := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
          congr 2; omega

end
end WidomContinuum.Proof.Wt

end
