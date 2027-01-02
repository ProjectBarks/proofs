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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# The shape of `-ζ'/ζ` near `1`

Abstract real analysis. `A u` stands for `-ζ'/ζ(1+u)` and `Q u` for `log (u ζ(1+u))`, so that
`Q' = 1/u - A`. If `Q'` is, up to `E`, a sum of terms `Re 1/(u+z)` with `Re z ≥ 0`, then near `0`
it is `1/(u+b)` up to a constant multiple of `E`.
-/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace Shared.Res

open Finset Real Filter Topology Set

/-- Comparison of increments. -/
theorem incr_le {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Icc a b, f' x ≤ g' x) : f b - f a ≤ g b - g a := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun x => g x - f x) (g' x - f' x) x :=
    fun x hx => (hg x hx).sub (hf x hx)
  have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => sub_nonneg.2 (h x (interior_subset hx))) (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab) hab
  simp only at this
  linarith

/-- Data of one zeta function to the right of `1`. -/
structure Data where
  A : ℝ → ℝ
  Q : ℝ → ℝ
  q0 : ℝ
  nonneg : ∀ u, 0 < u → 0 ≤ A u
  deriv : ∀ u, 0 < u → HasDerivAt Q (1 / u - A u) u
  lim : Tendsto Q (𝓝[>] 0) (𝓝 q0)

namespace Data

variable {D : Data}

theorem incr_le_of_lim {g g' : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hc : ContinuousAt g 0)
    (hg : ∀ x ∈ Ioc 0 b, HasDerivAt g (g' x) x) (h : ∀ x ∈ Ioc 0 b, 1 / x - D.A x ≤ g' x) :
    D.Q b - D.q0 ≤ g b - g 0 := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub D.lim)
    (tendsto_const_nhds.sub (hc.tendsto.mono_left nhdsWithin_le_nhds)) ?_
  filter_upwards [Ioc_mem_nhdsGT hb] with a ha
  have hs : Icc a b ⊆ Ioc 0 b := fun x hx => ⟨ha.1.trans_le hx.1, hx.2⟩
  exact incr_le ha.2 (fun x hx => D.deriv x (hs hx).1) (fun x hx => hg x (hs hx))
    fun x hx => h x (hs hx)

theorem le_incr_of_lim {g g' : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hc : ContinuousAt g 0)
    (hg : ∀ x ∈ Ioc 0 b, HasDerivAt g (g' x) x) (h : ∀ x ∈ Ioc 0 b, g' x ≤ 1 / x - D.A x) :
    g b - g 0 ≤ D.Q b - D.q0 := by
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (hc.tendsto.mono_left nhdsWithin_le_nhds))
    (tendsto_const_nhds.sub D.lim) ?_
  filter_upwards [Ioc_mem_nhdsGT hb] with a ha
  have hs : Icc a b ⊆ Ioc 0 b := fun x hx => ⟨ha.1.trans_le hx.1, hx.2⟩
  exact incr_le ha.2 (fun x hx => hg x (hs hx)) (fun x hx => D.deriv x (hs hx).1)
    fun x hx => h x (hs hx)

/-- Near `0`, `Q'` is `1/(u+b)` up to `E` and an integrable error. -/
def Model (b E T : ℝ) : Prop :=
  0 < b ∧ ∀ u, 0 < u → u ≤ T → |1 / u - D.A u - 1 / (u + b)| ≤ 2 * b / (u + b) ^ 2 + E

theorem hasDerivAt_model {b : ℝ} (hb : 0 < b) (k c x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun x => log (x + b) - k * (2 * b / (x + b)) + c * x)
      (1 / (x + b) + k * (2 * b / (x + b) ^ 2) + c) x := by
  have hne : x + b ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x + b) 1 x := (hasDerivAt_id x).add_const b
  have h2 := h1.log hne
  have h4 := ((h1.inv hne).const_mul (2 * b)).const_mul k
  have h3 : HasDerivAt (fun x : ℝ => c * x) c x := by simpa using (hasDerivAt_id x).const_mul c
  convert (h2.sub h4).add h3 using 1
  · funext y; simp [div_eq_mul_inv]
  · field_simp; ring

theorem Model.incr {b E T s : ℝ} (h : D.Model b E T) (hs : 0 < s) (hsT : s ≤ T) :
    |D.Q s - D.q0 - (log (s + b) - log b)| ≤ E * s + 2 := by
  have hb := h.1
  have hc : ∀ k c, ContinuousAt (fun x => log (x + b) - k * (2 * b / (x + b)) + c * x) 0 :=
    fun k c => (hasDerivAt_model hb k c 0 le_rfl).continuousAt
  have h1 := D.incr_le_of_lim hs (hc 1 E) (fun x hx => hasDerivAt_model hb 1 E x hx.1.le)
    fun x hx => by linarith [(abs_le.1 (h.2 x hx.1 (hx.2.trans hsT))).2]
  have h2 := D.le_incr_of_lim hs (hc (-1) (-E))
    (fun x hx => hasDerivAt_model hb (-1) (-E) x hx.1.le)
    fun x hx => by linarith [(abs_le.1 (h.2 x hx.1 (hx.2.trans hsT))).1]
  have e : 2 * b / (0 + b) = 2 := by field_simp; ring
  have p : 0 ≤ 2 * b / (s + b) := by positivity
  rw [e] at h1 h2
  simp only [zero_add, mul_zero, add_zero, one_mul, neg_one_mul, neg_mul] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem Model.upper {b E T u : ℝ} (h : D.Model b E T) (hu : 0 < u) (huT : u ≤ T) :
    1 / u - D.A u ≤ 3 / (u + b) + E := by
  have hb := h.1
  have := (abs_le.1 (h.2 u hu huT)).2
  have : 2 * b / (u + b) ^ 2 ≤ 2 / (u + b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e : 3 / (u + b) = 1 / (u + b) + 2 / (u + b) := by ring
  linarith

theorem Model.lower {b E T u : ℝ} (h : D.Model b E T) (hu : 0 < u) (huT : u ≤ T) :
    D.A u ≤ 3 * b / u ^ 2 + E := by
  have hb := h.1
  have := (abs_le.1 (h.2 u hu huT)).1
  have h1 : 2 * b / (u + b) ^ 2 ≤ 2 * b / u ^ 2 := by gcongr; linarith
  have h2 : 1 / u - 1 / (u + b) ≤ b / u ^ 2 := by
    rw [div_sub_div _ _ hu.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hb hu, mul_pos (mul_pos hb hu) hb]
  have e : 3 * b / u ^ 2 = b / u ^ 2 + 2 * b / u ^ 2 := by ring
  linarith

end Data

/-! ### Sums over zeros -/

/-- `Re 1/(u + a + c i)`. -/
def fr (a c u : ℝ) : ℝ := (u + a) / ((u + a) ^ 2 + c ^ 2)

section zero
variable {a c u r b : ℝ}

theorem den_ge (ha : 0 ≤ a) (hu : 0 ≤ u) : u ^ 2 + (a ^ 2 + c ^ 2) ≤ (u + a) ^ 2 + c ^ 2 := by
  nlinarith [mul_nonneg hu ha]

theorem fr_nonneg (ha : 0 ≤ a) (hu : 0 ≤ u) : 0 ≤ fr a c u := by unfold fr; positivity

/-- A zero at distance at least `r` contributes at most `9` times its value at `r`. -/
theorem far_le (ha : 0 ≤ a) (hr : 0 < r) (hfar : r ^ 2 ≤ a ^ 2 + c ^ 2) (hu : 0 ≤ u)
    (hur : u ≤ r) : fr a c u ≤ 9 * fr a c r := by
  have h1 : r ^ 2 ≤ (u + a) ^ 2 + c ^ 2 := by nlinarith [den_ge (c := c) ha hu]
  have h1' : 0 < (u + a) ^ 2 + c ^ 2 := lt_of_lt_of_le (by positivity) h1
  have h2 : (r + a) ^ 2 + c ^ 2 ≤ 4 * ((u + a) ^ 2 + c ^ 2) := by
    nlinarith [mul_nonneg hu ha, sq_nonneg (r - a), sq_nonneg c, sq_nonneg u]
  have h2' : 0 < (r + a) ^ 2 + c ^ 2 := by positivity
  rw [fr, fr, mul_div_assoc', div_le_div_iff₀ h1' h2']
  calc (u + a) * ((r + a) ^ 2 + c ^ 2) ≤ (r + a) * (4 * ((u + a) ^ 2 + c ^ 2)) := by gcongr
    _ ≤ _ := by nlinarith [mul_pos (show 0 < r + a by linarith) h1']

theorem near_ge (ha : 0 ≤ a) (hr : 0 < r) (hnear : a ^ 2 + c ^ 2 ≤ r ^ 2) :
    1 / (5 * r) ≤ fr a c (4 * r) := by
  have h2' : 0 < (4 * r + a) ^ 2 + c ^ 2 := by positivity
  rw [fr, div_le_div_iff₀ (by positivity) h2']
  have : a ≤ r := by nlinarith [sq_nonneg c]
  nlinarith [mul_le_mul_of_nonneg_left this hr.le]

/-- One zero at distance `b`. -/
theorem fr_model (ha : 0 ≤ a) (hb : 0 < b) (hb2 : b ^ 2 = a ^ 2 + c ^ 2) (hu : 0 < u) :
    |fr a c u - 1 / (u + b)| ≤ 2 * b / (u + b) ^ 2 := by
  have hab : a ≤ b := by nlinarith [sq_nonneg c]
  set d := (u + a) ^ 2 + c ^ 2 with hd
  have hd1 : u ^ 2 + b ^ 2 ≤ d := by rw [hd, hb2]; exact den_ge ha hu.le
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd1
  have hub : 0 < u + b := by positivity
  have e : fr a c u - 1 / (u + b) = (b - a) * (u - b) / (d * (u + b)) := by
    rw [fr, ← hd, div_sub_div _ _ hd0.ne' hub.ne']
    congr 1; rw [hd]; ring_nf; linear_combination hb2
  rw [e, abs_div, abs_of_pos (mul_pos hd0 hub), abs_mul, abs_of_nonneg (sub_nonneg.2 hab),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (b - a) * |u - b| ≤ b * (u + b) :=
    mul_le_mul (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hb.le
  calc (b - a) * |u - b| * (u + b) ^ 2 ≤ b * (u + b) * (u + b) ^ 2 := by gcongr
    _ ≤ b * (u + b) * (2 * d) := by gcongr; nlinarith [sq_nonneg (u - b)]
    _ = _ := by ring

end zero

/-- **Extraction of the model.** -/
theorem Data.exists_model (D : Data) {ι : Type*} (S : Finset ι) (a c : ι → ℝ) {E T : ℝ}
    (hE : 0 < E) (hT : 1 / E ≤ T)
    (hz : ∀ i ∈ S, 0 ≤ a i ∧ 0 < a i ^ 2 + c i ^ 2)
    (hD : ∀ u, 0 < u → u ≤ T → |1 / u - D.A u - ∑ i ∈ S, fr (a i) (c i) u| ≤ E) :
    ∃ b, b ≤ 1 / (16 * E) ∧ D.Model b (200 * E) (1 / (16 * E)) := by
  classical
  set r := 1 / (16 * E) with hrdef
  have hr : 0 < r := by positivity
  have hEr : E = 1 / (16 * r) := by rw [hrdef]; field_simp
  have hrT : 4 * r ≤ T := by
    refine le_trans ?_ hT; rw [hrdef, mul_one_div, div_le_div_iff₀ (by positivity) hE]; linarith
  have hsum : ∀ u, 0 < u → u ≤ T → ∑ i ∈ S, fr (a i) (c i) u ≤ 1 / u + E := fun u hu huT => by
    linarith [(abs_le.1 (hD u hu huT)).1, D.nonneg u hu]
  set N := S.filter fun i => a i ^ 2 + c i ^ 2 ≤ r ^ 2
  set F := S.filter fun i => ¬ a i ^ 2 + c i ^ 2 ≤ r ^ 2
  have hsplit : ∀ u, ∑ i ∈ S, fr (a i) (c i) u =
      ∑ i ∈ N, fr (a i) (c i) u + ∑ i ∈ F, fr (a i) (c i) u :=
    fun u => (sum_filter_add_sum_filter_not _ _ _).symm
  have hF0 : ∀ u, 0 ≤ u → 0 ≤ ∑ i ∈ F, fr (a i) (c i) u := fun u hu =>
    sum_nonneg fun i hi => fr_nonneg (hz i (mem_filter.1 hi).1).1 hu
  have hN0 : ∀ u, 0 ≤ u → 0 ≤ ∑ i ∈ N, fr (a i) (c i) u := fun u hu =>
    sum_nonneg fun i hi => fr_nonneg (hz i (mem_filter.1 hi).1).1 hu
  have hF : ∀ u, 0 < u → u ≤ r → ∑ i ∈ F, fr (a i) (c i) u ≤ 160 * E := fun u hu hur => by
    calc _ ≤ ∑ i ∈ F, 9 * fr (a i) (c i) r := sum_le_sum fun i hi =>
          far_le (hz i (mem_filter.1 hi).1).1 hr (not_le.1 (mem_filter.1 hi).2).le hu.le hur
      _ = 9 * ∑ i ∈ F, fr (a i) (c i) r := (mul_sum ..).symm
      _ ≤ 9 * (1 / r + E) := by
          gcongr; linarith [hsum r hr (by linarith), hsplit r, hN0 r hr.le]
      _ ≤ _ := by rw [hEr]; field_simp; norm_num
  have hcard : N.card ≤ 1 := by
    by_contra hc
    have hc : (2 : ℝ) ≤ N.card := by exact_mod_cast (show 2 ≤ N.card by omega)
    have h4 : 0 < 4 * r := by positivity
    have := card_nsmul_le_sum N (fun i => fr (a i) (c i) (4 * r)) (1 / (5 * r)) fun i hi =>
      near_ge (hz i (mem_filter.1 hi).1).1 hr (mem_filter.1 hi).2
    rw [nsmul_eq_mul] at this
    have h5 : 1 / (4 * r) + E < 2 * (1 / (5 * r)) := by rw [hEr]; field_simp; norm_num
    have h6 : 2 * (1 / (5 * r)) ≤ N.card * (1 / (5 * r)) := by gcongr
    linarith [hsum _ h4 hrT, hsplit (4 * r), hF0 _ h4.le]
  have fin : ∀ b, 0 < b → b ≤ r →
      (∀ u, 0 < u → u ≤ r → |∑ i ∈ N, fr (a i) (c i) u - 1 / (u + b)| ≤
        2 * b / (u + b) ^ 2 + 16 * E) →
      ∃ b, b ≤ r ∧ D.Model b (200 * E) r := by
    intro b hb hbr hN
    refine ⟨b, hbr, hb, fun u hu hur => ?_⟩
    have h1 := abs_le.1 (hD u hu (by linarith))
    have h2 := abs_le.1 (hN u hu hur)
    rw [hsplit] at h1
    rw [abs_le]
    constructor <;> linarith [hF u hu hur, hF0 u hu.le]
  rcases N.eq_empty_or_nonempty with hN | ⟨i, hi⟩
  · refine fin r hr le_rfl fun u hu hur => ?_
    rw [hN, sum_empty, zero_sub, abs_neg, abs_of_pos (by positivity)]
    have : 1 / (u + r) ≤ 16 * E := by
      rw [hEr, show 16 * (1 / (16 * r)) = 1 / r by field_simp]; gcongr; linarith
    have : 0 ≤ 2 * r / (u + r) ^ 2 := by positivity
    linarith
  · have hNi : N = {i} := eq_singleton_iff_unique_mem.2
      ⟨hi, fun j hj => card_le_one.1 hcard j hj i hi⟩
    obtain ⟨ha, h0⟩ := hz i (mem_filter.1 hi).1
    refine fin √(a i ^ 2 + c i ^ 2) (sqrt_pos.2 h0)
      (sqrt_le_iff.2 ⟨hr.le, (mem_filter.1 hi).2⟩) fun u hu _ => ?_
    rw [hNi, sum_singleton]
    linarith [fr_model ha (sqrt_pos.2 h0) (sq_sqrt h0.le) hu]

namespace Data

variable {D D' : Data}

/-- The increment up to `s` is `log (s / min b s)` up to `E s + 3`. -/
theorem Model.incr' {b E T s : ℝ} (h : D.Model b E T) (hs : 0 < s) (hsT : s ≤ T) :
    |D.Q s - D.q0 - (log s - log (min b s))| ≤ E * s + 3 := by
  have hb := h.1
  have h1 := abs_le.1 (h.incr hs hsT)
  have h2 : 0 ≤ log (s + b) - log b - (log s - log (min b s)) ∧
      log (s + b) - log b - (log s - log (min b s)) ≤ 1 := by
    have l2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    rcases le_total b s with hbs | hbs
    · rw [min_eq_left hbs]
      have := log_le_log hs (show s ≤ s + b by linarith)
      have := log_le_log (by positivity) (show s + b ≤ 2 * s by linarith)
      rw [log_mul two_ne_zero hs.ne'] at this
      constructor <;> linarith
    · rw [min_eq_right hbs]
      have := log_le_log hb (show b ≤ s + b by linarith)
      have := log_le_log (by positivity) (show s + b ≤ 2 * b by linarith)
      rw [log_mul two_ne_zero hb.ne'] at this
      constructor <;> linarith
  rw [abs_le]; constructor <;> linarith

/-- The scale up to which models are compared. -/
def scl (n E : ℝ) : ℝ := 1 / (768 * n ^ 3 * E)

/-- Comparison of the scales of two models. -/
theorem Model.compare {b b' E E' T n : ℝ} (h : D.Model b E' T) (h' : D'.Model b' E' T)
    (hn : 1 ≤ n) (hE : 0 < E) (hE' : E' ≤ E) (hT : 1 / (16 * n * E) ≤ T)
    (hc : ∀ u, 0 < u → u ≤ T → D.A u ≤ 1 / u - 1 / (2 * n) / u + 6 * n * b' / u ^ 2 + E) :
    min b (scl n E) ≤ 1152 * n ^ 3 * min b' (scl n E) := by
  have hb := h.1
  have hb' := h'.1
  have hn0 : 0 < n := by linarith
  unfold scl
  set s := 1 / (768 * n ^ 3 * E) with hs
  have hs0 : 0 < s := by positivity
  rcases le_total s b' with hle | hle
  · rw [min_eq_right hle]
    have : (1 : ℝ) ≤ 1152 * n ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hn]
    exact (min_le_right _ _).trans (le_mul_of_one_le_left hs0.le this)
  rw [min_eq_left hle]
  refine (min_le_left _ _).trans ?_
  set u := 48 * n ^ 2 * b' with hu
  have hu0 : 0 < u := by positivity
  have huE : 16 * n * E * u ≤ 1 := by
    have : b' * (768 * n ^ 3 * E) ≤ 1 := (le_div_iff₀ (by positivity)).1 hle
    rw [hu]; linarith
  have huT : u ≤ T := le_trans ((le_div_iff₀ (by positivity)).2 (by linarith)) hT
  have h1 := hc u hu0 huT
  have h2 := h.upper hu0 huT
  set x := 1 / (8 * n) / u with hx
  have hx0 : 0 < x := by positivity
  have e1 : 1 / (2 * n) / u = 4 * x := by rw [hx]; field_simp; ring
  have e2 : 6 * n * b' / u ^ 2 = x := by rw [hx, hu]; field_simp; ring
  have e3 : 2 * E ≤ x := by
    rw [hx, le_div_iff₀ hu0, le_div_iff₀ (by positivity)]; linarith
  have h3 : x ≤ 3 / (u + b) := by linarith
  rw [le_div_iff₀ (by positivity), hx] at h3
  have h4 : u + b ≤ 24 * n * u := by
    have : (u + b) / (8 * n * u) ≤ 3 := by
      convert h3 using 1; field_simp
    rw [div_le_iff₀ (by positivity)] at this; linarith
  rw [hu] at h4
  nlinarith [mul_pos (mul_pos hn0 hn0) hb']

/-- **Two residues differ by little** when the scales are comparable. -/
theorem abs_q0_sub_le {b b' E T s K W : ℝ} (h : D.Model b E T) (h' : D'.Model b' E T)
    (hs : 0 < s) (hsT : s ≤ T) (hK : min b s ≤ K * min b' s) (hK' : min b' s ≤ K * min b s)
    (hW : 0 ≤ D.Q s - log s ∧ D.Q s - log s ≤ W)
    (hW' : 0 ≤ D'.Q s - log s ∧ D'.Q s - log s ≤ W) :
    |D.q0 - D'.q0| ≤ log K + 2 * (E * s + 3) + W := by
  have hb := h.1
  have hb' := h'.1
  have m1 : 0 < min b s := lt_min hb hs
  have m2 : 0 < min b' s := lt_min hb' hs
  have hK0 : K ≠ 0 := by rintro rfl; simp at hK; linarith
  have l1 := log_le_log m1 hK
  have l2 := log_le_log m2 hK'
  rw [log_mul hK0 m2.ne'] at l1
  rw [log_mul hK0 m1.ne'] at l2
  have := abs_le.1 (h.incr' hs hsT)
  have := abs_le.1 (h'.incr' hs hsT)
  rw [abs_le]; constructor <;> linarith

/-- **Comparison of two residues.** If `A` is at most `h A'` and `h A'` is at most
`A + (h - 1/2)/u`, up to `E`, the residues are close. -/
theorem abs_q0_sub_le_of_compare {b b' E F T n h W : ℝ} (hm : D.Model b E T)
    (hm' : D'.Model b' E T) (hh : 1 ≤ h) (hhn : h ≤ n) (hE : 0 < E) (hF : 2 * n * E ≤ F)
    (hT : 1 / (16 * n * F) ≤ T)
    (h1 : ∀ u, 0 < u → u ≤ T → D.A u ≤ h * D'.A u + E)
    (h2 : ∀ u, 0 < u → u ≤ T → h * D'.A u ≤ D.A u + (h - 1 / 2) / u + E)
    (hW : 0 ≤ D.Q (scl n F) - log (scl n F) ∧
      D.Q (scl n F) - log (scl n F) ≤ W)
    (hW' : 0 ≤ D'.Q (scl n F) - log (scl n F) ∧
      D'.Q (scl n F) - log (scl n F) ≤ W) :
    |D.q0 - D'.q0| ≤ log (1152 * n ^ 3) + 2 * (E * (scl n F) + 3) + W := by
  have hn : 1 ≤ n := hh.trans hhn
  have hn0 : 0 < n := by linarith
  have hh0 : 0 < h := by linarith
  have hb := hm.1
  have hb' := hm'.1
  have hnE : E ≤ n * E := le_mul_of_one_le_left hE.le hn
  have hhE : h * E ≤ n * E := mul_le_mul_of_nonneg_right hhn hE.le
  have hF0 : 0 < F := by linarith
  have hsT : scl n F ≤ T := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hT
    have : n ≤ n ^ 3 := le_self_pow₀ hn (by norm_num)
    gcongr <;> linarith
  refine abs_q0_sub_le hm hm' (by unfold scl; positivity) hsT
    (hm.compare hm' hn hF0 (by linarith) hT fun u hu huT => ?_)
    (hm'.compare hm hn hF0 (by linarith) hT fun u hu huT => ?_) hW hW'
  · have a1 := mul_le_mul_of_nonneg_left (hm'.lower hu huT) hh0.le
    have a2 : h * (3 * b' / u ^ 2) ≤ 6 * n * b' / u ^ 2 := by
      rw [mul_div_assoc', ← mul_assoc]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hb'.le) (by positivity)
    have a3 : 1 / (2 * n) / u ≤ 1 / u := by
      gcongr; rw [div_le_one (by positivity)]; linarith
    linarith [h1 u hu huT]
  · have a1 := hm.lower hu huT
    have a2 := h2 u hu huT
    have a4 : 3 * b / u ^ 2 ≤ 6 * n * b / u ^ 2 := by gcongr; linarith
    have a5 : 0 ≤ 3 * b / u ^ 2 := by positivity
    have e : (h - 1 / 2) / u = h * (1 / u) - 1 / 2 / u := by ring
    have a3 : h * (1 / (2 * n) / u) ≤ 1 / 2 / u := by
      rw [mul_div_assoc']
      gcongr
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have a6 : 3 * b / u ^ 2 ≤ h * (3 * b / u ^ 2) := le_mul_of_one_le_left a5 hh
    have a9 : 2 * E ≤ h * (2 * E) := le_mul_of_one_le_left (by positivity) hh
    have a8 : D'.A u ≤ 1 / u - 1 / (2 * n) / u + 3 * b / u ^ 2 + 2 * E := by
      refine le_of_mul_le_mul_left ?_ hh0
      linarith
    linarith

end Data

end Shared.Res
end
