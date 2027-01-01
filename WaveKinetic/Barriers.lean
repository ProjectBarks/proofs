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

public import WaveKinetic.Scaling

/-!
# Discrete transport and barriers

An upwind transport operator on the lattice, power barriers, and an invariant polytope.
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
/-! ## Discrete transport on the lattice and estimates for power barriers. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame
open Finset (range sum_range_succ sum_range_succ' sum_congr sum_add_distrib sum_sub_distrib
  mul_sum sum_mul sum_le_sum sum_nonneg mem_range)

/-- Ramp weights at node `k`. -/
noncomputable def rk (h : ℝ) (k i : ℕ) : ℝ := max (pos h k - pos h i) 0

/-- Discrete ramp transform, meaningful for signed vectors. -/
noncomputable def wk (h : ℝ) (n : ℕ) (m : ℕ → ℝ) (k : ℕ) : ℝ := pr n (rk h k) m

theorem Wk_eq {h : ℝ} {n : ℕ} {m : ℕ → ℝ} (hm : NonNeg n m) (k : ℕ) : Wk h n m k = wk h n m k :=
  W_lat hm _

theorem mem_sites {n i : ℕ} : i ∈ sites n ↔ i ≤ n := by simp [sites]

theorem pos_succ (h : ℝ) (k : ℕ) : pos h (k + 1) = pos h k + h := by unfold pos; push_cast; ring

theorem rk_of_le {h : ℝ} (hh : 0 < h) {k i : ℕ} (hik : i ≤ k) : rk h k i = (k - i) * h := by
  rw [rk, max_eq_left (sub_nonneg.mpr (pos_mono hh hik))]; unfold pos; ring

theorem rk_of_ge {h : ℝ} (hh : 0 < h) {k i : ℕ} (hik : k ≤ i) : rk h k i = 0 :=
  max_eq_right (sub_nonpos.mpr (pos_mono hh hik))

theorem wk_zero {h : ℝ} (hh : 0 < h) (n : ℕ) (m : ℕ → ℝ) : wk h n m 0 = 0 := by
  unfold wk pr
  exact Finset.sum_eq_zero fun i _ => by simp [rk_of_ge hh (Nat.zero_le i)]

theorem wk_succ_top {h : ℝ} (hh : 0 < h) (n : ℕ) (m : ℕ → ℝ) :
    wk h n m (n + 1) = wk h n m n + h * mass n m := by
  rw [wk, wk, pr, pr, mass, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := mem_sites.mp hi
  rw [rk_of_le hh this, rk_of_le hh (this.trans n.le_succ)]; push_cast; ring

/-- Discrete transport operator on ramp sequences. -/
noncomputable def Lop (ρ : ℝ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  beta ρ * (k * (w (k + 1) - w k) - (2 - ρ) * w k)

/-- Upwind transport with inflow at the last site. -/
noncomputable def Tr (ρ M : ℝ) (n : ℕ) (m : ℕ → ℝ) (i : ℕ) : ℝ :=
  -(gamma ρ) * m i - beta ρ * i * m i + (if i < n then beta ρ * (i + 1) * m (i + 1) else 0) +
    (if i = n then gamma ρ * M else 0)

theorem pr_Tr (ρ M : ℝ) (n : ℕ) (f m : ℕ → ℝ) :
    pr n f (Tr ρ M n m) =
      pr n (fun i => -(gamma ρ) * f i + beta ρ * i * (f (i - 1) - f i)) m + gamma ρ * M * f n := by
  have e1 : ∑ i ∈ range (n + 1), (if i < n then beta ρ * (i + 1) * m (i + 1) else 0) * f i =
      ∑ i ∈ range (n + 1), m i * (beta ρ * i * f (i - 1)) := by
    rw [sum_range_succ, sum_range_succ' _ n]
    simp only [lt_irrefl, ite_false, zero_mul, add_zero, Nat.cast_zero, mul_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (mem_range.mp hi)]; push_cast; ring
  have e2 : ∑ i ∈ range (n + 1), (if i = n then gamma ρ * M else 0) * f i = gamma ρ * M * f n := by
    simp
  have e3 : ∑ i ∈ range (n + 1), m i * (-(gamma ρ) * f i + beta ρ * i * (f (i - 1) - f i)) =
      ∑ i ∈ range (n + 1), (-(gamma ρ) * m i - beta ρ * i * m i) * f i +
        ∑ i ∈ range (n + 1), m i * (beta ρ * i * f (i - 1)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  simp only [pr, sites, Tr, add_mul, sum_add_distrib]
  rw [e1, e2, e3]

theorem mass_Tr (ρ M : ℝ) (n : ℕ) (m : ℕ → ℝ) :
    mass n (Tr ρ M n m) = gamma ρ * (M - mass n m) := by
  have : pr n (fun i => -(gamma ρ) * 1 + beta ρ * i * (1 - 1)) m = -(gamma ρ) * mass n m := by
    rw [pr, mass, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [← pr_one, pr_Tr, this]; ring

theorem wk_Tr {h : ℝ} (hh : 0 < h) (ρ M : ℝ) {n k : ℕ} (hk : k ≤ n) (m : ℕ → ℝ) :
    wk h n (Tr ρ M n m) k = Lop ρ (wk h n m) k := by
  rw [wk, pr_Tr, rk_of_ge hh hk, mul_zero, add_zero, Lop, wk, wk, pr, pr, pr,
    ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have key : (i : ℝ) * (rk h k (i - 1) - rk h k i) = k * (rk h (k + 1) i - rk h k i) - rk h k i := by
    rcases Nat.lt_or_ge k i with hi | hi
    · rw [rk_of_ge hh hi.le, rk_of_ge hh (k := k + 1) hi, rk_of_ge hh (i := i - 1) (by omega)]
      ring
    · rw [rk_of_le hh hi, rk_of_le hh (hi.trans k.le_succ)]
      rcases i with _ | i
      · simp; ring
      · rw [Nat.add_sub_cancel, rk_of_le hh (by omega)]; push_cast; ring
  simp only [gamma]
  linear_combination (m i * beta ρ) * key

theorem Tr_ge {ρ M : ℝ} (hρ : Adm ρ) (hM : 0 ≤ M) {n i : ℕ} {m : ℕ → ℝ} (hm : NonNeg n m)
    (hi : i ≤ n) : -(beta ρ * (n + 1)) * m i ≤ Tr ρ M n m i := by
  have hβ := Frame.beta_pos hρ
  have hγ := gamma_pos hρ
  have hmi := hm i (mem_sites.mpr hi)
  have h1 : 0 ≤ (if i < n then beta ρ * (i + 1) * m (i + 1) else 0) := by
    split_ifs with h
    · have := hm (i + 1) (mem_sites.mpr h); positivity
    · exact le_rfl
  have h2 : 0 ≤ (if i = n then gamma ρ * M else 0) := by split_ifs <;> positivity
  have h3 : gamma ρ + beta ρ * i ≤ beta ρ * (n + 1) := by
    have : (i : ℝ) ≤ n := by exact_mod_cast hi
    unfold gamma; nlinarith [hρ.1]
  have := mul_le_mul_of_nonneg_right h3 hmi
  unfold Tr; linarith

/-! ### Power barriers -/

theorem succ_rpow {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    pos h (k + 1) ^ p = pos h k ^ p * (1 + 1 / (k : ℝ)) ^ p := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.mul_rpow (by unfold pos; positivity) (by positivity), pos_succ]
  congr 1; unfold pos; field_simp

/-- Lower bound for the discrete derivative of a convex power. -/
theorem incr_ge {h p : ℝ} (hh : 0 < h) (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    p * pos h k ^ p ≤ k * (pos h (k + 1) ^ p - pos h k ^ p) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < pos h k ^ p := Real.rpow_pos_of_pos (by unfold pos; positivity) _
  have := one_add_mul_self_le_rpow_one_add (s := 1 / k) (by
    have : (0:ℝ) < 1 / k := by positivity
    linarith) hp
  rw [succ_rpow hh hk]
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (k : ℝ) * pos h k ^ p)
  have e : (k : ℝ) * pos h k ^ p * (1 + p * (1 / k)) = k * pos h k ^ p + p * pos h k ^ p := by
    field_simp
  linarith

/-- Upper bound for the discrete derivative of a power. -/
theorem incr_le {h p : ℝ} (hh : 0 < h) (hp0 : 0 ≤ p) (hp : p ≤ 2) {k : ℕ} (hk : 2 ≤ k) :
    k * (pos h (k + 1) ^ p - pos h k ^ p) ≤ (p + 4 / k) * pos h k ^ p := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hx : 0 < pos h k ^ p := Real.rpow_pos_of_pos (by unfold pos; positivity) _
  set s : ℝ := 1 / k with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have hy0 : 0 ≤ p * s := by positivity
  have hy1 : p * s ≤ 1 := by nlinarith
  have h1 : (1 + s) ^ p ≤ Real.exp (p * s) := by
    rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + s)]) hp0)
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := p * s)
    (by rwa [abs_of_nonneg hy0]))).2
  have h3 : (1 + s) ^ p - 1 ≤ p * s + 4 * s ^ 2 := by
    have : (p * s) ^ 2 ≤ 4 * s ^ 2 := by rw [mul_pow]; gcongr; nlinarith
    linarith
  rw [succ_rpow hh (by omega), ← hs]
  have hks : (k : ℝ) * s = 1 := by rw [hs]; field_simp
  calc (k : ℝ) * (pos h k ^ p * (1 + s) ^ p - pos h k ^ p)
      = k * pos h k ^ p * ((1 + s) ^ p - 1) := by ring
    _ ≤ k * pos h k ^ p * (p * s + 4 * s ^ 2) := by gcongr
    _ = (k * s) * (p + 4 * s) * pos h k ^ p := by ring
    _ = _ := by rw [hks, hs]; ring

/-- Increments of a convex power are nondecreasing. -/
theorem incr_mono {h p : ℝ} (hh : 0 < h) (hp : 1 ≤ p) (k : ℕ) :
    pos h (k + 1) ^ p - pos h k ^ p ≤ pos h (k + 2) ^ p - pos h (k + 1) ^ p := by
  have := (convexOn_rpow hp).2 (pos_nonneg hh k) (pos_nonneg hh (k + 2))
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * pos h k + 1 / 2 * pos h (k + 2) = pos h (k + 1) by
    unfold pos; push_cast; ring] at this
  linarith

/-- The vector whose ramp transform is a given sequence `w` with `w 0 = 0`. -/
noncomputable def ofW (h : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => (w 1 - w 0) / h
  | i + 1 => ((w (i + 2) - w (i + 1)) - (w (i + 1) - w i)) / h

/-- Cumulative mass. -/
theorem cum_ofW {h : ℝ} (hh : 0 < h) (w : ℕ → ℝ) (k : ℕ) :
    h * ∑ i ∈ range (k + 1), ofW h w i = w (k + 1) - w k := by
  induction k with
  | zero => simp [ofW]; field_simp
  | succ k ih => rw [sum_range_succ, mul_add, ih, ofW]; field_simp; ring

theorem wk_ofW {h : ℝ} (hh : 0 < h) {w : ℕ → ℝ} (hw : w 0 = 0) (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    wk h n (ofW h w) k = w k := by
  have step : ∀ k, k ≤ n → wk h n (ofW h w) (k + 1) =
      wk h n (ofW h w) k + h * ∑ i ∈ range (k + 1), ofW h w i := by
    intro k hk
    rw [wk, wk, pr, pr, mul_sum]
    have : ∑ i ∈ range (k + 1), h * ofW h w i =
        ∑ i ∈ sites n, if i ≤ k then h * ofW h w i else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext i; simp [sites]; omega
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [rk_of_le hh hi, rk_of_le hh (hi.trans k.le_succ)]; push_cast; ring
    · rw [rk_of_ge hh (by omega), rk_of_ge hh (by omega)]; ring
  induction k with
  | zero => rw [wk_zero hh, hw]
  | succ k ih => rw [step k (by omega), ih (by omega), cum_ofW hh]; ring

end WaveKinetic.Laws
end

section
/-! ## Barriers and the invariant polytope for the discrete fixed point. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame
open Finset (sum_add_distrib sum_nonneg single_le_sum)

noncomputable section

/-- Lower barrier. -/
def lb (ρ h : ℝ) (k : ℕ) : ℝ := pos h k ^ (2 - ρ)

/-- Correction term of the upper barrier. -/
def vb (ρ h : ℝ) (k : ℕ) : ℝ := pos h k ^ (3 - 3 * ρ)

/-- Upper barrier. -/
def ub (ρ B h : ℝ) (k : ℕ) : ℝ := lb ρ h k + B * vb ρ h k

/-- Total mass. -/
def Mb (ρ h : ℝ) (n : ℕ) : ℝ := (lb ρ h (n + 1) - lb ρ h n) / h

/-- Admissible parameters of one lattice. -/
structure Grid (ρ B r₀ h : ℝ) (n : ℕ) : Prop where
  adm : Adm ρ
  B_pos : 0 < B
  r_pos : 0 < r₀
  r_big : B ≤ r₀ ^ (2 * ρ - 1)
  h_pos : 0 < h
  h_small : 16 * beta ρ * h ≤ B * r₀ ^ (2 - 2 * ρ)
  len : r₀ ≤ pos h n

variable {ρ B r₀ h : ℝ} {n k : ℕ} {m : ℕ → ℝ}

theorem lb_eq {x : ℝ} (hx : 0 < x) (ρ : ℝ) : x ^ (2 - ρ) = x ^ (2 * ρ - 1) * x ^ (3 - 3 * ρ) := by
  rw [← Real.rpow_add hx]; ring_nf

theorem xv_eq {x : ℝ} (hx : 0 < x) (ρ : ℝ) :
    x * x ^ (3 - 3 * ρ) = x ^ (2 - 2 * ρ) * x ^ (2 - ρ) := by
  rw [← Real.rpow_add hx, show 2 - 2 * ρ + (2 - ρ) = 1 + (3 - 3 * ρ) by ring,
    Real.rpow_add hx, Real.rpow_one]

theorem Lop_lin (ρ : ℝ) (w b : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    Lop ρ (fun i => w i + c * b i) k = Lop ρ w k + c * Lop ρ b k := by
  unfold Lop; ring

theorem Lop_congr (ρ : ℝ) {w b : ℕ → ℝ} {k : ℕ} (h0 : w k = b k) (h1 : w (k + 1) = b (k + 1)) :
    Lop ρ w k = Lop ρ b k := by
  unfold Lop; rw [h0, h1]

/-- One Euler step preserves nonnegativity of a gap. -/
theorem gap_step {ε c : ℝ} {w : ℕ → ℝ} (hβ : 0 < beta ρ) (hε : 0 ≤ ε)
    (hεk : ε * (beta ρ * (k + (2 - ρ))) ≤ 1) (h0 : 0 ≤ w k) (h1 : 0 ≤ w (k + 1)) (hc : 0 ≤ c) :
    0 ≤ w k + ε * (Lop ρ w k + c) := by
  have e : w k + ε * (Lop ρ w k + c) =
      (1 - ε * (beta ρ * (k + (2 - ρ)))) * w k + ε * (beta ρ * k * w (k + 1) + c) := by
    unfold Lop; ring
  rw [e]
  have : 0 ≤ 1 - ε * (beta ρ * (k + (2 - ρ))) := by linarith
  positivity

namespace Grid

variable (G : Grid ρ B r₀ h n)
include G

theorem lb_nonneg (k : ℕ) : 0 ≤ lb ρ h k := Real.rpow_nonneg (pos_nonneg G.h_pos k) _

theorem vb_nonneg (k : ℕ) : 0 ≤ vb ρ h k := Real.rpow_nonneg (pos_nonneg G.h_pos k) _

theorem lb_zero : lb ρ h 0 = 0 := by
  rw [lb, pos, Nat.cast_zero, zero_mul, Real.zero_rpow (by linarith [G.adm.2])]

theorem lb_mono : Monotone (lb ρ h) := fun _ _ hij =>
  Real.rpow_le_rpow (pos_nonneg G.h_pos _) (pos_mono G.h_pos hij) (by linarith [G.adm.2])

theorem vb_mono : Monotone (vb ρ h) := fun _ _ hij =>
  Real.rpow_le_rpow (pos_nonneg G.h_pos _) (pos_mono G.h_pos hij) (by linarith [G.adm.2])

theorem h_Mb : h * Mb ρ h n = lb ρ h (n + 1) - lb ρ h n := mul_div_cancel₀ _ G.h_pos.ne'

theorem Mb_nonneg : 0 ≤ Mb ρ h n :=
  div_nonneg (sub_nonneg.mpr (G.lb_mono n.le_succ)) G.h_pos.le

theorem Lop_lb_nonneg (k : ℕ) : 0 ≤ Lop ρ (lb ρ h) k := by
  refine mul_nonneg (beta_pos G.adm).le ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [G.lb_zero]
  · exact sub_nonneg.mpr (incr_ge G.h_pos (by linarith [G.adm.2]) hk)

theorem one_le_beta : 1 ≤ beta ρ := by
  have := beta_mul G.adm
  have := beta_pos G.adm
  nlinarith [G.adm.2]

/-- At nodes beyond `r₀` the correction is dominated. -/
theorem corr_le (hk : r₀ ≤ pos h k) : B * vb ρ h k ≤ lb ρ h k := by
  have hx := G.r_pos.trans_le hk
  have : r₀ ^ (2 * ρ - 1) ≤ pos h k ^ (2 * ρ - 1) :=
    Real.rpow_le_rpow G.r_pos.le hk (by linarith [G.adm.1])
  rw [lb, lb_eq hx]
  exact mul_le_mul_of_nonneg_right (G.r_big.trans this) (G.vb_nonneg k)

theorem mesh (hk : r₀ ≤ pos h k) : 16 * beta ρ * lb ρ h k ≤ k * (B * vb ρ h k) := by
  have hx := G.r_pos.trans_le hk
  have h1 : r₀ ^ (2 - 2 * ρ) ≤ pos h k ^ (2 - 2 * ρ) :=
    Real.rpow_le_rpow G.r_pos.le hk (by linarith [G.adm.2])
  have h2 : 16 * beta ρ * h ≤ B * pos h k ^ (2 - 2 * ρ) :=
    G.h_small.trans (mul_le_mul_of_nonneg_left h1 G.B_pos.le)
  have h3 := mul_le_mul_of_nonneg_right h2 (G.lb_nonneg k)
  have h4 : h * (k * (B * vb ρ h k)) = B * pos h k ^ (2 - 2 * ρ) * lb ρ h k := by
    rw [lb, mul_assoc, ← xv_eq hx, vb, pos]; ring
  refine le_of_mul_le_mul_left ?_ G.h_pos
  rw [h4]; linarith

theorem two_le (hk : r₀ ≤ pos h k) : 2 ≤ k := by
  have hx := G.r_pos.trans_le hk
  have hl : 0 < lb ρ h k := Real.rpow_pos_of_pos hx _
  have h1 := (G.mesh hk).trans (mul_le_mul_of_nonneg_left (G.corr_le hk) k.cast_nonneg)
  have h2 : 16 * beta ρ ≤ k := le_of_mul_le_mul_right h1 hl
  have : (2 : ℝ) ≤ k := by linarith [G.one_le_beta]
  exact_mod_cast this

/-- The upper barrier is a supersolution. -/
theorem Lop_ub_le (hk : r₀ ≤ pos h k) : Lop ρ (ub ρ B h) k + B / 4 * vb ρ h k ≤ 0 := by
  have hk2 := G.two_le hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hβ := beta_pos G.adm
  have hB := G.B_pos
  obtain ⟨hρ1, hρ2⟩ := G.adm
  set e := beta ρ * (4 / k) with he
  have hl : Lop ρ (lb ρ h) k ≤ e * lb ρ h k := by
    have a1 := mul_le_mul_of_nonneg_left
      (incr_le G.h_pos (p := 2 - ρ) (by linarith) (by linarith) hk2) hβ.le
    unfold Lop lb
    rw [he]
    linear_combination a1
  have hv : Lop ρ (vb ρ h) k ≤ (e - 1) * vb ρ h k := by
    have a1 := mul_le_mul_of_nonneg_left
      (incr_le G.h_pos (p := 3 - 3 * ρ) (by linarith) (by linarith) hk2) hβ.le
    unfold Lop vb
    rw [he]
    linear_combination a1 - pos h k ^ (3 - 3 * ρ) * beta_mul G.adm
  have he0 : 0 ≤ e := by positivity
  have he1 : e * lb ρ h k ≤ B * vb ρ h k / 4 := by
    have : e * lb ρ h k = (16 * beta ρ * lb ρ h k) / k / 4 := by rw [he]; field_simp; ring
    rw [this]
    have := (div_le_iff₀ hk0).mpr ((G.mesh hk).trans_eq (mul_comm _ _))
    linarith
  have he2 := mul_le_mul_of_nonneg_left (G.corr_le hk) he0
  have hv' := mul_le_mul_of_nonneg_left hv hB.le
  rw [show ub ρ B h = fun i => lb ρ h i + B * vb ρ h i from rfl, Lop_lin]
  have := mul_pos hB (Real.rpow_pos_of_pos (G.r_pos.trans_le hk) (3 - 3 * ρ))
  unfold vb at *
  linarith

theorem Mb_le : pos h n * Mb ρ h n ≤ 4 * lb ρ h n := by
  have hk2 := G.two_le G.len
  have hk2' : (2 : ℝ) ≤ n := by exact_mod_cast hk2
  have := incr_le G.h_pos (p := 2 - ρ) (by linarith [G.adm.2]) (by linarith [G.adm.1]) hk2
  have h4 : 4 / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h5 := mul_le_mul_of_nonneg_right (show 2 - ρ + 4 / n ≤ 4 by linarith [G.adm.1])
    (G.lb_nonneg n)
  rw [pos, mul_assoc, G.h_Mb]
  exact this.trans h5

end Grid

/-- The invariant polytope. -/
structure InP (ρ B r₀ h : ℝ) (n : ℕ) (m : ℕ → ℝ) : Prop where
  nonneg : NonNeg n m
  total : mass n m = Mb ρ h n
  lower : ∀ k, k ≤ n → lb ρ h k ≤ wk h n m k
  upper : ∀ k, k ≤ n → r₀ ≤ pos h k → wk h n m k ≤ ub ρ B h k

namespace Grid

variable (G : Grid ρ B r₀ h n)
include G

theorem witness : InP ρ B r₀ h n (ofW h (lb ρ h)) := by
  have hw := fun k (hk : k ≤ n + 1) => wk_ofW G.h_pos G.lb_zero n hk
  refine ⟨fun i _ => ?_, ?_, fun k hk => (hw k (by omega)).ge, fun k hk _ => ?_⟩
  · rcases i with _ | i
    · exact div_nonneg (sub_nonneg.mpr (G.lb_mono zero_le_one)) G.h_pos.le
    · exact div_nonneg (sub_nonneg.mpr (incr_mono G.h_pos (by linarith [G.adm.2]) i)) G.h_pos.le
  · have := wk_succ_top G.h_pos n (ofW h (lb ρ h))
    rw [hw _ le_rfl, hw _ n.le_succ] at this
    exact mul_left_cancel₀ G.h_pos.ne' (by linarith [G.h_Mb])
  · rw [hw k (by omega)]
    exact le_add_of_nonneg_right (mul_nonneg G.B_pos.le (G.vb_nonneg k))

theorem top (hm : InP ρ B r₀ h n m) :
    wk h n m (n + 1) - wk h n m n = lb ρ h (n + 1) - lb ρ h n := by
  rw [wk_succ_top G.h_pos, hm.total, G.h_Mb]; ring

theorem lower' (hm : InP ρ B r₀ h n m) (hk : k ≤ n + 1) : lb ρ h k ≤ wk h n m k := by
  rcases Nat.lt_or_ge n k with h1 | h1
  · obtain rfl : k = n + 1 := by omega
    linarith [G.top hm, hm.lower n le_rfl]
  · exact hm.lower k h1

theorem upper' (hm : InP ρ B r₀ h n m) (hk : k ≤ n + 1) (hr : r₀ ≤ pos h k) :
    wk h n m k ≤ ub ρ B h k := by
  rcases Nat.lt_or_ge n k with h1 | h1
  · obtain rfl : k = n + 1 := by omega
    have := mul_le_mul_of_nonneg_left (G.vb_mono n.le_succ) G.B_pos.le
    have := hm.upper n le_rfl G.len
    unfold ub at *
    linarith [G.top hm]
  · exact hm.upper k h1 hr

/-- Growth bound at every radius beyond `r₀`. -/
theorem growth (hm : InP ρ B r₀ h n m) {q : ℝ} (hq : r₀ ≤ q) :
    W (lat h n m) q ≤ 8 * q ^ (2 - ρ) := by
  have hq0 := G.r_pos.trans_le hq
  have hp : 0 ≤ 2 - ρ := by linarith [G.adm.2]
  have hL : 0 < pos h n := G.r_pos.trans_le G.len
  rcases le_or_gt (pos h n) q with hLq | hLq
  · have h1 : W (lat h n m) q ≤ q * mass n m := by
      rw [W_lat hm.nonneg, mass, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_comm q]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith [pos_nonneg G.h_pos i]) hq0.le)
        (hm.nonneg i hi)
    rw [hm.total] at h1
    have h2 := G.Mb_le
    rw [lb, rpow_two_sub hL] at h2
    have h3 : Mb ρ h n ≤ 4 * pos h n ^ (1 - ρ) := le_of_mul_le_mul_left (by linarith) hL
    have h4 : pos h n ^ (1 - ρ) ≤ q ^ (1 - ρ) :=
      Real.rpow_le_rpow hL.le hLq (by linarith [G.adm.2])
    have h5 : 0 ≤ q ^ (1 - ρ) := by positivity
    rw [rpow_two_sub hq0]
    have := mul_le_mul_of_nonneg_left (show Mb ρ h n ≤ 8 * q ^ (1 - ρ) by linarith) hq0.le
    linarith
  · set k := ⌈q / h⌉₊
    have hk1 : q ≤ pos h k := (div_le_iff₀ G.h_pos).mp (Nat.le_ceil _)
    have hk2 : pos h k ≤ 2 * q := by
      have := Nat.ceil_lt_add_one (div_nonneg hq0.le G.h_pos.le)
      have := mul_lt_mul_of_pos_right this G.h_pos
      rw [add_mul, div_mul_cancel₀ _ G.h_pos.ne', one_mul] at this
      have : h ≤ r₀ := by
        have := G.h_small
        have e : r₀ ^ (2 * ρ - 1) * r₀ ^ (2 - 2 * ρ) = r₀ := by
          rw [← Real.rpow_add G.r_pos, show 2 * ρ - 1 + (2 - 2 * ρ) = 1 by ring, Real.rpow_one]
        have := mul_le_mul_of_nonneg_right G.r_big
          (Real.rpow_nonneg G.r_pos.le (2 - 2 * ρ))
        nlinarith [G.one_le_beta, G.h_pos]
      unfold pos; linarith
    have hkn : k ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ G.h_pos).mpr hLq.le)
    have hr := hq.trans hk1
    have h1 : W (lat h n m) q ≤ wk h n m k := by
      rw [← Wk_eq hm.nonneg]; exact W_mono (lat_radon G.h_pos n m) hk1
    have h2 : lb ρ h k ≤ (2 * q) ^ (2 - ρ) := Real.rpow_le_rpow (pos_nonneg G.h_pos k) hk2 hp
    have h3 : (2 : ℝ) ^ (2 - ρ) ≤ 2 ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [G.adm.1])
    rw [Real.mul_rpow zero_le_two hq0.le] at h2
    rw [Real.rpow_two] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hq0.le (2 - ρ))
    have h5 := hm.upper k hkn hr
    unfold ub at h5
    linarith [G.corr_le hr]

end Grid

end

end WaveKinetic.Laws
end

section
/-! ## The invariant Euler step on one lattice. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame

noncomputable section

variable {ρ B r₀ h ε : ℝ} {n : ℕ} {m : ℕ → ℝ}

/-- Drift of the discrete profile equation. -/
def vel (ρ h : ℝ) (n : ℕ) (m : ℕ → ℝ) (i : ℕ) : ℝ := Tr ρ (Mb ρ h n) n m i + Q h n m i

/-- One Euler step. -/
def stp (ρ h ε : ℝ) (n : ℕ) (m : ℕ → ℝ) (i : ℕ) : ℝ := m i + ε * vel ρ h n m i

/-- Lipschitz-type rate of the drift. -/
def srate (ρ h : ℝ) (n : ℕ) : ℝ := 3 / h * Mb ρ h n ^ 2 + beta ρ * (n + 2)

theorem wk_stp (hh : 0 < h) {k : ℕ} (hk : k ≤ n) :
    wk h n (stp ρ h ε n m) k = wk h n m k + ε * (Lop ρ (wk h n m) k + QL h n m (pos h k)) := by
  rw [← wk_Tr hh ρ (Mb ρ h n) hk]
  unfold stp vel
  rw [wk, pr_add, pr_smul, pr_add]; rfl

namespace Grid

variable (G : Grid ρ B r₀ h n)
include G

theorem srate_pos : 0 < srate ρ h n := by
  have := G.h_pos; have := beta_pos G.adm; unfold srate; positivity

theorem step_mem (hε : 0 < ε) (hεr : ε * srate ρ h n ≤ 1)
    (hD : ∀ k, k ≤ n → r₀ ≤ pos h k → QL h n m (pos h k) ≤ B / 4 * vb ρ h k)
    (hm : InP ρ B r₀ h n m) : InP ρ B r₀ h n (stp ρ h ε n m) := by
  have hh := G.h_pos
  have hβ := beta_pos G.adm
  have hM := G.Mb_nonneg
  have hloss : 0 ≤ 3 / h * Mb ρ h n ^ 2 := by positivity
  have hεk : ∀ k, k ≤ n → ε * (beta ρ * (k + (2 - ρ))) ≤ 1 := fun k hk => by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) hεr
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left (show (k : ℝ) + (2 - ρ) ≤ n + 2 by linarith [G.adm.1]) hβ.le
    unfold srate; linarith
  refine ⟨fun i hi => ?_, ?_, fun k hk => ?_, fun k hk hr => ?_⟩
  · have h1 := Tr_ge G.adm hM hm.nonneg (mem_sites.mp hi)
    have h2 := Q_ge hh hm.nonneg hi
    rw [hm.total] at h2
    have hmi := hm.nonneg i hi
    have h3 : -(srate ρ h n) * m i ≤ vel ρ h n m i := by
      have := mul_nonneg hβ.le hmi
      unfold srate vel; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hε.le
    have h5 := mul_le_mul_of_nonneg_right hεr hmi
    unfold stp; linarith
  · have : mass n (stp ρ h ε n m) = mass n m + ε * (mass n (Tr ρ (Mb ρ h n) n m) + mass n (Q h n m)) := by
      simp only [mass, stp, vel, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [this, mass_Tr, mass_Q hh, hm.total]; ring
  · have := gap_step (w := fun i => wk h n m i + (-1) * lb ρ h i) hβ hε.le (hεk k hk)
      (by linarith [hm.lower k hk]) (by linarith [G.lower' hm (Nat.succ_le_succ hk)])
      (add_nonneg (G.Lop_lb_nonneg k) (QL_nonneg hh hm.nonneg (pos h k)))
    rw [Lop_lin] at this
    rw [wk_stp hh hk]; linarith
  · have := gap_step (w := fun i => ub ρ B h i + (-1) * wk h n m i) hβ hε.le (hεk k hk)
      (by linarith [hm.upper k hk hr])
      (by linarith [G.upper' hm (Nat.succ_le_succ hk) (hr.trans (pos_mono hh k.le_succ))])
      (neg_nonneg.mpr (show Lop ρ (ub ρ B h) k + QL h n m (pos h k) ≤ 0 by
        linarith [G.Lop_ub_le hr, hD k hk hr]))
    rw [Lop_lin] at this
    rw [wk_stp hh hk]; linarith

theorem norm (hr₀ : 1 ≤ r₀) (hm : InP ρ B r₀ h n m) :
    NormLE ρ (lat h n m) (8 * r₀ ^ (2 - ρ)) := by
  intro r hr
  have hp : 0 ≤ 2 - ρ := by linarith [G.adm.2]
  have h1 : 1 ≤ r ^ (2 - ρ) := Real.one_le_rpow hr hp
  have h2 : 1 ≤ r₀ ^ (2 - ρ) := Real.one_le_rpow hr₀ hp
  rcases le_total r₀ r with h3 | h3
  · have := G.growth hm h3
    nlinarith
  · have := (W_mono (lat_radon G.h_pos n m) h3).trans (G.growth hm le_rfl)
    nlinarith

theorem sol (hr₀ : 1 ≤ r₀) (hm : InP ρ B r₀ h n m) (hv : ∀ i ≤ n, vel ρ h n m i = 0) :
    FixedSol ρ B r₀ (8 * r₀ ^ (2 - ρ)) h n m := by
  refine ⟨G.h_pos, hm.nonneg, G.norm hr₀ hm, fun k hk => ?_, fun k hk hr => ?_, fun k hk => ?_⟩
  · rw [Wk_eq hm.nonneg]; exact hm.lower k hk
  · rw [Wk_eq hm.nonneg]; exact hm.upper k hk hr
  · have h0 : pr n (rk h k) (fun i => Tr ρ (Mb ρ h n) n m i + Q h n m i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [show Tr ρ (Mb ρ h n) n m i + Q h n m i = 0 from hv i (mem_sites.mp hi)]
    rw [pr_add, ← wk, wk_Tr G.h_pos ρ _ hk.le] at h0
    rw [Wk_eq hm.nonneg, Wk_eq hm.nonneg]
    change Lop ρ (wk h n m) k + QL h n m (pos h k) = 0 at h0
    unfold Lop at h0
    linarith

end Grid

end

end WaveKinetic.Laws
end

end
