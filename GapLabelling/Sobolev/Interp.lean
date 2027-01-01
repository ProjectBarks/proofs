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

public import GapLabelling.Sobolev.Grid

@[expose] public section

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace GapLabelling.Sobolev

open GapLabelling.Oper GapLabelling.Shared MeasureTheory Set Filter Topology ContinuousLinearMap Prof Finset
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Summation by parts along the grid -/

/-- An additive functional on bounded functions. -/
structure AddF {E : Type} [AddCommGroup E] (Φ : Bf → E) : Prop where
  zero : Φ (Bf.const 0) = 0
  sub : ∀ a b, Φ (a - b) = Φ a - Φ b

theorem sum_tt_d {E : Type} [AddCommGroup E] [Module ℂ E] {Φ : Bf → E} (hΦ : AddF Φ) (N : ℕ)
    (c : ℕ → ℂ) :
    ∑ i ∈ range (N + 1), c i • Φ (tt N i).d =
      ∑ i ∈ range N, (c (i + 1) - c i) • Φ (rp N i).d := by
  have e : ∀ i, Φ (tt N i).d = Φ (stp N i).d - Φ (stp N (i + 1)).d := fun i => by
    rw [show (tt N i).d = (stp N i).d - (stp N (i + 1)).d from Bf.ext fun x => tt_d N i x, hΦ.sub]
  have z : Φ (const 0).d = 0 := hΦ.zero
  have z' : Φ (const 1).d = 0 := hΦ.zero
  simp only [e, smul_sub, sub_smul, sum_sub_distrib]
  rw [sum_range_succ' (fun i => c i • Φ (stp N i).d),
    sum_range_succ (fun i => c i • Φ (stp N (i + 1)).d), stp_zero, stp_last, z, z']
  simp only [smul_zero, add_zero]
  congr 1 <;> exact sum_congr rfl fun i hi => by rw [stp_succ (Finset.mem_range.1 hi)]

theorem addF_tp (b : Bf) : AddF fun a => tp a b :=
  ⟨H1.tp_zero_left b, fun _ _ => tp_sub_left _ _ _⟩

/-! ### Elementary inequalities -/

theorem sq_add_le' (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem sq_chain (a b c : ℂ) : ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  simpa using sq_add_le' (a - b) (b - c)

theorem sq_sub_le' (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa [sub_eq_add_neg] using sq_add_le' a (-b)

/-- The box adjacent to node `k`. -/
def cl (N k : ℕ) : ℕ := min k (N - 1)

theorem cl_of_lt {N k : ℕ} (h : k < N) : cl N k = k := min_eq_left (by omega)
theorem cl_self (N : ℕ) : cl N N = N - 1 := min_eq_right (by omega)

section
variable {N : ℕ} [NeZero N]

theorem N_pos' : 0 < N := NeZero.pos N
theorem N_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)

theorem cl_lt (k : ℕ) : cl N k < N := by have := N_pos' (N := N); unfold cl; omega

theorem sum_cl_le (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) :
    ∑ k ∈ range (N + 1), e (cl N k) ≤ 2 * ∑ i ∈ range N, e i := by
  rw [sum_range_succ, sum_congr rfl fun i hi => by rw [cl_of_lt (Finset.mem_range.1 hi)], two_mul]
  exact add_le_add le_rfl (single_le_sum (fun i _ => he i) (Finset.mem_range.2 (cl_lt N)))

theorem sum_shift_le (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (a : ℕ) (ha : a ≤ 1) :
    ∑ i ∈ range N, e (i + a) ≤ ∑ i ∈ range (N + 1), e i := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl
  · rw [sum_range_succ]; simpa using he N
  · rw [sum_range_succ']; simpa using he 0

/-! ### Averages and steps in the first variable -/

theorem pr_rp (i : ℕ) (b : Bf) (u : L2s) : pr (rp N i).d b u = N * pr (box N i) b u := by
  change pr ((box N i).smul N) b u = _
  rw [pr_smul_left]; simp

/-- Average to the left of node `k`. -/
def lo (N : ℕ) (u p : L2s) (k : ℕ) (b : Bf) : ℂ :=
  if k = 0 then t0 u p b else N * pr (box N (k - 1)) b u

/-- Average to the right of node `k`. -/
def hi (N : ℕ) (u p : L2s) (k : ℕ) (b : Bf) : ℂ :=
  if k < N then N * pr (box N k) b u else t1 u p b

theorem hi_sub_lo {u p : L2s} (h : Dx u p) {k : ℕ} (hk : k ≤ N) (b : Bf) :
    hi N u p k b - lo N u p k b = pr (tt N k).v b p := by
  have := h.parts (tt N k) b
  rw [tt_v_zero hk, tt_v_one hk, show (tt N k).d = (stp N k).d - (stp N (k + 1)).d from
    Bf.ext fun x => tt_d N k x, pr_sub_left] at this
  have e1 : lo N u p k b = pr (stp N k).d b u + ((if k = 0 then 1 else 0 : ℝ) : ℂ) * t0 u p b := by
    rcases k with _ | k
    · change _ = pr (Bf.const 0) b u + _; simp [lo, pr_zero_left]
    · rw [stp_succ hk, pr_rp]; simp [lo]
  have e2 : hi N u p k b =
      pr (stp N (k + 1)).d b u + ((if k = N then 1 else 0 : ℝ) : ℂ) * t1 u p b := by
    rcases hk.eq_or_lt with rfl | hk
    · rw [stp_last]; change _ = pr (Bf.const 0) b u + _; simp [hi, pr_zero_left]
    · rw [stp_succ hk, pr_rp]; simp [hi, hk, hk.ne]
  rw [e1, e2]; linear_combination -this

/-- The value at node `k` along the first variable. -/
def xv (N : ℕ) (u p : L2s) (k : ℕ) (b : Bf) : ℂ := if k = 0 then t0 u p b else hi N u p k b

theorem xv_of_mem (u p : L2s) {k : ℕ} (h0 : 0 < k) (hk : k < N) (b : Bf) :
    xv N u p k b = N * pr (box N k) b u := by simp [xv, hi, h0.ne', hk]

/-- The squared jump across node `k` in row `j`. -/
def sx (N : ℕ) (p : L2s) (k j : ℕ) : ℝ := ‖(N : ℂ) * pr (tt N k).v (box N j) p‖ ^ 2

theorem sx_nonneg (p : L2s) (k j : ℕ) : 0 ≤ sx N p k j := sq_nonneg _

theorem xv_sub_le {u p : L2s} (h : Dx u p) {i a : ℕ} (hi' : i < N) (ha : a ≤ 1) (j : ℕ) :
    ‖(N : ℂ) * xv N u p (i + a) (box N j) - N * (N * pr (box N i) (box N j) u)‖ ^ 2 ≤
      sx N p (i + a) j := by
  have e := hi_sub_lo (N := N) h (k := i + a) (by omega) (box N j)
  rw [sx, ← mul_sub, ← e]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl
  · simp only [add_zero, hi, hi', ite_true]
    by_cases h0 : i = 0
    · subst h0; simp [xv, lo, norm_sub_rev]
    · simp [xv, hi, h0, hi']; exact sq_nonneg (_ : ℝ)
  · have : xv N u p (i + 1) (box N j) = hi N u p (i + 1) (box N j) := by simp [xv]
    rw [this]; simp [lo]

theorem sum_sx_le (p : L2s) : ∑ k ∈ range (N + 1), ∑ j ∈ range N, sx N p k j ≤ ‖p‖ ^ 2 := by
  have := bessel_le _ _ (by positivity) ((fam_tt (N := N)).gram (fam_box (N := N))) p
  rw [sum_product] at this
  have hN := N_pos (N := N)
  simp only [sx, norm_mul, Complex.norm_natCast, mul_pow, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  field_simp

/-! ### The interpolant in the first variable -/

/-- The derivative of the interpolant. -/
def gx (N : ℕ) (n : ℕ → ℕ → ℂ) : L2s :=
  ∑ x ∈ range N ×ˢ range (N + 1), (n (x.1 + 1) x.2 - n x.1 x.2) • tp (rp N x.1).d (tt N x.2).v

/-- Box averages. -/
def av (N : ℕ) (u : L2s) (i j : ℕ) : ℂ := N * (N * pr (box N i) (box N j) u)

theorem av_swp (u : L2s) (i j : ℕ) : av N (swp u) i j = av N u j i := by rw [av, av, pr_swp]

/-- Discrepancy between the nodes around a box and its average. -/
def lc (N : ℕ) (u : L2s) (n : ℕ → ℕ → ℂ) (i j : ℕ) : ℝ :=
  ‖n i j - av N u i j‖ ^ 2 + ‖n (i + 1) j - av N u i j‖ ^ 2 +
    ‖n i (j + 1) - av N u i j‖ ^ 2 + ‖n (i + 1) (j + 1) - av N u i j‖ ^ 2

theorem lc_nonneg (u : L2s) (n : ℕ → ℕ → ℂ) (i j : ℕ) : 0 ≤ lc N u n i j := by
  unfold lc; positivity

theorem err_le_lc (u : L2s) (n : ℕ → ℕ → ℂ) (i j : ℕ) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    ‖n (i + a) (j + b) - av N u i j‖ ^ 2 ≤ lc N u n i j := by
  unfold lc
  have h1 := sq_nonneg ‖n i j - av N u i j‖
  have h2 := sq_nonneg ‖n (i + 1) j - av N u i j‖
  have h3 := sq_nonneg ‖n i (j + 1) - av N u i j‖
  have h4 := sq_nonneg ‖n (i + 1) (j + 1) - av N u i j‖
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;> try simp only [add_zero]
  all_goals linarith

/-- Total discrepancy. -/
def Qd (N : ℕ) (u : L2s) (n : ℕ → ℕ → ℂ) : ℝ := ∑ i ∈ range N, ∑ j ∈ range N, lc N u n i j

theorem Qd_nonneg (u : L2s) (n : ℕ → ℕ → ℂ) : 0 ≤ Qd N u n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => lc_nonneg _ _ _ _

theorem Qd_swp (u : L2s) (n : ℕ → ℕ → ℂ) : Qd N (swp u) (fun i j => n j i) = Qd N u n := by
  unfold Qd; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [lc, av_swp]; ring

theorem cl_add (k : ℕ) (hk : k ≤ N) : ∃ a ≤ 1, k = cl N k + a :=
  ⟨k - cl N k, by unfold cl; omega, by unfold cl; omega⟩

theorem norm_gx_le (u : L2s) (n : ℕ → ℕ → ℂ) : ‖gx N n‖ ^ 2 ≤ 8 * Qd N u n := by
  have := gram_le _ _ ((fam_rp (N := N)).gram (fam_tt (N := N))) fun x => n (x.1 + 1) x.2 - n x.1 x.2
  have hN := N_pos (N := N)
  rw [show (N : ℝ) * 1 * (1 * (1 / N)) = 1 by field_simp, one_mul] at this
  refine this.trans ?_
  rw [sum_product]
  rw [Qd, mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sum_cl_le (N := N) _ (lc_nonneg u n i))
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨b, hb, e⟩ := cl_add (N := N) j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have h1 := err_le_lc (N := N) u n i (cl N j) (le_refl 1) hb
  have h2 := err_le_lc (N := N) u n i (cl N j) (Nat.zero_le 1) hb
  rw [← e] at h1 h2
  rw [add_zero] at h2
  have h3 := sq_chain (n (i + 1) j) (av N u i (cl N j)) (n i j)
  rw [norm_sub_rev (av N u i (cl N j))] at h3
  linarith

/-! ### Convergence on rectangles -/

theorem pr_pre_left {k : ℕ} (hk : k ≤ N) (b : Bf) (u : L2s) :
    pr (pre N k) b u = ∑ i ∈ range k, pr (box N i) b u := by
  have : tp (pre N k) b = ∑ i ∈ range k, tp (box N i) b := L2s_ext fun c d => by
    rw [map_sum]; simp only [pr_tp]
    rw [Bf.I_mul_comm c, I_pre_mul hk, Complex.ofReal_mul, Complex.ofReal_sum, sum_mul]
    exact sum_congr rfl fun i _ => by rw [Bf.I_mul_comm c]; push_cast; rfl
  simp only [pr_def, this, sum_inner]

theorem pr_pre_right {k : ℕ} (hk : k ≤ N) (a : Bf) (u : L2s) :
    pr a (pre N k) u = ∑ i ∈ range k, pr a (box N i) u := by
  rw [← pr_swp, pr_pre_left hk]; simp only [pr_swp]

/-- The slice at node `k`. -/
def sl (N : ℕ) (u p : L2s) (k : ℕ) (b : Bf) : ℂ := t0 u p b + pr (pre N k) b p

theorem norm_pr_sq_le {a b : Bf} (ha : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a x ∧ a x ≤ 1)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ b x ∧ b x ≤ 1) (haI : a.I ≤ 1 / N) (p : L2s) :
    ‖pr a b p‖ ^ 2 ≤ ‖p‖ ^ 2 / N := by
  have key : ∀ a : Bf, (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a x ∧ a x ≤ 1) → 0 ≤ (a * a).I ∧ (a * a).I ≤ a.I :=
    fun a ha => ⟨Bf.I_nonneg fun x _ => mul_self_nonneg _, Bf.I_mono fun x hx =>
      mul_le_of_le_one_left (ha x hx).1 (ha x hx).2⟩
  have hb1 : b.I ≤ 1 := (Bf.I_mono (b := o1) fun x hx => (hb x hx).2).trans_eq (Bf.I_const 1)
  have h1 : ‖tp a b‖ ^ 2 ≤ 1 / N := by
    rw [norm_tp_sq]
    exact (mul_le_of_le_one_right (key a ha).1 ((key b hb).2.trans hb1)).trans
      ((key a ha).2.trans haI)
  calc ‖pr a b p‖ ^ 2 ≤ (‖tp a b‖ * ‖p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_pr_le _ _ _) 2
    _ ≤ 1 / N * ‖p‖ ^ 2 := by rw [mul_pow]; gcongr
    _ = _ := by ring

theorem pre_mem (k : ℕ) (x : ℝ) : 0 ≤ pre N k x ∧ pre N k x ≤ 1 := by
  rw [pre_apply]; split_ifs <;> simp

/-- Weight comparing the average over box `i` with the slice at its left end. -/
def cw (N i : ℕ) : Bf := box N i * (o1 - (rp N i).v)

theorem cw_apply {i : ℕ} (hi' : i < N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cw N i x = 1 - pre N i x - (rp N i).v x := by
  simp only [cw, Bf.mul_apply, Bf.sub_apply, Bf.const_apply, box_apply, pre_apply,
    not_le.2 hi', false_or]
  split_ifs with h1 h2 h2
  · linarith [h1.1]
  · ring
  · rw [rp_v_of_le h2.le]; ring
  · rw [rp_v_of_ge hi' (by by_contra h; exact h1 ⟨not_lt.1 h2, not_le.1 h⟩)]; ring

theorem cw_mem {i : ℕ} (hi' : i < N) (x : ℝ) : 0 ≤ cw N i x ∧ cw N i x ≤ 1 := by
  have := rp_v_mem hi' x
  simp only [cw, Bf.mul_apply, Bf.sub_apply, Bf.const_apply, box_apply]
  split_ifs <;> constructor <;> linarith

theorem I_cw_le {i : ℕ} (hi' : i < N) : (cw N i).I ≤ 1 / N := by
  rw [← I_box hi']
  exact Bf.I_mono fun x _ => mul_le_of_le_one_right (box_nonneg _ _ _)
    (by simp only [Bf.sub_apply, Bf.const_apply]; linarith [(rp_v_mem hi' x).1])

theorem t1_eq (u p : L2s) (b : Bf) : t1 u p b = t0 u p b + pr o1 b p := by
  rw [t1, t0, pr_congr_left (a := rlin.v) (a' := o1 - lin.v) b fun x _ => by simp [rlin_v],
    pr_sub_left]; ring

theorem col_sub_sl {u p : L2s} (h : Dx u p) {k : ℕ} (hk : k ≤ N) (l : ℕ) :
    ‖N * pr (box N (cl N k)) (pre N l) u - sl N u p k (pre N l)‖ ^ 2 ≤ ‖p‖ ^ 2 / N := by
  rcases hk.eq_or_lt with h' | h'
  · subst h'
    have e := hi_sub_lo (N := k) h le_rfl (pre k l)
    have : sl k u p k (pre k l) = t1 u p (pre k l) := by
      rw [sl, t1_eq, show pre k k = o1 by simp [pre]]
    rw [this, cl_self]
    have e' : hi k u p k (pre k l) - lo k u p k (pre k l) =
        t1 u p (pre k l) - k * pr (box k (k - 1)) (pre k l) u := by
      simp [hi, lo, NeZero.ne k]
    rw [norm_sub_rev, ← e', e]
    exact norm_pr_sq_le (fun x _ => tt_v_mem le_rfl x) (fun x _ => pre_mem l x) (I_tt_le le_rfl) p
  · have e := h.parts (rp N k) (pre N l)
    rw [pr_rp, rp_v_of_ge h' (pt_le_one h'), rp_v_of_le (pt_nonneg k), t1_eq] at e
    have e2 : (N : ℂ) * pr (box N k) (pre N l) u - sl N u p k (pre N l) =
      pr (cw N k) (pre N l) p := by
        rw [pr_congr_left (a := cw N k) (a' := o1 - pre N k - (rp N k).v) _ (fun x hx => by
          rw [cw_apply h' hx]; rfl), pr_sub_left, pr_sub_left, sl]
        push_cast at e; linear_combination e
    rw [cl_of_lt h', e2]
    exact norm_pr_sq_le (fun x _ => cw_mem h' x) (fun x _ => pre_mem l x) (I_cw_le h') p

/-- Line average of the nodes. -/
def lam (N : ℕ) (n : ℕ → ℕ → ℂ) (k l : ℕ) : ℂ :=
  ∑ m ∈ range l, (n k m + n k (m + 1)) / (2 * N)

theorem pr_gx (n : ℕ → ℕ → ℂ) {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    pr (pre N k) (pre N l) (gx N n) = lam N n k l - lam N n 0 l := by
  rw [lam, lam, ← sum_range_sub (fun i => ∑ m ∈ range l, (n i m + n i (m + 1)) / (2 * N)), gx,
    map_sum, sum_product]
  have : ∀ i ∈ range N, ∑ j ∈ range (N + 1), pr (pre N k) (pre N l)
      ((n (i + 1) j - n i j) • tp (rp N i).d (tt N j).v) =
      if i < k then ∑ m ∈ range l, (n (i + 1) m + n (i + 1) (m + 1)) / (2 * N) -
        ∑ m ∈ range l, (n i m + n i (m + 1)) / (2 * N) else 0 := fun i hi => by
    have e : (pre N k * (rp N i).d).I = if i < k then 1 else 0 := by
      rw [show pre N k * (rp N i).d = (pre N k * box N i).smul N from Bf.ext fun x => by
        simp only [Bf.mul_apply, Bf.smul_apply, rp_d]; ring, Bf.I_smul,
        I_pre_box hk (Finset.mem_range.1 hi)]
      split_ifs <;> simp [NeZero.ne N]
    simp only [map_smul, pr_tp, e, smul_eq_mul]
    split_ifs
    · simp only [one_mul]
      rw [sum_pre_tt hl, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    · simp
  rw [sum_congr rfl this, ← sum_filter]
  congr 1; ext i; simp only [mem_filter, Finset.mem_range]; omega

theorem lam_sub_col (u : L2s) (n : ℕ → ℕ → ℂ) {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    ‖lam N n k l - N * pr (box N (cl N k)) (pre N l) u‖ ^ 2 ≤ Qd N u n / N := by
  obtain ⟨a, ha, e⟩ := cl_add (N := N) k hk
  have hN := N_pos (N := N)
  have hN' := N_ne (N := N)
  set i := cl N k
  set d : ℕ → ℂ := fun m => ((n k m - av N u i m) + (n k (m + 1) - av N u i m)) / 2
  have e1 : lam N n k l - N * pr (box N i) (pre N l) u = (∑ m ∈ range l, d m) / N := by
    rw [lam, pr_pre_right hl, mul_sum, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun m _ => by simp only [d, av]; field_simp; ring
  have e2 : ∀ m, ‖d m‖ ^ 2 ≤ lc N u n i m := fun m => by
    have h1 := err_le_lc (N := N) u n i m ha (Nat.zero_le 1)
    have h2 := err_le_lc (N := N) u n i m ha (le_refl 1)
    rw [← e] at h1 h2
    rw [add_zero] at h1
    have h3 := sq_add_le' (n k m - av N u i m) (n k (m + 1) - av N u i m)
    simp only [d, norm_div, Complex.norm_ofNat]
    rw [div_pow]; linarith
  rw [e1, norm_div, Complex.norm_natCast, div_pow, div_le_div_iff₀ (by positivity) hN]
  have h4 : ‖∑ m ∈ range l, d m‖ ^ 2 ≤ N * Qd N u n := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [card_range]
    refine mul_le_mul (Nat.cast_le.2 hl) ?_ (by positivity) hN.le
    refine (sum_le_sum fun m _ => e2 m).trans (le_trans ?_
      (single_le_sum (f := fun i => ∑ j ∈ range N, lc N u n i j)
        (fun i _ => sum_nonneg fun _ _ => lc_nonneg _ _ _ _) (Finset.mem_range.2 (cl_lt k))))
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hl) fun _ _ _ => lc_nonneg _ _ _ _
  nlinarith

theorem lam_sub_sl {u p : L2s} (h : Dx u p) (n : ℕ → ℕ → ℂ) {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    ‖lam N n k l - sl N u p k (pre N l)‖ ^ 2 ≤ 2 * (Qd N u n + ‖p‖ ^ 2) / N := by
  have h1 := lam_sub_col u n hk hl
  have h2 := col_sub_sl h hk l
  refine (sq_chain _ _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
    (mul_le_mul_of_nonneg_left h2 zero_le_two)).trans_eq (by ring))

theorem gx_sub_le {u p : L2s} (h : Dx u p) (n : ℕ → ℕ → ℂ) {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    ‖pr (pre N k) (pre N l) (gx N n - p)‖ ^ 2 ≤ 8 * (Qd N u n + ‖p‖ ^ 2) / N := by
  rw [map_sub, pr_gx n hk hl, show lam N n k l - lam N n 0 l - pr (pre N k) (pre N l) p =
    (lam N n k l - sl N u p k (pre N l)) - (lam N n 0 l - sl N u p 0 (pre N l)) by
      rw [sl, sl, pr_pre_left (Nat.zero_le N)]; simp; ring]
  refine (sq_sub_le' _ _).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (lam_sub_sl h n hk hl) zero_le_two)
    (mul_le_mul_of_nonneg_left (lam_sub_sl h n (Nat.zero_le N) hl) zero_le_two)).trans_eq
    (by ring))

end

end
end GapLabelling.Sobolev
end
