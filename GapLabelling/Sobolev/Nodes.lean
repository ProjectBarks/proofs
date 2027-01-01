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

public import GapLabelling.Sobolev.Interp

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

/-! ### The interpolant -/

/-- The piecewise bilinear interpolant of the node values `n`. -/
def itp (N : ℕ) (n : ℕ → ℕ → ℂ) : H1 :=
  ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), n i j • H1.ten (tt N i) (tt N j)

theorem p_itp (N : ℕ) (n : ℕ → ℕ → ℂ) : (itp N n).p = gx N n := by
  rw [itp, gx, sum_product_right, map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_sum, map_smul, H1.p_ten]
  exact sum_tt_d (addF_tp (tt N j).v) N fun i => n i j

theorem itp_flip (N : ℕ) (n : ℕ → ℕ → ℂ) : (itp N n).q = swp (gx N fun i j => n j i) := by
  rw [itp, gx, sum_product_right]
  simp only [map_sum, map_smul, H1.q_ten]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [swp_tp]
  exact sum_tt_d (Φ := fun a => tp (tt N i).v a)
    ⟨H1.tp_zero_right _, fun _ _ => tp_sub_right _ _ _⟩ N (n i)

/-- The index of the end `e`. -/
def ix (N : ℕ) (e : Bool) : ℕ := if e then N else 0

/-- Node values along side `s`. -/
def sd (N : ℕ) (n : ℕ → ℕ → ℂ) (s : Fin 4) (k : ℕ) : ℂ :=
  if vert s then n (ix N (high s)) k else n k (ix N (high s))

/-- The corner with coordinates `(a, b)`. -/
def cor (a b : Bool) : Fin 4 := if a then (if b then 2 else 1) else (if b then 3 else 0)

theorem bx_cor (a b : Bool) : bx (cor a b) = a := by cases a <;> cases b <;> rfl
theorem by_cor (a b : Bool) : by' (cor a b) = b := by cases a <;> cases b <;> rfl
theorem cor_b (c : Fin 4) : cor (bx c) (by' c) = c := by
  rcases fin4 c with rfl | rfl | rfl | rfl <;> rfl

/-- The corner at end `e` of side `s`. -/
def scor (s : Fin 4) (e : Bool) : Fin 4 := if e then sideHi s else sideLo s

theorem scor_eq (s : Fin 4) (e : Bool) :
    scor s e = if vert s then cor (high s) e else cor e (high s) := by
  rcases fin4 s with rfl | rfl | rfl | rfl <;> cases e <;> rfl

section
variable {N : ℕ} [NeZero N]

theorem ix_le (e : Bool) : ix N e ≤ N := by unfold ix; split_ifs <;> simp

theorem ev_tt (e : Bool) {i : ℕ} (hi' : i ≤ N) : ev e (tt N i) = if i = ix N e then 1 else 0 := by
  cases e
  · exact tt_v_zero hi'
  · exact tt_v_one hi'

theorem wdg_itp (g : H1) (n : ℕ → ℕ → ℂ) :
    wdg g.p g.q (itp N n) = ∑ s, sgn s *
      ∑ k ∈ range (N + 1), conj (sd N n s k) * g.tr s (tt N k).d := by
  simp only [itp, wdg_sum_right, wdg_smul_right, stokes, mul_sum]
  rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have key : ∀ (e : Bool) (F : ℕ → ℂ), ∑ i ∈ range (N + 1),
      F i * ((ev e (tt N i) : ℝ) : ℂ) = F (ix N e) := fun e F => by
    rw [sum_congr rfl fun i hi => by rw [ev_tt e (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]]
    simp [apply_ite, Nat.lt_succ_iff.2 (ix_le (N := N) e)]
  unfold sd wt along across
  split_ifs
  · refine sum_congr rfl fun j _ => ?_
    rw [← key (high s) fun i => sgn s * (conj (n i j) * g.tr s (tt N j).d)]
    exact sum_congr rfl fun i _ => by ring
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← key (high s) fun j => sgn s * (conj (n i j) * g.tr s (tt N i).d)]
    exact sum_congr rfl fun j _ => by ring

/-! ### Node values -/

/-- Values along the first variable. -/
def X (N : ℕ) (f : H1) (k j : ℕ) : ℂ := N * xv N f.u f.p k (box N j)
/-- Values along the second variable. -/
def Y (N : ℕ) (f : H1) (i l : ℕ) : ℂ := N * xv N (swp f.u) (swp f.q) l (box N i)

/-- Node values with prescribed corners `γ`. -/
def nd (N : ℕ) (f : H1) (γ : Fin 4 → ℂ) (k l : ℕ) : ℂ :=
  if k = 0 ∨ k = N then (if l = 0 ∨ l = N then γ (cor (k = N) (l = N)) else X N f k l)
  else if l = 0 ∨ l = N then Y N f k l else av N f.u k l

/-- The average over the box at corner `c`. -/
def cav (N : ℕ) (f : H1) (c : Fin 4) : ℂ := av N f.u (cl N (ix N (bx c))) (cl N (ix N (by' c)))

/-- The trace average at end `e` of side `s`. -/
def ctr (N : ℕ) (f : H1) (s : Fin 4) (e : Bool) : ℂ := N * f.tr s (box N (cl N (ix N e)))

theorem tr_eq_xv (f : H1) (s : Fin 4) (b : Bf) :
    f.tr s b = xv N (H1.su s f) (H1.sp s f) (ix N (high s)) b := by
  have := NeZero.ne N
  unfold H1.tr tx xv ix hi
  cases high s <;> simp [this]

theorem tr_vert (f : H1) {s : Fin 4} (hs : vert s) (j : ℕ) :
    N * f.tr s (box N j) = X N f (ix N (high s)) j := by
  rw [tr_eq_xv (N := N)]; simp [X, H1.su, H1.sp, hs]

theorem tr_hor (f : H1) {s : Fin 4} (hs : ¬ vert s) (i : ℕ) :
    N * f.tr s (box N i) = Y N f i (ix N (high s)) := by
  rw [tr_eq_xv (N := N)]; simp [Y, H1.su, H1.sp, hs]

theorem ix_edge (e : Bool) : ix N e = 0 ∨ ix N e = N := by cases e <;> simp [ix]
theorem ix_dec (e : Bool) : decide (ix N e = N) = e := by
  cases e <;> simp [ix, (NeZero.ne N).symm]

theorem sd_nd (f : H1) (γ : Fin 4 → ℂ) (s : Fin 4) (k : ℕ) :
    sd N (nd N f γ) s k = if k = 0 then γ (sideLo s) else if k = N then γ (sideHi s)
      else N * f.tr s (box N k) := by
  have h0 : sideLo s = scor s false := rfl
  have h1 : sideHi s = scor s true := rfl
  rw [h0, h1, scor_eq, scor_eq]
  have := (NeZero.ne N).symm
  by_cases hs : vert s
  · simp only [sd, hs, ite_true, nd, ix_edge, ix_dec, tr_vert f hs]
    split_ifs <;> simp_all
  · simp only [sd, hs, ite_false, Bool.false_eq_true, nd, ix_edge, ix_dec, tr_hor f hs]
    split_ifs <;> simp_all

/-! ### Bound on the discrepancy -/

theorem av_step_le {u p : L2s} (h : Dx u p) {i a : ℕ} (hi' : i < N) (ha : a ≤ 1)
    (hk : i + a < N) (j : ℕ) : ‖av N u (i + a) j - av N u i j‖ ^ 2 ≤ sx N p (i + a) j := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl
  · simp [sx_nonneg]
  · have := xv_sub_le h hi' ha j
    rwa [xv_of_mem u p (Nat.succ_pos i) hk] at this

/-- Sum of the jumps near box `(i, j)`. -/
def win (N : ℕ) (p : L2s) (i j : ℕ) : ℝ :=
  sx N p i j + sx N p (i + 1) j + sx N p i (cl N (j + 1)) + sx N p (i + 1) (cl N (j + 1))

theorem win_nonneg (p : L2s) (i j : ℕ) : 0 ≤ win N p i j := by unfold win sx; positivity

theorem sx_le_win (p : L2s) {i j a b : ℕ} (hj : j < N) (ha : a ≤ 1) (hb : b ≤ 1) :
    sx N p (i + a) (cl N (j + b)) ≤ win N p i j := by
  unfold win
  have h1 := sx_nonneg (N := N) p i j
  have h2 := sx_nonneg (N := N) p (i + 1) j
  have h3 := sx_nonneg (N := N) p i (cl N (j + 1))
  have h4 := sx_nonneg (N := N) p (i + 1) (cl N (j + 1))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;>
    (try simp only [add_zero, cl_of_lt hj]) <;> linarith

theorem sum_win_le (p : L2s) : ∑ i ∈ range N, ∑ j ∈ range N, win N p i j ≤ 8 * ‖p‖ ^ 2 := by
  have key : ∀ a ≤ 1, ∀ b ≤ 1,
      ∑ i ∈ range N, ∑ j ∈ range N, sx N p (i + a) (cl N (j + b)) ≤ 2 * ‖p‖ ^ 2 :=
    fun a ha b hb => by
      refine (sum_shift_le (N := N) (fun k => ∑ j ∈ range N, sx N p k (cl N (j + b)))
        (fun _ => sum_nonneg fun _ _ => sx_nonneg _ _ _) a ha).trans ?_
      refine (sum_le_sum fun k _ => (sum_shift_le (N := N) (fun l => sx N p k (cl N l))
        (fun _ => sx_nonneg _ _ _) b hb).trans (sum_cl_le _ (sx_nonneg p k))).trans ?_
      rw [← mul_sum]; gcongr; exact sum_sx_le p
  have h1 := key 0 (by omega) 0 (by omega)
  have h2 := key 1 le_rfl 0 (by omega)
  have h3 := key 0 (by omega) 1 le_rfl
  have h4 := key 1 le_rfl 1 le_rfl
  have e : ∀ k, ∑ j ∈ range N, sx N p k (cl N (j + 0)) = ∑ j ∈ range N, sx N p k j := fun k =>
    sum_congr rfl fun j hj => by rw [add_zero, cl_of_lt (Finset.mem_range.1 hj)]
  simp only [e] at h1 h2
  simp only [add_zero] at h1 h3
  simp only [win, sum_add_distrib]
  linarith

/-- Corner discrepancy charged to box `(i, j)`. -/
def gc (N : ℕ) (G : ℝ) (i j : ℕ) : ℝ :=
  if (i = 0 ∨ i + 1 = N) ∧ (j = 0 ∨ j + 1 = N) then G else 0

theorem gc_nonneg {G : ℝ} (hG0 : 0 ≤ G) (i j : ℕ) : 0 ≤ gc N G i j := by
  unfold gc; split_ifs <;> simp [hG0]

theorem sum_gc_le {G : ℝ} (hG0 : 0 ≤ G) : ∑ i ∈ range N, ∑ j ∈ range N, gc N G i j ≤ 4 * G := by
  have key : ∀ (e : ℕ → ℝ) (c : ℝ), 0 ≤ c → (∀ i, e i ≤ if i = 0 ∨ i + 1 = N then c else 0) →
      ∑ i ∈ range N, e i ≤ 2 * c := fun e c hc he => by
    refine (sum_le_sum fun i _ => he i).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : ((range N).filter fun i => i = 0 ∨ i + 1 = N).card ≤ 2 :=
      (Finset.card_le_card (t := {0, N - 1}) fun m hm => by
        simp only [mem_filter, Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega).trans
        card_le_two
    gcongr; exact_mod_cast this
  refine (key _ (2 * G) (by positivity) fun i => ?_).trans_eq (by ring)
  split_ifs with h
  · exact key _ G hG0 fun j => by simp [gc, h]
  · simp [gc, h]

theorem ix_dec' {k : ℕ} (hk : k = 0 ∨ k = N) : ix N (decide (k = N)) = k := by
  rcases hk with rfl | rfl
  · simp [ix, (NeZero.ne N).symm]
  · simp [ix]

theorem comb_le {x y z : ℂ} {A B C A' B' : ℝ} (h1 : ‖x - y‖ ^ 2 ≤ A) (h2 : ‖y - z‖ ^ 2 ≤ B)
    (hA : A ≤ A') (hB : B ≤ B') (hC : 0 ≤ C) : ‖x - z‖ ^ 2 ≤ 2 * (A' + B') + C := by
  have := sq_chain x y z; linarith

theorem sx_le_win' (p : L2s) {i j a b : ℕ} (hj : j < N) (hl : j + b < N) (ha : a ≤ 1)
    (hb : b ≤ 1) : sx N p (i + a) (j + b) ≤ win N p i j := by
  have := sx_le_win p (i := i) hj ha hb
  rwa [cl_of_lt hl] at this

theorem sx_le_win0 (p : L2s) {i j a : ℕ} (hj : j < N) (ha : a ≤ 1) :
    sx N p (i + a) j ≤ win N p i j := sx_le_win' p (b := 0) hj hj ha (Nat.zero_le 1)

theorem X_sub_le (f : H1) {i a : ℕ} (hi' : i < N) (ha : a ≤ 1) (j : ℕ) :
    ‖X N f (i + a) j - av N f.u i j‖ ^ 2 ≤ sx N f.p (i + a) j := xv_sub_le f.dx hi' ha j

theorem Y_sub_le (f : H1) {j b : ℕ} (hj : j < N) (hb : b ≤ 1) (i : ℕ) :
    ‖Y N f i (j + b) - av N f.u i j‖ ^ 2 ≤ sx N (swp f.q) (j + b) i := by
  rw [← av_swp]; exact xv_sub_le ((dy_iff _ _).1 f.dy) hj hb i

theorem pathX (f : H1) {C : ℝ} (hC : 0 ≤ C) {i j a b : ℕ} (hi' : i < N) (hj : j < N)
    (ha : a ≤ 1) (hb : b ≤ 1) (hl : j + b < N) :
    ‖X N f (i + a) (j + b) - av N f.u i j‖ ^ 2 ≤
      2 * (win N f.p i j + win N (swp f.q) j i) + C := by
  have h2 := av_step_le ((dy_iff _ _).1 f.dy) hj hb hl i
  rw [av_swp, av_swp] at h2
  exact comb_le (X_sub_le f hi' ha (j + b)) h2 (sx_le_win' f.p hj hl ha hb)
    (sx_le_win0 (swp f.q) (i := j) hi' hb) hC

theorem pathY (f : H1) {C : ℝ} (hC : 0 ≤ C) {i j a b : ℕ} (hi' : i < N) (hj : j < N)
    (ha : a ≤ 1) (hb : b ≤ 1) (hk : i + a < N) :
    ‖Y N f (i + a) (j + b) - av N f.u i j‖ ^ 2 ≤
      2 * (win N f.p i j + win N (swp f.q) j i) + C := by
  rw [add_comm (win N f.p i j)]
  exact comb_le (Y_sub_le f hj hb (i + a)) (av_step_le f.dx hi' ha hk j)
    (sx_le_win' (swp f.q) hi' hk hb ha) (sx_le_win0 f.p (i := i) hj ha) hC

theorem pathC (hN : 2 ≤ N) (f : H1) (γ : Fin 4 → ℂ) {G : ℝ}
    (hG : ∀ c, ‖γ c - cav N f c‖ ^ 2 ≤ G) {i j a b : ℕ} (hi' : i < N) (hj : j < N) (ha : a ≤ 1)
    (hb : b ≤ 1) (h1 : i + a = 0 ∨ i + a = N) (h2 : j + b = 0 ∨ j + b = N) :
    ‖γ (cor (i + a = N) (j + b = N)) - av N f.u i j‖ ^ 2 ≤
      2 * (win N f.p i j + win N (swp f.q) j i) + gc N G i j := by
  have c1 : cl N (i + a) = i := by unfold cl; omega
  have c2 : cl N (j + b) = j := by unfold cl; omega
  have c3 : (i = 0 ∨ i + 1 = N) ∧ (j = 0 ∨ j + 1 = N) := by omega
  have := hG (cor (decide (i + a = N)) (decide (j + b = N)))
  rw [cav, bx_cor, by_cor, ix_dec' h1, ix_dec' h2, c1, c2] at this
  rw [gc, ite_eq_left c3]
  have w1 := win_nonneg (N := N) f.p i j
  have w2 := win_nonneg (N := N) (swp f.q) j i
  linarith

theorem err_nd_le (hN : 2 ≤ N) (f : H1) (γ : Fin 4 → ℂ) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ c, ‖γ c - cav N f c‖ ^ 2 ≤ G) {i j a b : ℕ} (hi' : i < N) (hj : j < N) (ha : a ≤ 1)
    (hb : b ≤ 1) :
    ‖nd N f γ (i + a) (j + b) - av N f.u i j‖ ^ 2 ≤
      2 * (win N f.p i j + win N (swp f.q) j i) + gc N G i j := by
  have w3 := gc_nonneg (N := N) hG0 i j
  unfold nd
  by_cases h1 : i + a = 0 ∨ i + a = N <;> by_cases h2 : j + b = 0 ∨ j + b = N
  · rw [ite_eq_left h1, ite_eq_left h2]; exact pathC hN f γ hG hi' hj ha hb h1 h2
  · rw [ite_eq_left h1, ite_eq_right h2]; exact pathX f w3 hi' hj ha hb (by omega)
  · rw [ite_eq_right h1, ite_eq_left h2]; exact pathY f w3 hi' hj ha hb (by omega)
  · rw [ite_eq_right h1, ite_eq_right h2]
    have h3 := pathX f w3 hi' hj ha hb (by omega)
    have e : X N f (i + a) (j + b) = av N f.u (i + a) (j + b) := by
      rw [X, xv_of_mem _ _ (by omega) (by omega)]; rfl
    rwa [e] at h3

theorem Qd_nd_le (hN : 2 ≤ N) (f : H1) (γ : Fin 4 → ℂ) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ c, ‖γ c - cav N f c‖ ^ 2 ≤ G) :
    Qd N f.u (nd N f γ) ≤ 64 * (‖f.p‖ ^ 2 + ‖f.q‖ ^ 2) + 16 * G := by
  have h : Qd N f.u (nd N f γ) ≤ ∑ i ∈ range N, ∑ j ∈ range N,
      4 * (2 * (win N f.p i j + win N (swp f.q) j i) + gc N G i j) :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => by
      have e := fun a b => err_nd_le hN f γ hG0 hG (a := a) (b := b) (Finset.mem_range.1 hi)
        (Finset.mem_range.1 hj)
      have e1 := e 0 0 (by omega) (by omega)
      have e2 := e 1 0 le_rfl (by omega)
      have e3 := e 0 1 (by omega) le_rfl
      have e4 := e 1 1 le_rfl le_rfl
      simp only [add_zero] at e1 e2 e3
      unfold lc; linarith
  simp only [← mul_sum, sum_add_distrib] at h
  rw [sum_comm (f := fun i j => win N (swp f.q) j i)] at h
  have h1 := sum_win_le (N := N) f.p
  have h2 := sum_win_le (N := N) (swp f.q)
  rw [norm_swp] at h2
  have h3 := sum_gc_le (N := N) hG0
  linarith

/-- The corner trace average is close to the corner box average. -/
theorem ctr_sub_cav (f : H1) (s : Fin 4) (e : Bool) :
    ‖ctr N f s e - cav N f (scor s e)‖ ^ 2 ≤ ‖f.p‖ ^ 2 + ‖f.q‖ ^ 2 := by
  obtain ⟨a, ha, ea⟩ := cl_add (N := N) (ix N (high s)) (ix_le _)
  have h := xv_sub_le (H1.sdx s f) (cl_lt (N := N) (ix N (high s))) ha (cl N (ix N e))
  rw [← ea, ← tr_eq_xv] at h
  have h2 : sx N (H1.sp s f) (ix N (high s)) (cl N (ix N e)) ≤ ‖H1.sp s f‖ ^ 2 :=
    (single_le_sum (fun j _ => sx_nonneg _ _ j) (Finset.mem_range.2 (cl_lt _))).trans
      ((single_le_sum (f := fun k => ∑ j ∈ range N, sx N (H1.sp s f) k j)
        (fun k _ => sum_nonneg fun _ _ => sx_nonneg _ _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (ix_le _)))).trans (sum_sx_le _))
  have h3 : cav N f (scor s e) =
      N * (N * pr (box N (cl N (ix N (high s)))) (box N (cl N (ix N e))) (H1.su s f)) := by
    rw [scor_eq, cav, H1.su]
    split_ifs
    · rw [bx_cor, by_cor]; rfl
    · rw [bx_cor, by_cor, comp_apply, pr_swp]; rfl
  have h4 : ‖H1.sp s f‖ ^ 2 ≤ ‖f.p‖ ^ 2 + ‖f.q‖ ^ 2 := by
    unfold H1.sp; split_ifs
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [comp_apply, norm_swp]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [h3]; exact h.trans (h2.trans h4)

end

end
end GapLabelling.Sobolev
end
