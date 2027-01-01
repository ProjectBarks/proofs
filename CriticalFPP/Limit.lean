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

public import CriticalFPP.Generating

/-!
# The limit of fine subdivisions

As the number of pieces tends to infinity the slack vanishes. This gives the sharp bound for
0/1 weights and for limits of binomial weights.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology
open Classical

noncomputable section

/-! ### Binomial counts -/

def cnt1 {N : ℕ} (v : Fin N → Bool) : ℕ := ∑ l : Fin N, bw v l

lemma cnt_eq {E : Type*} {N : ℕ} (ω : E × Fin N → Bool) (e : E) :
    cnt ω e = cnt1 fun j => ω (e, j) := by
  unfold cnt seg cnt1
  exact sum_congr rfl fun l _ => by simp [bw]

lemma cnt1_le {N : ℕ} (v : Fin N → Bool) : cnt1 v ≤ N := by
  calc cnt1 v ≤ ∑ _l : Fin N, 1 := sum_le_sum fun l _ => by unfold bw; split_ifs <;> omega
    _ = N := by simp

def binom (N : ℕ) (r : ℝ) (k : ℕ) : ℝ := N.choose k * (1 - r) ^ k * r ^ (N - k)

lemma wt_cnt1 {N : ℕ} (r : ℝ) (v : Fin N → Bool) :
    wt (fun _ => r) v = (1 - r) ^ cnt1 v * r ^ (N - cnt1 v) := by
  have h1 : cnt1 v = (univ.filter fun l => v l = false).card := by
    rw [card_filter]; exact sum_congr rfl fun l _ => by cases h : v l <;> simp [bw, h]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun l => v l = false
  rw [card_univ, Fintype.card_fin] at h2
  unfold wt
  rw [prod_ite, prod_const, prod_const, h1, mul_comm]
  congr 2
  have : (univ.filter fun l : Fin N => v l = true) = univ.filter fun l => ¬ v l = false := by
    ext l; simp
  rw [this]; omega

lemma card_cnt1 (N k : ℕ) : (univ.filter fun v : Fin N → Bool => cnt1 v = k).card = N.choose k := by
  have h1 : ∀ v : Fin N → Bool, cnt1 v = (univ.filter fun l => v l = false).card := fun v => by
    rw [card_filter]; exact sum_congr rfl fun l _ => by cases h : v l <;> simp [bw, h]
  rw [show N.choose k = (powersetCard k (univ : Finset (Fin N))).card by simp]
  refine card_nbij' (fun v => univ.filter fun l => v l = false) (fun s l => decide (l ∉ s))
    ?_ ?_ ?_ ?_
  · intro v hv; simpa [h1] using hv
  · intro s hs; simpa [h1] using hs
  · intro v _; ext l; simp
  · intro s _; ext l; simp

lemma ex_binom (N : ℕ) (r : ℝ) (k : ℕ) :
    ex (fun _ : Fin N => r) (fun v => ind (cnt1 v = k)) = binom N r k := by
  rw [ex_eq_sum]
  simp only [ind, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_congr rfl fun v hv => by rw [wt_cnt1, (mem_filter.1 hv).2], sum_const,
    card_cnt1, binom, nsmul_eq_mul, mul_assoc]

lemma binom_zero (N : ℕ) (r : ℝ) : binom N r 0 = r ^ N := by simp [binom]

lemma binom_nonneg (N : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (k : ℕ) : 0 ≤ binom N r k := by
  have : 0 ≤ 1 - r := by linarith
  unfold binom; positivity

/-! ### The limit of fine subdivisions -/

section Lim
variable {V E : Type*} [Fintype E] {G : Multigraph V E} {S A : Set V}

/-- Bias of each piece. -/
def rb (lam : E → ℝ) (N : ℕ) (e : E) : ℝ := exp (-lam e / N)

lemma rb_pos (lam : E → ℝ) (N : ℕ) (e : E) : 0 < rb lam N e := exp_pos _

lemma rb_le {lam : E → ℝ} (hl : ∀ e, 0 ≤ lam e) (N : ℕ) (e : E) : rb lam N e ≤ 1 :=
  exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hl e)) (Nat.cast_nonneg _))

lemma rb_pow (lam : E → ℝ) {N : ℕ} (hN : 0 < N) (e : E) : rb lam N e ^ N = exp (-lam e) := by
  rw [rb, ← exp_natCast_mul]; congr 1; field_simp

lemma q_le {lam : E → ℝ} (N : ℕ) (e : E) : 1 - rb lam N e ≤ lam e / N := by
  have := add_one_le_exp (-lam e / N)
  rw [neg_div] at this; unfold rb; rw [neg_div]; linarith

lemma nq_le {lam : E → ℝ} (hl : ∀ e, 0 ≤ lam e) (N : ℕ) (e : E) :
    N * (1 - rb lam N e) ≤ lam e := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hl e
  · have := q_le (lam := lam) N e
    rwa [le_div_iff₀ (by exact_mod_cast hN), mul_comm] at this

/-- Expectation under binomial weights. -/
def bex (lam : E → ℝ) (N : ℕ) (f : (E → ℕ) → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun _ : E => range (N + 1), (∏ e, binom N (rb lam N e) (x e)) * f x

lemma ex_bex (lam : E → ℝ) (N : ℕ) (f : (E → ℕ) → ℝ) :
    ex (fun i : E × Fin N => rb lam N i.1) (fun ω => f (cnt ω)) = bex lam N f := by
  simp_rw [show ∀ ω : E × Fin N → Bool, cnt ω = fun e => cnt1 fun j => ω (e, j) from
    fun ω => funext (cnt_eq ω)]
  rw [ex_push (rb lam N) (fun _ => cnt1) (fun _ => range (N + 1))
    (fun _ v => mem_range.2 (Nat.lt_succ_of_le (cnt1_le v))) f]
  simp only [ex_binom, bex]

lemma bex_mono {lam : E → ℝ} (hl : ∀ e, 0 ≤ lam e) (N : ℕ) {f g : (E → ℕ) → ℝ}
    (h : ∀ x, f x ≤ g x) : bex lam N f ≤ bex lam N g := by
  rw [← ex_bex, ← ex_bex]
  exact ex_mono (fun i => ⟨(rb_pos lam N _).le, rb_le hl N _⟩) fun ω => h _

lemma bex_mul_left (lam : E → ℝ) (N : ℕ) (c : ℝ) (f : (E → ℕ) → ℝ) :
    bex lam N (fun x => c * f x) = c * bex lam N f := by
  rw [← ex_bex, ← ex_bex, ex_mul_left]

/-- Law of the thresholded counts. -/
lemma bex_thr (lam : E → ℝ) {N : ℕ} (hN : 0 < N) (f : (E → Bool) → ℝ) :
    bex lam N (fun x => f (thr x)) = ex (fun e => exp (-lam e)) f := by
  rw [← ex_bex]
  have : ∀ ω : E × Fin N → Bool, thr (cnt ω) = fun e => decide (cnt1 (fun j => ω (e, j)) = 0) :=
    fun ω => funext fun e => by simp [thr, cnt_eq]
  simp_rw [this]
  rw [ex_push (rb lam N) (fun _ v => decide (cnt1 v = 0)) (fun _ => univ) (fun _ _ => mem_univ _) f,
    Fintype.piFinset_univ, ex_eq_sum]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  refine prod_congr rfl fun e _ => ?_
  have h0 : ex (fun _ : Fin N => rb lam N e) (fun v => ind (cnt1 v = 0)) = exp (-lam e) := by
    rw [ex_binom, binom_zero, rb_pow lam hN]
  cases x e
  · simp only [Bool.false_eq_true, ite_false]
    rw [← h0, ← ex_const (fun _ : Fin N => rb lam N e) 1, ← ex_sub]
    refine ex_congr _ fun v => ?_
    by_cases h : cnt1 v = 0 <;> simp [ind, h]
  · simpa using h0

lemma tot_le {lam : E → ℝ} (hl : ∀ e, 0 ≤ lam e) (z : ℝ) {N : ℕ} (hN : 0 < N) (e : E) :
    dlt z (rb lam N e) ≤ (1 + z) ^ 2 * (lam e ^ 2 * exp (lam e)) / N / N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : 0 ≤ 1 - rb lam N e := by linarith [rb_le hl N e]
  have h1 : (rb lam N e)⁻¹ ≤ exp (lam e) := by
    rw [rb, ← exp_neg, neg_div, neg_neg]
    exact exp_le_exp.2 (div_le_self (hl e) hN')
  unfold dlt
  rw [mul_div_assoc, mul_div_assoc, div_eq_mul_inv ((1 - _) ^ 2)]
  gcongr
  calc _ ≤ (lam e / N) ^ 2 * exp (lam e) :=
        mul_le_mul (pow_le_pow_left₀ hq0 (q_le N e) 2) h1 (inv_nonneg.2 (rb_pos _ _ _).le)
          (by positivity)
    _ = _ := by ring

lemma tendsto_fac (z c : ℝ) : Tendsto (fun N : ℕ => fac z (c / N)) atTop (𝓝 (sgn z)) := by
  have h1 : Tendsto (fun N : ℕ => c / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat c
  have h2 : Continuous (fac z) := by unfold fac; fun_prop
  have := (h2.tendsto 0).comp h1
  simpa [fac, Function.comp_def] using this

/-- The probability that the passage time vanishes. -/
def g0 (G : Multigraph V E) (S A : Set V) (lam : E → ℝ) : ℝ :=
  ex (fun e => exp (-lam e)) fun ω => ind (T G A ω S = 0)

lemma pa_eq {r : E → ℝ} (h : Conn G A S) :
    pa G A r S ∅ = ex r fun ω => ind (T G A ω S = 0) :=
  ex_congr r fun _ => ind_congr (T_zero_iff h).symm

/-- Sharp bound in the limit, in signed form. -/
lemma lim_bound {lam : E → ℝ} (hl : ∀ e, 0 ≤ lam e) (h : Conn G A S) (hg : 0 < g0 G S A lam)
    {z : ℝ} (hz : 0 < z) {m : ℝ}
    (hm : Tendsto (fun N => sgn z * bex lam N fun x => z ^ dist (gstep G x) S A) atTop (𝓝 m) ∨
      ∀ N, 0 < N → m ≤ sgn z * bex lam N fun x => z ^ dist (gstep G x) S A) :
    m ≤ sgn z * g0 G S A lam ^ (1 - z) := by
  set c : E → ℝ := fun e => (1 + z) ^ 2 * (lam e ^ 2 * exp (lam e))
  set C : ℝ := ∑ e, 2 * c e
  have hC := (tendsto_fac z C).mul_const (g0 G S A lam ^ (1 - z))
  have hev : ∀ᶠ N : ℕ in atTop, (sgn z * bex lam N fun x => z ^ dist (gstep G x) S A) ≤
      fac z (C / N) * g0 G S A lam ^ (1 - z) := by
    have hd : ∀ᶠ N : ℕ in atTop, ∀ e, c e / N ≤ 1 / 2 := eventually_all.2 fun e =>
      (tendsto_const_div_atTop_nhds_zero_nat (c e)).eventually (ge_mem_nhds (by norm_num))
    filter_upwards [hd, eventually_gt_atTop 0] with N hd hN
    set r : E × Fin N → ℝ := fun i => rb lam N i.1
    have hpa : pa (subdiv G N) (Sum.inl '' A) r (Sum.inl '' S) ∅ = g0 G S A lam := by
      rw [pa_eq (conn_sub hN h), g0, ← bex_thr lam hN, ← ex_bex]
      refine ex_congr _ fun ω => ind_congr ?_
      rw [T_sub hN, dist_zero_iff]
    have hb := gen_bound (r := r) hz (fun i => ⟨rb_pos _ _ _, rb_le hl _ _⟩)
      (fun i => (tot_le hl z hN i.1).trans ((div_le_self (by positivity)
        (by exact_mod_cast hN)).trans (hd i.1))) (conn_sub hN h) (hpa ▸ hg)
    rw [hpa] at hb
    simp only [T_sub hN] at hb
    rw [ex_bex lam N fun x => z ^ dist (gstep G x) S A] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (fac_mono z ?_) (rpow_nonneg hg.le _))
    unfold tot
    rw [Fintype.sum_prod_type, show C / N = ∑ e, 2 * c e / N from sum_div _ _ _]
    refine sum_le_sum fun e _ => ?_
    simp only [r, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left (tot_le hl z hN e) (show (0 : ℝ) ≤ N * 2 by positivity)
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    calc _ = N * 2 * dlt z (rb lam N e) := by ring
      _ ≤ N * 2 * (c e / N / N) := this
      _ = _ := by rw [mul_comm (N : ℝ) 2, mul_assoc, mul_div_cancel₀ _ hN0, mul_div_assoc (2 : ℝ)]
  rcases hm with hm | hm
  · exact le_of_tendsto_of_tendsto hm hC hev
  · refine ge_of_tendsto hC ?_
    filter_upwards [hev, eventually_gt_atTop 0] with N h1 hN
    exact (hm N hN).trans h1

lemma sgn_lt {z : ℝ} (h : z < 1) : sgn z = -1 := by simp [sgn, not_lt.2 h.le]
lemma sgn_gt {z : ℝ} (h : 1 < z) : sgn z = 1 := by simp [sgn, h]

/-- The sharp bound for 0/1 weights. -/
lemma bern_bound {r : E → ℝ} (hr : ∀ e, 0 < r e ∧ r e ≤ 1) (h : Conn G A S)
    (hg : 0 < ex r fun ω => ind (T G A ω S = 0)) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    sgn z * ex r (fun ω => z ^ T G A ω S) ≤
      sgn z * (ex r fun ω => ind (T G A ω S = 0)) ^ (1 - z) := by
  set lam : E → ℝ := fun e => -log (r e)
  have hl : ∀ e, 0 ≤ lam e := fun e => neg_nonneg.2 (log_nonpos (hr e).1.le (hr e).2)
  have hre : (fun e => exp (-lam e)) = r := funext fun e => by
    simp only [lam, neg_neg]; exact exp_log (hr e).1
  have hg0 : g0 G S A lam = ex r fun ω => ind (T G A ω S = 0) := by rw [g0, hre]
  rw [← hg0] at hg ⊢
  refine lim_bound hl h hg hz (Or.inr fun N hN => ?_)
  rw [← hre, ← bex_thr lam hN, ← bex_mul_left, ← bex_mul_left]
  refine bex_mono hl N fun x => ?_
  have hle : T G A (thr x) S ≤ dist (gstep G x) S A := dist_mono (bw_thr_le x)
  rcases hz1.lt_or_gt with hlt | hgt
  · rw [sgn_lt hlt]
    have := pow_le_pow_of_le_one hz.le hlt.le hle
    linarith
  · rw [sgn_gt hgt, one_mul, one_mul]
    exact pow_le_pow_right₀ hgt.le hle

end Lim
end
end CriticalFPP.Proof

