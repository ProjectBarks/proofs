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

public import Fried.Stretch.Patch

/-! The star of flat squares around a cone point, one square per quadrant. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Stretch

open Set Filter Topology Metric Real Complex
open Fried.Invariance

noncomputable section

/-! ### Quadrants of the plane -/

/-- Horizontal sign of the `n`-th quadrant. -/
def qx (n : ℕ) : ℝ := if n % 4 = 0 ∨ n % 4 = 3 then 1 else -1

/-- Vertical sign of the `n`-th quadrant. -/
def qy (n : ℕ) : ℝ := if n % 4 < 2 then 1 else -1

lemma qx_cases (n : ℕ) : qx n = 1 ∨ qx n = -1 := by unfold qx; split_ifs <;> simp
lemma qy_cases (n : ℕ) : qy n = 1 ∨ qy n = -1 := by unfold qy; split_ifs <;> simp

lemma qx_add_four (n : ℕ) : qx (n + 4) = qx n := by simp [qx]
lemma qy_add_four (n : ℕ) : qy (n + 4) = qy n := by simp [qy]
lemma qx_add_two (n : ℕ) : qx (n + 2) = -qx n := by
  unfold qx; have := Nat.mod_lt n (show 4 > 0 by norm_num)
  split_ifs <;> first | (exfalso; omega) | norm_num
lemma qy_add_two (n : ℕ) : qy (n + 2) = -qy n := by
  unfold qy; have := Nat.mod_lt n (show 4 > 0 by norm_num)
  split_ifs <;> first | (exfalso; omega) | norm_num
lemma qx_succ (n : ℕ) : qx (n + 1) = -qy n := by
  unfold qx qy; have := Nat.mod_lt n (show 4 > 0 by norm_num)
  split_ifs <;> first | (exfalso; omega) | norm_num
lemma qy_succ (n : ℕ) : qy (n + 1) = qx n := by
  unfold qx qy; have := Nat.mod_lt n (show 4 > 0 by norm_num)
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma abs_qx_mul (n : ℕ) (x : ℝ) : |qx n * x| = |x| := by rcases qx_cases n with h | h <;> simp [h]
lemma abs_qy_mul (n : ℕ) (x : ℝ) : |qy n * x| = |x| := by rcases qy_cases n with h | h <;> simp [h]

/-- Inner product with the diagonal of the `n`-th quadrant. -/
def qd (n : ℕ) (p : Plane) : ℝ := qx n * p.1 + qy n * p.2

/-- `p` lies in the closed `n`-th quadrant. -/
def InQ (n : ℕ) (p : Plane) : Prop := 0 ≤ qx n * p.1 ∧ 0 ≤ qy n * p.2

/-- `p` lies in the open `n`-th quadrant. -/
def InOQ (n : ℕ) (p : Plane) : Prop := 0 < qx n * p.1 ∧ 0 < qy n * p.2

lemma InQ.qd_pos {n : ℕ} {p : Plane} (h : InQ n p) (hp : p ≠ 0) : 0 < qd n p := by
  obtain ⟨h1, h2⟩ := h
  by_contra hn
  have e1 : qx n * p.1 = 0 := by unfold qd at hn; linarith
  have e2 : qy n * p.2 = 0 := by unfold qd at hn; linarith
  apply hp
  ext
  · have := abs_qx_mul n p.1; rw [e1] at this; simpa using this.symm
  · have := abs_qy_mul n p.2; rw [e2] at this; simpa using this.symm

lemma InQ.norm_le_qd {n : ℕ} {p : Plane} (h : InQ n p) : ‖p‖ ≤ qd n p := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_qx_mul n p.1, ← abs_qy_mul n p.2,
    abs_of_nonneg h.1, abs_of_nonneg h.2]
  unfold qd; exact max_le (by linarith [h.2]) (by linarith [h.1])

lemma qd_sub_le (n : ℕ) (p p' : Plane) : qd n p - 2 * dist p' p ≤ qd n p' := by
  have h1 : |qx n * (p'.1 - p.1)| ≤ dist p' p := by
    rw [abs_qx_mul, Prod.dist_eq]; exact le_max_left _ _
  have h2 : |qy n * (p'.2 - p.2)| ≤ dist p' p := by
    rw [abs_qy_mul, Prod.dist_eq]; exact le_max_right _ _
  rw [abs_le] at h1 h2
  unfold qd; linarith

lemma exists_inQ (p : Plane) : ∃ n, InQ n p := by
  rcases le_total 0 p.1 with h1 | h1 <;> rcases le_total 0 p.2 with h2 | h2
  · exact ⟨0, by simp [InQ, qx, qy, h1, h2]⟩
  · exact ⟨3, by simp [InQ, qx, qy, h1, h2]⟩
  · exact ⟨1, by simp [InQ, qx, qy, h1, h2]⟩
  · exact ⟨2, by simp [InQ, qx, qy, h1, h2]⟩

lemma mod_eq_of_inOQ {m n : ℕ} {p : Plane} (h : InOQ m p) (h' : InQ n p) : m % 4 = n % 4 := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  have ex : qx m = qx n := by
    rcases qx_cases m with a | a <;> rcases qx_cases n with b | b <;> rw [a] at h1 ⊢ <;>
      rw [b] at h3 ⊢ <;> linarith
  have ey : qy m = qy n := by
    rcases qy_cases m with a | a <;> rcases qy_cases n with b | b <;> rw [a] at h2 ⊢ <;>
      rw [b] at h4 ⊢ <;> linarith
  unfold qx at ex; unfold qy at ey
  split_ifs at ex ey <;> first | omega | (norm_num at *)

lemma ivl_cl {σ a : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 ≤ a) (x : ℝ) :
    (min 0 (σ * a) ≤ x ∧ x ≤ max 0 (σ * a)) ↔ 0 ≤ σ * x ∧ |x| ≤ a := by
  rw [abs_le]
  rcases hσ with rfl | rfl
  · rw [one_mul, min_eq_left ha, max_eq_right ha]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h3⟩
  · rw [neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by linarith⟩

lemma ivl_op {σ a : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 ≤ a) (x : ℝ) :
    (min 0 (σ * a) < x ∧ x < max 0 (σ * a)) ↔ 0 < σ * x ∧ |x| < a := by
  rw [abs_lt]
  rcases hσ with rfl | rfl
  · rw [one_mul, min_eq_left ha, max_eq_right ha]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h3⟩
  · rw [neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by linarith⟩

lemma ivl_pos {σ a : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) : min 0 (σ * a) < max 0 (σ * a) := by
  rcases hσ with rfl | rfl
  · rw [one_mul, min_eq_left ha.le, max_eq_right ha.le]; exact ha
  · rw [neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]; linarith

/-- The square of side `a` in the `n`-th quadrant. -/
def qbox (n : ℕ) (a : ℝ) : Box :=
  ⟨min 0 (qx n * a), max 0 (qx n * a), min 0 (qy n * a), max 0 (qy n * a)⟩

lemma mem_cl_qbox {n : ℕ} {a : ℝ} (ha : 0 ≤ a) {p : Plane} :
    p ∈ (qbox n a).cl ↔ InQ n p ∧ ‖p‖ ≤ a := by
  change (min 0 (qx n * a) ≤ p.1 ∧ p.1 ≤ max 0 (qx n * a)) ∧
    (min 0 (qy n * a) ≤ p.2 ∧ p.2 ≤ max 0 (qy n * a)) ↔ _
  rw [ivl_cl (qx_cases n) ha, ivl_cl (qy_cases n) ha, Prod.norm_def, max_le_iff, InQ]
  simp only [Real.norm_eq_abs]; tauto

lemma mem_op_qbox {n : ℕ} {a : ℝ} (ha : 0 ≤ a) {p : Plane} :
    p ∈ (qbox n a).op ↔ InOQ n p ∧ ‖p‖ < a := by
  change (min 0 (qx n * a) < p.1 ∧ p.1 < max 0 (qx n * a)) ∧
    (min 0 (qy n * a) < p.2 ∧ p.2 < max 0 (qy n * a)) ↔ _
  rw [ivl_op (qx_cases n) ha, ivl_op (qy_cases n) ha, Prod.norm_def, max_lt_iff, InOQ]
  simp only [Real.norm_eq_abs]; tauto

lemma pos_qbox (n : ℕ) {a : ℝ} (ha : 0 < a) : (qbox n a).Pos :=
  ⟨ivl_pos (qx_cases n) ha, ivl_pos (qy_cases n) ha⟩

/-! ### Half turns in logarithmic coordinates -/

/-- `m` half turns. -/
def ht (m : ℕ) : ℂ := ((m * π : ℝ) : ℂ) * I

/-- The sign `(-1) ^ m`. -/
def hs (m : ℕ) : ℝ := if m % 2 = 0 then 1 else -1

@[simp] lemma ht_re (m : ℕ) : (ht m).re = 0 := by simp [ht]
@[simp] lemma ht_im (m : ℕ) : (ht m).im = m * π := by simp [ht]
lemma ht_add (m n : ℕ) : ht (m + n) = ht m + ht n := by simp [ht]; ring
@[simp] lemma ht_zero : ht 0 = 0 := by simp [ht]

lemma hs_cases (m : ℕ) : hs m = 1 ∨ hs m = -1 := by unfold hs; split_ifs <;> simp
lemma hs_add (m n : ℕ) : hs (m + n) = hs m * hs n := by
  unfold hs; split_ifs <;> first | (exfalso; omega) | norm_num
lemma hs_mul_self (m : ℕ) : hs m * hs m = 1 := by unfold hs; split_ifs <;> norm_num
lemma hs_two_mul (m : ℕ) : hs (2 * m) = 1 := by simp [hs]
@[simp] lemma norm_hs_smul (m : ℕ) (p : Plane) : ‖hs m • p‖ = ‖p‖ := by
  rcases hs_cases m with h | h <;> simp [h]
lemma hs_smul_smul (m : ℕ) (p : Plane) : hs m • hs m • p = p := by
  rw [smul_smul, hs_mul_self, one_smul]

lemma exp_ht (m : ℕ) : cexp (ht m) = (hs m : ℂ) := by
  induction m with
  | zero => simp [hs]
  | succ m ih =>
    have : ht 1 = π * I := by simp [ht]
    rw [ht_add, Complex.exp_add, ih, this, exp_pi_mul_I, hs_add]
    simp [hs]

lemma qx_add_ht (n m : ℕ) : qx (n + 2 * m) = hs m * qx n := by
  induction m with
  | zero => simp [hs]
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, qx_add_two, ih, hs_add]; simp [hs]

lemma qy_add_ht (n m : ℕ) : qy (n + 2 * m) = hs m * qy n := by
  induction m with
  | zero => simp [hs]
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, qy_add_two, ih, hs_add]; simp [hs]

lemma qx_ht_mul (n m : ℕ) (x : ℝ) : qx (n + 2 * m) * (hs m * x) = qx n * x := by
  rw [qx_add_ht]; linear_combination (qx n * x) * hs_mul_self m
lemma qy_ht_mul (n m : ℕ) (x : ℝ) : qy (n + 2 * m) * (hs m * x) = qy n * x := by
  rw [qy_add_ht]; linear_combination (qy n * x) * hs_mul_self m

lemma inQ_ht (n m : ℕ) (p : Plane) : InQ (n + 2 * m) (hs m • p) ↔ InQ n p := by
  simp only [InQ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, qx_ht_mul, qy_ht_mul]
lemma inOQ_ht (n m : ℕ) (p : Plane) : InOQ (n + 2 * m) (hs m • p) ↔ InOQ n p := by
  simp only [InOQ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, qx_ht_mul, qy_ht_mul]

lemma ofC_ofReal_mul (r : ℝ) (z : ℂ) : ofC (r * z) = r • ofC z := by
  rw [← Complex.real_smul, ofC_smul]

/-! ### The developed cone -/

variable {S : Surface} {F : FlatStructure S} {s : S}

namespace Star
variable (K : Cone F s)

/-- From developed to chart logarithm. -/
def zc (ζ : ℂ) : ℂ := ζ / K.q

/-- The surface point with developed logarithm `ζ`. -/
def pt (ζ : ℂ) : S := K.at' (zc K ζ)

/-- The flat coordinates with developed logarithm `ζ`. -/
def fl (ζ : ℂ) : Plane := act K.L (ofC (cexp ζ))

/-- Developed coordinates of a flat point. -/
def wd (p : Plane) : ℂ := Invariance.toC (act K.L⁻¹ p)

lemma q_ne : (K.q : ℂ) ≠ 0 := by exact_mod_cast K.q_pos.ne'

lemma q_mul_zc (ζ : ℂ) : (K.q : ℂ) * zc K ζ = ζ := mul_div_cancel₀ _ (q_ne K)

lemma g_zc (ζ : ℂ) : K.g (zc K ζ) = fl K ζ := by rw [Cone.g, Cone.dv, q_mul_zc]; rfl

lemma fl_wd (ζ : ℂ) : wd K (fl K ζ) = cexp ζ := by
  rw [wd, fl, ← act_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit K.det.ne'), act_one, toC_ofC]

lemma wd_fl (p : Plane) : act K.L (ofC (wd K p)) = p := by
  rw [wd, ofC_toC, ← act_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit K.det.ne'), act_one]

lemma wd_ne {p : Plane} (hp : p ≠ 0) : wd K p ≠ 0 := fun h => hp (by
  rw [← wd_fl K p, h, ofC_zero]; simp [act])

lemma fl_ne (ζ : ℂ) : fl K ζ ≠ 0 := fun h => exp_ne_zero ζ (by
  rw [← fl_wd K ζ, h]; simp [wd, act]; rfl)

lemma continuous_wd : Continuous (wd K) := continuous_toC.comp (continuous_act _)

lemma fl_add_ht (ζ : ℂ) (m : ℕ) : fl K (ζ + ht m) = hs m • fl K ζ := by
  rw [fl, fl, Complex.exp_add, exp_ht, mul_comm, ofC_ofReal_mul, act_smul]

lemma wd_hs (m : ℕ) (p : Plane) : wd K (hs m • p) = hs m * wd K p := by
  have : ofC (wd K (hs m • p)) = ofC (hs m * wd K p) := by
      rw [ofC_ofReal_mul]; simp [wd, act_smul]
  exact congrArg Invariance.toC this

lemma zc_re (ζ : ℂ) : (zc K ζ).re = ζ.re / K.q := by simp [zc]

lemma zc_add_ht (ζ : ℂ) (m : ℕ) : zc K (ζ + ht (K.k * m)) = zc K ζ + m * (2 * π * I) := by
  have hq : (K.k : ℂ) = 2 * K.q := by simp [Cone.q]; ring
  rw [zc, zc, add_div]; congr 1
  rw [div_eq_iff (q_ne K)]
  simp only [ht]; push_cast; rw [hq]; ring

lemma pt_add_ht (ζ : ℂ) (m : ℕ) : pt K (ζ + ht (K.k * m)) = pt K ζ := by
  simp only [pt, Cone.at', zc_add_ht, Complex.exp_periodic.nat_mul m _]

lemma exists_of_pt_eq {ζ ζ' : ℂ} (h : (zc K ζ).re < K.R) (h' : (zc K ζ').re < K.R)
    (e : pt K ζ = pt K ζ') : ∃ m : ℕ, ζ' = ζ + ht (K.k * m) ∨ ζ = ζ' + ht (K.k * m) := by
  have e1 : cexp (zc K ζ') = cexp (zc K ζ) :=
    congrArg Invariance.toC (K.e.symm.injOn (K.tgt_exp h') (K.tgt_exp h) e.symm)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e1
  have inj : Function.Injective (zc K) := fun a b hab => by
    rw [← q_mul_zc K a, hab, q_mul_zc]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact ⟨m, Or.inl (inj (by rw [zc_add_ht, hn]; simp))⟩
  · exact ⟨m, Or.inr (inj (by rw [zc_add_ht, hn]; push_cast; ring))⟩

/-! ### Centers of the quadrants -/

/-- The bisector, in developed coordinates, of the half plane about the `n`-th quadrant. -/
def bs (n : ℕ) : ℂ := ⟨K.L 0 0 * qx n + K.L 1 0 * qy n, K.L 0 1 * qx n + K.L 1 1 * qy n⟩

lemma bs_dot (n : ℕ) (p : Plane) :
    (wd K p).re * (bs K n).re + (wd K p).im * (bs K n).im = qd n p := by
  conv_rhs => rw [← wd_fl K p]
  simp only [bs, qd, act, ofC]; ring

lemma bs_ne (n : ℕ) : bs K n ≠ 0 := fun h => by
  have := bs_dot K n (qx n, qy n)
  rw [h] at this
  have h2 : qd n (qx n, qy n) = 2 := by
    unfold qd; rcases qx_cases n with a | a <;> rcases qy_cases n with b | b <;> simp [a, b] <;>
      norm_num
  rw [h2] at this; simp at this

lemma re_div_pos {n : ℕ} {p : Plane} (h : 0 < qd n p) : 0 < (wd K p / bs K n).re := by
  rw [Complex.div_re, ← add_div, bs_dot]
  exact div_pos h (normSq_pos.2 (bs_ne K n))

lemma ne_of_qd {n : ℕ} {p : Plane} (h : 0 < qd n p) : p ≠ 0 := by
  rintro rfl; simp [qd] at h

lemma bs_add_ht (n m : ℕ) : bs K (n + 2 * m) = hs m * bs K n := by
  apply Complex.ext <;> simp [bs, qx_add_ht, qy_add_ht] <;> ring

lemma im_div_pos (n : ℕ) : 0 < (bs K (n + 1) / bs K n).im := by
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ (normSq_pos.2 (bs_ne K n))
  have := K.det
  rw [det_mat2] at this
  have h2 : qx n * qx n + qy n * qy n = 2 := by
    rcases qx_cases n with a | a <;> rcases qy_cases n with b | b <;> simp [a, b] <;> norm_num
  have : (bs K (n + 1)).im * (bs K n).re - (bs K (n + 1)).re * (bs K n).im =
      (K.L 0 0 * K.L 1 1 - K.L 0 1 * K.L 1 0) * (qx n * qx n + qy n * qy n) := by
    simp only [bs, qx_succ, qy_succ]; ring
  rw [this, h2]; positivity

/-- The developed logarithm of the bisector of the `n`-th quadrant. -/
def ctr : ℕ → ℂ
  | 0 => Complex.log (bs K 0)
  | n + 1 => ctr n + Complex.log (bs K (n + 1) / bs K n)

lemma exp_ctr (n : ℕ) : cexp (ctr K n) = bs K n := by
  induction n with
  | zero => exact Complex.exp_log (bs_ne K 0)
  | succ n ih =>
    rw [ctr, Complex.exp_add, ih, Complex.exp_log (div_ne_zero (bs_ne K _) (bs_ne K _)),
      mul_div_cancel₀ _ (bs_ne K n)]

lemma step_mem (n : ℕ) : 0 < (ctr K (n + 1)).im - (ctr K n).im ∧
    (ctr K (n + 1)).im - (ctr K n).im < π := by
  rw [ctr, add_im, add_sub_cancel_left, log_im]
  exact ⟨(by
    rcases (arg_nonneg_iff.2 (im_div_pos K n).le).lt_or_eq with h | h
    · exact h
    · exact absurd (arg_eq_zero_iff.1 h.symm).2 (im_div_pos K n).ne'), arg_lt_pi_iff.2 (Or.inr (im_div_pos K n).ne')⟩

lemma mono_ctr : StrictMono fun n => (ctr K n).im :=
  strictMono_nat_of_lt_succ fun n => sub_pos.1 (step_mem K n).1

lemma ctr_add_two (n : ℕ) : ctr K (n + 2) = ctr K n + ht 1 := by
  have e : cexp (ctr K (n + 2)) = cexp (ctr K n + ht 1) := by
    rw [Complex.exp_add, exp_ctr, exp_ctr, exp_ht, mul_comm]
    simpa using bs_add_ht K n 1
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1 e
  have h1 := step_mem K n
  have h2 := step_mem K (n + 1)
  have him := congrArg Complex.im hl
  simp at him
  have hl0 : l = 0 := by
    have a : (-1 : ℝ) < l := by nlinarith [pi_pos]
    have b : (l : ℝ) < 1 := by nlinarith [pi_pos]
    have a' : -1 < l := by exact_mod_cast a
    have b' : l < 1 := by exact_mod_cast b
    omega
  rw [hl, hl0]; simp

lemma ctr_add_ht (n m : ℕ) : ctr K (n + 2 * m) = ctr K n + ht m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, ctr_add_two, ih, ht_add, add_assoc]

/-! ### The quadrant maps -/

/-- Developed logarithm of `p` in the `n`-th quadrant. -/
def lg (n : ℕ) (p : Plane) : ℂ := ctr K n + Complex.log (wd K p / bs K n)

lemma exp_lg {n : ℕ} {p : Plane} (hp : p ≠ 0) : cexp (lg K n p) = wd K p := by
  rw [lg, Complex.exp_add, exp_ctr, Complex.exp_log (div_ne_zero (wd_ne K hp) (bs_ne K n)),
    mul_div_cancel₀ _ (bs_ne K n)]

lemma fl_lg {n : ℕ} {p : Plane} (hp : p ≠ 0) : fl K (lg K n p) = p := by
  rw [fl, exp_lg K hp, wd_fl]

lemma lg_im {n : ℕ} {p : Plane} (h : 0 < qd n p) : |(lg K n p).im - (ctr K n).im| < π / 2 := by
  rw [lg, add_im, add_sub_cancel_left, log_im]
  exact abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_div_pos K h))

lemma lg_add_ht (n m : ℕ) (p : Plane) : lg K (n + 2 * m) (hs m • p) = lg K n p + ht m := by
  have : (hs m : ℂ) ≠ 0 := by rcases hs_cases m with h | h <;> simp [h]
  rw [lg, lg, ctr_add_ht, wd_hs, bs_add_ht, mul_div_mul_left _ _ this]; ring

lemma continuousAt_lg {n : ℕ} {p : Plane} (h : 0 < qd n p) : ContinuousAt (lg K n) p :=
  continuousAt_const.add (ContinuousAt.clog (f := fun p => wd K p / bs K n)
    ((continuous_wd K).div_const _).continuousAt (Or.inl (re_div_pos K h)))

open Classical in
/-- The `n`-th quadrant map. -/
def G (n : ℕ) (p : Plane) : S := if p = 0 then s else pt K (lg K n p)

lemma G_zero (n : ℕ) : G K n 0 = s := by simp [G]
lemma G_of_ne (n : ℕ) {p : Plane} (hp : p ≠ 0) : G K n p = pt K (lg K n p) := by simp [G, hp]

lemma G_add_ht (n m : ℕ) (p : Plane) : G K (n + 2 * (K.k * m)) (hs (K.k * m) • p) = G K n p := by
  by_cases hp : p = 0
  · simp [hp, G_zero]
  have hp' : hs (K.k * m) • p ≠ 0 := by rwa [← norm_ne_zero_iff, norm_hs_smul, norm_ne_zero_iff]
  rw [G_of_ne K _ hp, G_of_ne K _ hp', lg_add_ht, pt_add_ht]

/-! ### Disjointness and covering -/

lemma InOQ.inQ' {n : ℕ} {p : Plane} (h : InOQ n p) : InQ n p := ⟨h.1.le, h.2.le⟩
lemma InOQ.ne' {n : ℕ} {p : Plane} (h : InOQ n p) : p ≠ 0 := by
  rintro rfl; simp [InOQ] at h

lemma eq_of_lg_eq {i j : ℕ} {p p' : Plane} (h : InOQ i p) (h' : InQ j p') (hp' : p' ≠ 0)
    (e : lg K i p = lg K j p') : i = j := by
  have ep : p = p' := by rw [← fl_lg K (InOQ.ne' h), e, fl_lg K hp']
  subst ep
  have a := abs_lt.1 (lg_im K (h'.qd_pos hp'))
  have b := abs_lt.1 (lg_im K ((InOQ.inQ' h).qd_pos hp'))
  rw [e] at b
  have hm := mod_eq_of_inOQ h h'
  have key : ∀ i j, i < j → i % 4 = j % 4 → (ctr K j).im - (ctr K i).im < π → False := by
    intro i j hij hm hlt
    have := (mono_ctr K).monotone (show i + 2 * 1 ≤ j by omega)
    simp only [ctr_add_ht, add_im, ht_im] at this
    push_cast at this; linarith
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (key i j hij hm (by linarith)).elim
  · exact hij
  · exact (key j i hij hm.symm (by linarith)).elim

/-- `ζ` is admissible. -/
def Ok (ζ : ℂ) : Prop := (zc K ζ).re < K.R

lemma ok_add_ht (ζ : ℂ) (m : ℕ) : Ok K (ζ + ht m) ↔ Ok K ζ := by simp [Ok, zc_re]

lemma pt_ne {ζ : ℂ} (h : Ok K ζ) : pt K ζ ≠ s := fun e => by
  have : ofC (cexp (zc K ζ)) = 0 := by
    rw [← K.zero, ← congrArg K.e e]; exact (K.e.right_inv (K.tgt_exp h)).symm
  exact exp_ne_zero _ (congrArg Invariance.toC this)

lemma G_eq_iff {n : ℕ} {p : Plane} (h : p ≠ 0 → Ok K (lg K n p)) : G K n p = s ↔ p = 0 := by
  by_cases hp : p = 0
  · simp [hp, G_zero]
  · rw [G_of_ne K n hp]; exact iff_of_false (pt_ne K (h hp)) hp

lemma k_pos : 0 < K.k := by have := K.two_le; omega

lemma aux_disj {i j m : ℕ} (hj : j < 2 * K.k) {p p' : Plane}
    (h : InOQ i p) (h' : InQ j p') (hp' : p' ≠ 0)
    (e : lg K j p' = lg K i p + ht (K.k * m)) : i = j := by
  have := eq_of_lg_eq K ((inOQ_ht i (K.k * m) p).2 h) h' hp' (by rw [lg_add_ht, e])
  rcases m with _ | m
  · simpa using this
  · have : K.k ≤ K.k * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
    omega

lemma aux_disj' {i j m : ℕ} (hi : i < 2 * K.k) {p p' : Plane}
    (h : InOQ i p) (h' : InQ j p') (hp' : p' ≠ 0)
    (e : lg K i p = lg K j p' + ht (K.k * m)) : i = j := by
  have hq : hs (K.k * m) • p' ≠ 0 := by rwa [← norm_ne_zero_iff, norm_hs_smul, norm_ne_zero_iff]
  have := eq_of_lg_eq K h ((inQ_ht j (K.k * m) p').2 h') hq (by rw [lg_add_ht, e])
  rcases m with _ | m
  · simpa using this
  · have : K.k ≤ K.k * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
    omega

lemma disj {i j : ℕ} (hi : i < 2 * K.k) (hj : j < 2 * K.k) {p p' : Plane}
    (h : InOQ i p) (h' : InQ j p') (o : Ok K (lg K i p)) (o' : p' ≠ 0 → Ok K (lg K j p'))
    (e : G K i p = G K j p') : i = j := by
  rw [G_of_ne K i (InOQ.ne' h)] at e
  by_cases hp' : p' = 0
  · rw [hp', G_zero] at e; exact absurd e (pt_ne K o)
  rw [G_of_ne K j hp'] at e
  obtain ⟨m, e | e⟩ := exists_of_pt_eq K o (o' hp') e
  exacts [aux_disj K hj h h' hp' e, aux_disj' K hi h h' hp' e]

lemma reduce (n : ℕ) (p : Plane) (h : InQ n p) :
    ∃ j < 2 * K.k, ∃ p', InQ j p' ∧ ‖p'‖ = ‖p‖ ∧ G K j p' = G K n p := by
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hn : n < 2 * K.k
    · exact ⟨n, hn, p, h, rfl, rfl⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * (K.k * 1) := ⟨n - 2 * K.k, by omega⟩
    rw [← hs_smul_smul (K.k * 1) p] at h ⊢
    rw [G_add_ht]
    rw [inQ_ht] at h
    obtain ⟨j, hj, p', h1, h2, h3⟩ := ih n' (by have := k_pos K; omega) _ h
    exact ⟨j, hj, p', h1, by simp [h2], h3⟩

lemma cover (ζ : ℂ) : ∃ j < 2 * K.k, ∃ p', InQ j p' ∧ ‖p'‖ = ‖fl K ζ‖ ∧ G K j p' = pt K ζ := by
  obtain ⟨n, hn⟩ := exists_inQ (fl K ζ)
  have hp := fl_ne K ζ
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1 ((exp_lg K (n := n) hp).trans (fl_wd K ζ))
  -- shift by `t` full turns so that `l + t` is a nonnegative multiple of `k`
  obtain ⟨t, m, htm⟩ : ∃ t m : ℕ, l + t = K.k * m := by
    have hk : (1 : ℤ) ≤ K.k := by exact_mod_cast k_pos K
    have h1 : l ≤ |l| := le_abs_self l
    have h2 : |l| ≤ K.k * |l| := le_mul_of_one_le_left (abs_nonneg l) hk
    exact ⟨(K.k * |l| - l).toNat, l.natAbs, by rw [Int.toNat_of_nonneg (by linarith)]; push_cast; ring⟩
  have e : lg K (n + 2 * (2 * t)) (fl K ζ) = ζ + ht (K.k * (2 * m)) := by
    have := lg_add_ht K n (2 * t) (fl K ζ)
    rw [hs_two_mul, one_smul] at this
    rw [this, hl, add_assoc]; congr 1
    have : (l : ℂ) + t = K.k * m := by exact_mod_cast htm
    simp only [ht]; push_cast
    linear_combination (2 * π * I) * this
  have hn' : InQ (n + 2 * (2 * t)) (fl K ζ) := by
    simpa [hs_two_mul] using (inQ_ht n (2 * t) _).2 hn
  obtain ⟨j, hj, p', h1, h2, h3⟩ := reduce K _ _ hn'
  exact ⟨j, hj, p', h1, h2, by rw [h3, G_of_ne K _ hp, e, pt_add_ht]⟩

/-! ### Sizes -/

lemma norm_le_l1' (p : Plane) : ‖p‖ ≤ l1 1 1 p := by
  rw [Prod.norm_def]; simp only [l1, Real.norm_eq_abs, one_mul]
  exact max_le (by linarith [abs_nonneg p.2]) (by linarith [abs_nonneg p.1])

lemma l1_le_norm' (p : Plane) : l1 1 1 p ≤ 2 * ‖p‖ := by
  have := norm_fst_le p; have := norm_snd_le p
  simp only [l1, Real.norm_eq_abs] at *; linarith

lemma exists_cmp : ∃ C > 0, ∀ p : Plane, ‖p‖ ≤ C * ‖wd K p‖ ∧ ‖wd K p‖ ≤ C * ‖p‖ := by
  obtain ⟨C, hC, h⟩ := exists_l1_act one_pos one_pos K.det.ne'
  refine ⟨2 * C, by positivity, fun p => ?_⟩
  obtain ⟨h1, h2⟩ := h (wd K p)
  rw [wd_fl] at h1 h2
  have := norm_le_l1' p; have := l1_le_norm' p
  constructor <;> nlinarith [norm_nonneg (wd K p)]

/-- The flat size of a point of the cone chart. -/
def nw (w : ℂ) : ℝ := ‖act K.L (ofC (cexp (K.q * Complex.log w)))‖

lemma nw_exp (ζ : ℂ) : nw K (cexp (zc K ζ)) = ‖fl K ζ‖ := by
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1 (Complex.exp_log (exp_ne_zero (zc K ζ)))
  have : (K.q : ℂ) * Complex.log (cexp (zc K ζ)) = ζ + l * (K.k * π * I) := by
    rw [hl, mul_add, q_mul_zc]; simp [Cone.q]; ring
  rw [nw, this]
  obtain ⟨m, rfl | rfl⟩ := l.eq_nat_or_neg
  · have : ζ + ((m : ℤ) : ℂ) * (K.k * π * I) = ζ + ht (K.k * m) := by simp [ht]; ring
    rw [this]; exact (congrArg norm (fl_add_ht K ζ _)).trans (norm_hs_smul _ _)
  · have e : ζ = ζ + ((-(m : ℤ) : ℤ) : ℂ) * (K.k * π * I) + ht (K.k * m) := by simp [ht]; ring
    conv_rhs => rw [e, fl_add_ht, norm_hs_smul]
    rfl

lemma norm_wd_exp (ζ : ℂ) : ‖wd K (fl K ζ)‖ = K.rad (cexp (zc K ζ)) := by
  rw [fl_wd, K.rad_exp, Cone.dv, q_mul_zc]

lemma exists_zc {w : ℂ} (hw : w ≠ 0) : ∃ ζ, cexp (zc K ζ) = w :=
  ⟨K.q * Complex.log w, by rw [zc, mul_div_cancel_left₀ _ (q_ne K), Complex.exp_log hw]⟩

/-- The chart coordinate of a surface point. -/
def cw (x : S) : ℂ := Invariance.toC (K.e x)

lemma cw_pt {ζ : ℂ} (h : Ok K ζ) : cw K (pt K ζ) = cexp (zc K ζ) := by
  rw [cw, pt, Cone.at', K.e.right_inv (K.tgt_exp h)]; rfl

lemma pt_src {ζ : ℂ} (h : Ok K ζ) : pt K ζ ∈ K.e.source := K.e.map_target (K.tgt_exp h)

lemma pt_of_cw {x : S} (hx : x ∈ K.e.source) {ζ : ℂ} (h : cexp (zc K ζ) = cw K x) :
    pt K ζ = x := by
  rw [pt, Cone.at', h, cw, ofC_toC, K.e.left_inv hx]

lemma ok_iff (ζ : ℂ) : Ok K ζ ↔ ‖cexp (zc K ζ)‖ < Real.exp K.R := by
  rw [Ok, Complex.norm_exp, Real.exp_lt_exp]

/-- The open set of points of flat size less than `r` about `s`. -/
def disc (r : ℝ) : Set S := {x | x ∈ K.e.source ∧ ‖cw K x‖ < Real.exp K.R ∧
  (cw K x = 0 ∨ nw K (cw K x) < r)}

lemma cw_self : cw K s = 0 := by rw [cw, K.zero]; rfl

lemma self_mem_disc (r : ℝ) : s ∈ disc K r :=
  ⟨K.mem, by rw [cw_self]; simpa using Real.exp_pos _, Or.inl (cw_self K)⟩

lemma mem_disc {r : ℝ} {x : S} : x ∈ disc K r ↔ x = s ∨ ∃ ζ, Ok K ζ ∧ ‖fl K ζ‖ < r ∧ pt K ζ = x := by
  constructor
  · rintro ⟨hx, hw, h | h⟩
    · left; exact K.e.injOn hx K.mem (by rw [K.zero]; exact congrArg ofC h)
    by_cases h0 : cw K x = 0
    · left; exact K.e.injOn hx K.mem (by rw [K.zero]; exact congrArg ofC h0)
    obtain ⟨ζ, hζ⟩ := exists_zc K h0
    exact Or.inr ⟨ζ, (ok_iff K ζ).2 (hζ ▸ hw), by rwa [← nw_exp, hζ], pt_of_cw K hx hζ⟩
  · rintro (rfl | ⟨ζ, o, h, rfl⟩)
    · exact self_mem_disc K r
    · exact ⟨pt_src K o, by rw [cw_pt K o]; exact (ok_iff K ζ).1 o,
        Or.inr (by rwa [cw_pt K o, nw_exp])⟩

lemma pt_mem_disc {r : ℝ} {ζ : ℂ} (o : Ok K ζ) : pt K ζ ∈ disc K r ↔ ‖fl K ζ‖ < r := by
  rw [disc, mem_ofPred_eq, cw_pt K o, nw_exp]
  simp [pt_src K o, (ok_iff K ζ).1 o, Complex.exp_ne_zero]

/-- A bound `M` such that every point of flat size at most `M` is admissible and lies in `N`. -/
def Small (N : Set S) (M : ℝ) : Prop :=
  ∀ ζ, ‖fl K ζ‖ ≤ M → Ok K ζ ∧ pt K ζ ∈ N

lemma exists_small {N : Set S} (hN : N ∈ 𝓝 s) : ∃ M > 0, Small K N M := by
  obtain ⟨C, hC, hcmp⟩ := exists_cmp K
  have h1 : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < Real.exp K.R ∧ K.e.symm (ofC w) ∈ N := by
    have := chart_tendsto_symm K.e K.mem hN
    rw [K.zero] at this
    exact ((continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simpa using Real.exp_pos K.R))).and
      ((continuous_ofC.tendsto 0).eventually this)
  obtain ⟨δ, hδ, h⟩ := nhds_basis_closedBall.mem_iff.1 h1
  have hR : 0 < δ ^ K.q := Real.rpow_pos_of_pos hδ _
  refine ⟨δ ^ K.q / C, by positivity, fun ζ hζ => ?_⟩
  have : K.rad (cexp (zc K ζ)) ≤ δ ^ K.q := by
    rw [← norm_wd_exp]
    rw [le_div_iff₀' hC] at hζ
    exact (hcmp _).2.trans hζ
  rw [K.rad_le_iff hδ.le] at this
  obtain ⟨a, b⟩ := h (show cexp (zc K ζ) ∈ closedBall 0 δ by simpa using this)
  exact ⟨(ok_iff K ζ).2 a, b⟩

lemma Small.mono {N : Set S} {M M' : ℝ} (h : Small K N M) (hM : M' ≤ M) : Small K N M' :=
  fun ζ hζ => h ζ (hζ.trans hM)

lemma continuousAt_cw {x : S} (hx : x ∈ K.e.source) : ContinuousAt (cw K) x :=
  continuous_toC.continuousAt.comp (K.e.continuousAt hx)

lemma isOpen_disc {r : ℝ} (hr : 0 < r) : IsOpen (disc K r) := by
  obtain ⟨C, hC, hcmp⟩ := exists_cmp K
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hw, h⟩ => ?_
  have hc := continuousAt_cw K hx
  have h3 : ∀ᶠ y in 𝓝 x, cw K y = 0 ∨ nw K (cw K y) < r := by
    by_cases h0 : cw K x = 0
    · have : ∀ᶠ y in 𝓝 x, C * K.rad (cw K y) < r := by
        refine ((continuous_const.mul K.continuous_rad).continuousAt.comp hc).eventually
          (gt_mem_nhds ?_)
        simpa [h0, K.rad_zero] using hr
      refine this.mono fun y hy => or_iff_not_imp_left.2 fun hy0 => ?_
      obtain ⟨ζ, hζ⟩ := exists_zc K hy0
      rw [← hζ, nw_exp]
      rw [← hζ, ← norm_wd_exp] at hy
      exact (hcmp _).1.trans_lt hy
    · have h' := h.resolve_left h0
      obtain ⟨ζ, hζ⟩ := exists_zc K h0
      let f : ℂ → ℝ := fun w => ‖fl K (K.q * blog (zc K ζ) w)‖
      have hf : ∀ w, w ≠ 0 → f w = nw K w := fun w hw => by
        have : zc K (K.q * blog (zc K ζ) w) = blog (zc K ζ) w := mul_div_cancel_left₀ _ (q_ne K)
        have h2 := nw_exp K (K.q * blog (zc K ζ) w)
        rw [this, exp_blog _ hw] at h2
        exact h2.symm
      have hfc : ContinuousAt f (cw K x) := by
        rw [← hζ]
        have hfl : Continuous fun ζ : ℂ => ‖fl K (K.q * ζ)‖ := by unfold fl act; fun_prop
        have hb : ContinuousAt (blog (zc K ζ)) (cexp (zc K ζ)) := by
          rw [ContinuousAt, blog_exp]; exact tendsto_blog _
        exact hfl.continuousAt.comp hb
      have : ∀ᶠ y in 𝓝 x, f (cw K y) < r :=
        (hfc.tendsto.comp hc.tendsto).eventually (gt_mem_nhds (show f (cw K x) < r by rwa [hf _ h0]))
      exact this.mono fun y hy => or_iff_not_imp_left.2 fun hy0 => hf _ hy0 ▸ hy
  filter_upwards [K.e.open_source.mem_nhds hx,
    (continuous_norm.continuousAt.comp hc).eventually (gt_mem_nhds hw), h3] with y a b c
  exact ⟨a, b, c⟩

/-! ### Regularity of the quadrant maps -/

lemma ok_lg {N : Set S} {M : ℝ} (hM : Small K N M) (n : ℕ) {p : Plane} (hp : p ≠ 0)
    (h : ‖p‖ ≤ M) : Ok K (lg K n p) := (hM _ (by rwa [fl_lg K hp])).1

lemma G_mem {N : Set S} {M : ℝ} (hM : Small K N M) (hs' : s ∈ N) (n : ℕ) {p : Plane}
    (h : ‖p‖ ≤ M) : G K n p ∈ N := by
  by_cases hp : p = 0
  · rwa [hp, G_zero]
  · rw [G_of_ne K n hp]; exact (hM _ (by rwa [fl_lg K hp])).2

lemma G_mem_disc {N : Set S} {M r : ℝ} (hM : Small K N M) (hr : 0 < r) (n : ℕ) {p : Plane}
    (h : ‖p‖ ≤ M) : G K n p ∈ disc K r ↔ ‖p‖ < r := by
  by_cases hp : p = 0
  · rw [hp, G_zero]; simp [self_mem_disc, hr]
  · rw [G_of_ne K n hp, pt_mem_disc K (ok_lg K hM n hp h), fl_lg K hp]

lemma continuous_qd (n : ℕ) : Continuous (qd n) := by unfold qd; fun_prop

lemma flatAt_G {n : ℕ} {p : Plane} (h : 0 < qd n p) (o : Ok K (lg K n p)) :
    FlatAt F (G K n) p := by
  obtain ⟨c, hc, -, ε, t, hε, hev⟩ := K.loc' o
  obtain ⟨b, rfl⟩ := exists_sgn hε
  have hz : Continuous (zc K) := by unfold zc; fun_prop
  refine ⟨c, hc, ⟨b, t⟩, ?_⟩
  filter_upwards [(hz.continuousAt.comp (continuousAt_lg K h)).eventually hev,
    (continuous_qd n).continuousAt.eventually (lt_mem_nhds h)] with q h1 h2
  have hq := ne_of_qd h2
  rw [G_of_ne K n hq]
  refine ⟨h1.1, ?_⟩
  have : c (pt K (lg K n q)) = sgn b • K.g (zc K (lg K n q)) + t := h1.2
  rw [this, g_zc, fl_lg K hq]; rfl

lemma continuousAt_G_zero (n : ℕ) : ContinuousAt (G K n) 0 := by
  rw [ContinuousAt, G_zero]
  refine Filter.tendsto_def.2 fun N hN => ?_
  obtain ⟨M, hM, h⟩ := exists_small K hN
  filter_upwards [closedBall_mem_nhds (0 : Plane) hM] with p hp
  exact G_mem K h (mem_of_mem_nhds hN) n (mem_closedBall_zero_iff.1 hp)

lemma injOn_G {N : Set S} {M : ℝ} (hM : Small K N M) (n : ℕ) :
    InjOn (G K n) {p | ‖p‖ ≤ M ∧ (p = 0 ∨ 0 < qd n p)} := by
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ e
  have o1 := fun h => ok_lg K hM n h hp
  have o2 := fun h => ok_lg K hM n h hq
  by_cases a : p = 0
  · rw [a, G_zero] at e; rw [a, (G_eq_iff K o2).1 e.symm]
  by_cases b : q = 0
  · rw [b, G_zero] at e; exact absurd ((G_eq_iff K o1).1 e) a
  have a' := abs_lt.1 (lg_im K (hp'.resolve_left a))
  have b' := abs_lt.1 (lg_im K (hq'.resolve_left b))
  rw [G_of_ne K n a, G_of_ne K n b] at e
  obtain ⟨m, e | e⟩ := exists_of_pt_eq K (o1 a) (o2 b) e <;>
  · rcases m with _ | m
    · simp only [mul_zero, ht_zero, add_zero] at e
      rw [← fl_lg K (n := n) a, ← fl_lg K (n := n) b, e]
    · have hk : (1 : ℝ) ≤ (K.k * (m + 1) : ℕ) := by
        exact_mod_cast Nat.mul_pos (k_pos K) (Nat.succ_pos m)
      have := congrArg Complex.im e
      rw [add_im, ht_im] at this
      nlinarith [pi_pos]

end Star

end
end Fried.Stretch
