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

public import GapLabelling.Sobolev.Gram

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

/-! ### Primitives of nonnegative functions -/

theorem cum_mono_of_nonneg {a : Bf} (ha : ∀ t, 0 ≤ a t) {x y : ℝ} (hxy : x ≤ y) :
    cum a x ≤ cum a y := by
  rw [← Bf.I_cut, ← Bf.I_cut]
  refine Bf.I_mono fun t _ => ?_
  simp only [Bf.cut_apply]; split_ifs with h1 h2 h2 <;> try simp [ha t]
  exact absurd (h1.trans_le hxy) h2

theorem cum_nonneg' {a : Bf} (ha : ∀ t, 0 ≤ a t) (x : ℝ) : 0 ≤ cum a x := by
  rw [← Bf.I_cut]; exact Bf.I_nonneg fun t _ => by rw [Bf.cut_apply]; split_ifs <;> simp [ha t]

theorem cum_le_I {a : Bf} (ha : ∀ t, 0 ≤ a t) (x : ℝ) : cum a x ≤ a.I := by
  rw [← Bf.I_cut]; exact Bf.I_mono fun t _ => by rw [Bf.cut_apply]; split_ifs <;> simp [ha t]

/-! ### The grid -/

/-- The grid point `i / N`. -/
def pt (N i : ℕ) : ℝ := i / N

/-- Indicator of the `i`-th interval. -/
def box (N i : ℕ) : Bf := Bf.ind (Ico (pt N i) (pt N (i + 1))) measurableSet_Ico

theorem box_apply (N i : ℕ) (x : ℝ) :
    box N i x = if pt N i ≤ x ∧ x < pt N (i + 1) then 1 else 0 := by
  simp [box, Bf.ind_apply, indicator_apply]

theorem box_nonneg (N i : ℕ) (x : ℝ) : 0 ≤ box N i x := by rw [box_apply]; split_ifs <;> simp

/-- Indicator of `[0, i/N)`. -/
def pre (N i : ℕ) : Bf := if N ≤ i then o1 else o1.cut (pt N i)

theorem pre_apply (N i : ℕ) (x : ℝ) : pre N i x = if N ≤ i ∨ x < pt N i then 1 else 0 := by
  unfold pre
  by_cases h : N ≤ i
  · simp [h]
  · simp [h, Bf.cut_apply]

theorem I_congr_Ico {a b : Bf} (h : ∀ x ∈ Ico (0 : ℝ) 1, a x = b x) : a.I = b.I :=
  integral_congr_ae (by
    filter_upwards [ae_mu1, ae_ne_mu1 1] with x hx h1 using h x ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩)

/-- The ramp over the `i`-th interval. -/
def rp (N i : ℕ) : Prof := mk' 0 ((box N i).smul N)

theorem rp_d (N i : ℕ) (x : ℝ) : (rp N i).d x = N * box N i x := rfl

theorem rp_d_nonneg (N i : ℕ) (x : ℝ) : 0 ≤ (rp N i).d x :=
  mul_nonneg (Nat.cast_nonneg _) (box_nonneg _ _ _)

theorem rp_v (N i : ℕ) (x : ℝ) : (rp N i).v x = cum (rp N i).d x := zero_add _

/-- `stp N i` rises from `0` to `1` over the interval before `pt N i`. -/
def stp (N i : ℕ) : Prof :=
  if i = 0 then const 1 else if i ≤ N then rp N (i - 1) else const 0

/-- The tent at `pt N i`. -/
def tt (N i : ℕ) : Prof := stp N i - stp N (i + 1)

theorem stp_zero (N : ℕ) : stp N 0 = const 1 := rfl
theorem stp_succ {N i : ℕ} (hi : i < N) : stp N (i + 1) = rp N i := by simp [stp, Nat.succ_le_of_lt hi]
theorem stp_last (N : ℕ) : stp N (N + 1) = const 0 := by simp [stp]

theorem tt_v (N i : ℕ) (x : ℝ) : (tt N i).v x = (stp N i).v x - (stp N (i + 1)).v x := sub_v _ _ _
theorem tt_d (N i : ℕ) (x : ℝ) : (tt N i).d x = (stp N i).d x - (stp N (i + 1)).d x := sub_d _ _ _

section
variable {N : ℕ} [NeZero N]

theorem N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)

theorem pt_zero : pt N 0 = 0 := by simp [pt]
theorem pt_self : pt N N = 1 := div_self N_pos.ne'
theorem pt_succ (i : ℕ) : pt N (i + 1) = pt N i + 1 / N := by simp [pt, add_div]
theorem pt_mono {i j : ℕ} (h : i ≤ j) : pt N i ≤ pt N j :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 h) N_pos.le
theorem pt_nonneg (i : ℕ) : 0 ≤ pt N i := by unfold pt; positivity
theorem pt_le_one {i : ℕ} (h : i ≤ N) : pt N i ≤ 1 := (pt_mono h).trans pt_self.le

theorem I_box {i : ℕ} (hi : i < N) : (box N i).I = 1 / N := by
  change ∫ x, (Ico (pt N i) (pt N (i + 1))).indicator (fun _ => (1 : ℝ)) x ∂mu1 = _
  rw [integral_indicator measurableSet_Ico, mu1, Measure.restrict_restrict measurableSet_Ico,
    Set.inter_eq_left.2 (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc (pt_nonneg i) (pt_le_one hi)))]
  simp [measureReal_def, pt_succ]

theorem rp_v_of_le {i : ℕ} {x : ℝ} (hx : x ≤ pt N i) : (rp N i).v x = 0 := by
  rw [rp_v, ← Bf.I_cut, ← Bf.I_const 0]
  exact Bf.I_congr fun t _ => by
    rw [Bf.cut_apply, rp_d, box_apply]; split_ifs with h1 h2 <;> simp
    linarith [h2.1]

theorem rp_v_of_ge {i : ℕ} (hi : i < N) {x : ℝ} (hx : pt N (i + 1) ≤ x) : (rp N i).v x = 1 := by
  rw [rp_v, ← Bf.I_cut, Bf.I_congr (b := (box N i).smul N) fun t _ => ?_, Bf.I_smul, I_box hi]
  · field_simp [N_pos (N := N) |>.ne']
  · rw [Bf.cut_apply, rp_d, Bf.smul_apply, box_apply]; split_ifs with h1 h2 h2 <;> simp
    linarith [h2.2]

theorem rp_v_mem {i : ℕ} (hi : i < N) (x : ℝ) : 0 ≤ (rp N i).v x ∧ (rp N i).v x ≤ 1 := by
  rw [rp_v]
  refine ⟨cum_nonneg' (rp_d_nonneg N i) x, (cum_le_I (rp_d_nonneg N i) x).trans_eq ?_⟩
  change ((box N i).smul N).I = 1
  rw [Bf.I_smul, I_box hi]; field_simp [N_pos (N := N) |>.ne']

theorem I_box_rp {i : ℕ} (hi : i < N) : (box N i * (rp N i).v).I = 1 / (2 * N) := by
  have h := parts (rp N i) (rp N i)
  have e : ((rp N i).d * (rp N i).v).I = N * (box N i * (rp N i).v).I := by
    rw [← Bf.I_smul]
    exact Bf.I_congr fun x _ => by simp only [Bf.mul_apply, Bf.smul_apply, rp_d]; ring
  rw [rp_v_of_ge hi (pt_le_one hi), rp_v_of_le (pt_nonneg i), Bf.mul_comm' (rp N i).v, e] at h
  have := N_pos (N := N)
  field_simp; linarith

theorem stp_v_of_ge {i : ℕ} (hi : i ≤ N) {x : ℝ} (hx : pt N i ≤ x) : (stp N i).v x = 1 := by
  rcases i with _ | i
  · rfl
  · rw [stp_succ hi]; exact rp_v_of_ge hi hx

theorem stp_v_of_le {i : ℕ} {x : ℝ} (hx : x ≤ pt N i) : (stp N (i + 1)).v x = 0 := by
  by_cases hi : i < N
  · rw [stp_succ hi]; exact rp_v_of_le hx
  · simp [stp, show ¬ i + 1 ≤ N by omega]

theorem stp_v_mem (i : ℕ) (x : ℝ) : 0 ≤ (stp N i).v x ∧ (stp N i).v x ≤ 1 := by
  rcases i with _ | i
  · simp [stp_zero]
  · by_cases hi : i < N
    · rw [stp_succ hi]; exact rp_v_mem hi x
    · simp [stp, show ¬ i + 1 ≤ N by omega]

theorem tt_v_mem {i : ℕ} (hi : i ≤ N) (x : ℝ) : 0 ≤ (tt N i).v x ∧ (tt N i).v x ≤ 1 := by
  rw [tt_v]
  have h1 := stp_v_mem (N := N) i x
  have h2 := stp_v_mem (N := N) (i + 1) x
  rcases le_total x (pt N i) with h | h
  · rw [stp_v_of_le h]; constructor <;> linarith
  · rw [stp_v_of_ge hi h]; constructor <;> linarith

theorem sum_tt (x : ℝ) : ∑ i ∈ range (N + 1), (tt N i).v x = 1 := by
  simp only [tt_v]
  rw [sum_range_sub' (fun i => (stp N i).v x), stp_zero, stp_last]; simp

theorem tt_v_zero {i : ℕ} (hi : i ≤ N) : (tt N i).v 0 = if i = 0 then 1 else 0 := by
  rw [tt_v, stp_v_of_le (pt_nonneg i)]
  rcases i with _ | i
  · simp [stp_zero]
  · rw [stp_v_of_le (pt_nonneg i)]; simp

theorem tt_v_one {i : ℕ} (hi : i ≤ N) : (tt N i).v 1 = if i = N then 1 else 0 := by
  rw [tt_v, stp_v_of_ge hi (pt_le_one hi)]
  split_ifs with h
  · subst h; rw [stp_last]; simp
  · rw [stp_v_of_ge (by omega) (pt_le_one (by omega))]; simp

/-- Integral of a tent over an interval of the grid. -/
theorem I_box_tt {m j : ℕ} (hm : m < N) (hj : j ≤ N) :
    (box N m * (tt N j).v).I = if j = m ∨ j = m + 1 then 1 / (2 * (N : ℝ)) else 0 := by
  have on : ∀ (a b : Bf), (∀ x, pt N m ≤ x → x < pt N (m + 1) → a x = b x) →
      (box N m * a).I = (box N m * b).I := fun a b h => Bf.I_congr fun x _ => by
    simp only [Bf.mul_apply, box_apply]; split_ifs with hx
    · rw [h x hx.1 hx.2]
    · simp
  rw [show box N m * (tt N j).v =
      box N m * (stp N j).v - box N m * (stp N (j + 1)).v by
    ext x; simp only [Bf.mul_apply, Bf.sub_apply, tt_v]; ring, Bf.I_sub]
  have one : ∀ i ≤ m, (box N m * (stp N i).v).I = 1 / N := fun i hi => by
    rw [on _ o1 fun x hx _ => stp_v_of_ge (by omega) ((pt_mono hi).trans hx), mul_o1, I_box hm]
  have zero : ∀ i, m + 1 ≤ i → (box N m * (stp N (i + 1)).v).I = 0 := fun i hi => by
    rw [on _ (Bf.const 0) fun x _ hx => stp_v_of_le (hx.le.trans (pt_mono hi)),
      show box N m * Bf.const 0 = Bf.const 0 by ext; simp, Bf.I_const]
  have half : (box N m * (stp N (m + 1)).v).I = 1 / (2 * N) := by rw [stp_succ hm, I_box_rp hm]
  have hN := N_pos (N := N)
  rcases lt_trichotomy j m with h | rfl | h
  · rw [one j h.le, one (j + 1) h, ite_eq_right (by omega)]; simp
  · rw [one j le_rfl, half, ite_eq_left (Or.inl rfl)]; field_simp; ring
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
    · rw [half, zero (m + 1) (by omega), ite_eq_left (Or.inr rfl)]; simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [zero j (by omega), zero (j + 1) (by omega), ite_eq_right (by omega)]; simp

theorem sum_box (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ i ∈ range k, box N i x = if x < pt N k then 1 else 0 := by
  induction k with
  | zero => simp [pt_zero, not_lt.2 hx]
  | succ k ih =>
    rw [sum_range_succ, ih, box_apply]
    have := pt_mono (N := N) (Nat.le_succ k)
    split_ifs <;> simp_all <;> linarith

theorem pre_apply' {k : ℕ} (hk : k ≤ N) {x : ℝ} (hx : x < 1) :
    pre N k x = if x < pt N k then 1 else 0 := by
  rw [pre_apply]
  rcases hk.eq_or_lt with rfl | h
  · simp [pt_self, hx]
  · simp [not_le.2 h]

theorem I_pre_mul {k : ℕ} (hk : k ≤ N) (a : Bf) :
    (pre N k * a).I = ∑ i ∈ range k, (box N i * a).I := by
  simp only [Bf.I]
  rw [← integral_finsetSum _ fun i _ => (box N i * a).integrable]
  refine integral_congr_ae ?_
  filter_upwards [ae_mu1, ae_ne_mu1 1] with x hx h1
  simp only [Bf.mul_apply, ← sum_mul, sum_box k x hx.1, pre_apply' hk (lt_of_le_of_ne hx.2 h1)]

theorem I_pre_box {k i : ℕ} (hk : k ≤ N) (hi : i < N) :
    (pre N k * box N i).I = if i < k then 1 / (N : ℝ) else 0 := by
  split_ifs with h
  · rw [← I_box hi]
    exact I_congr_Ico fun x hx => by
      simp only [Bf.mul_apply, pre_apply' hk hx.2, box_apply]
      have := pt_mono (N := N) (Nat.succ_le_of_lt h)
      split_ifs <;> simp_all <;> linarith
  · rw [← Bf.I_const 0]
    exact I_congr_Ico fun x hx => by
      simp only [Bf.mul_apply, pre_apply' hk hx.2, box_apply]
      have := pt_mono (N := N) (not_lt.1 h)
      split_ifs <;> simp_all <;> linarith

/-- Pairing coefficients on nodes with a prefix. -/
theorem sum_pre_tt {l : ℕ} (hl : l ≤ N) (c : ℕ → ℂ) :
    ∑ j ∈ range (N + 1), c j * (pre N l * (tt N j).v).I =
      ∑ m ∈ range l, (c m + c (m + 1)) / (2 * N) := by
  simp only [I_pre_mul hl, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm : m < N := (Finset.mem_range.1 hm).trans_le hl
  rw [sum_congr rfl fun j hj => by rw [I_box_tt hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]]
  have : ∀ j, c j * ((if j = m ∨ j = m + 1 then 1 / (2 * (N : ℝ)) else 0 : ℝ) : ℂ) =
      (if m = j then c j / (2 * N) else 0) + if m + 1 = j then c j / (2 * N) else 0 := fun j => by
    by_cases h1 : m = j
    · subst h1; simp [div_eq_mul_inv]
    · by_cases h2 : m + 1 = j
      · subst h2; simp [div_eq_mul_inv]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp only [this, sum_add_distrib, sum_ite_eq, Finset.mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]; ring

/-! ### Families -/

theorem fam_box : Fam (range N) (box N) (1 * (1 / N)) :=
  Fam.of_sum zero_le_one (fun i _ x _ => box_nonneg _ _ _)
    (fun x hx => by rw [sum_box N x hx.1]; split_ifs <;> simp)
    fun i hi => (I_box (Finset.mem_range.1 hi)).le

theorem fam_rp : Fam (range N) (fun i => (rp N i).d) (N * 1) :=
  Fam.of_sum N_pos.le (fun i _ x _ => rp_d_nonneg _ _ _)
    (fun x hx => by
      simp only [rp_d, ← mul_sum, sum_box N x hx.1]; split_ifs <;> simp)
    fun i hi => by
      change ((box N i).smul N).I ≤ 1
      rw [Bf.I_smul, I_box (Finset.mem_range.1 hi)]; field_simp [N_pos (N := N) |>.ne']; rfl

theorem I_tt_le {i : ℕ} (hi : i ≤ N) : (tt N i).v.I ≤ 1 / N := by
  rw [← o1_mul (tt N i).v, show o1 = pre N N by simp [pre], I_pre_mul le_rfl]
  rw [sum_congr rfl fun m hm => I_box_tt (Finset.mem_range.1 hm) hi, ← sum_filter, sum_const,
    nsmul_eq_mul]
  have : ((range N).filter fun m => i = m ∨ i = m + 1).card ≤ 2 :=
    (Finset.card_le_card (t := {i, i - 1}) fun m hm => by
      simp only [mem_filter, Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega).trans card_le_two
  have hN := N_pos (N := N)
  calc _ ≤ (2 : ℝ) * (1 / (2 * N)) := by gcongr; exact_mod_cast this
    _ = _ := by field_simp

theorem fam_tt : Fam (range (N + 1)) (fun i => (tt N i).v) (1 * (1 / N)) :=
  Fam.of_sum zero_le_one (fun i hi x _ => (tt_v_mem (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) x).1)
    (fun x _ => (sum_tt x).le) fun i hi => I_tt_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

end
end
end GapLabelling.Sobolev
end
