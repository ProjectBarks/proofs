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

public import CriticalFPP.Passage

/-!
# The lattice theorem

Logarithmic bounds with explicit constants, the Borel–Cantelli steps, and the assembly of the
lattice theorem.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section Fin1
variable {d : ℕ}

lemma bd_ne (hd : 2 ≤ d) (n : ℕ) : ∃ y ∈ boundary d n, supNorm y ≤ n := by
  have : supNorm (ax (i0 hd, true) n) = n := by
    refine le_antisymm (supNorm_le.2 fun i => ?_) ?_
    · unfold ax; split_ifs <;> simp [sg]
    · simpa [ax, sg] using le_supNorm (ax (i0 hd, true) n) (i0 hd)
  exact ⟨_, this, this.le⟩

lemma bd_nonempty (hd : 2 ≤ d) (n : ℕ) : (boundary d n).Nonempty :=
  let ⟨y, hy, _⟩ := bd_ne hd n; ⟨y, hy⟩

lemma oneArm_eq (hd : 2 ≤ d) (n : ℕ) : oneArm d n = u d (pc d) n := by
  refine Pb_congr _ fun ω => ?_
  change latticeTime ω _ = 0 ↔ _
  rw [← Nat.le_zero, lt_le_iff (bd_nonempty hd n)]
  constructor
  · rintro ⟨y, hy, c, hc, hp⟩
    exact Arm.of_rch (rch_of_path0 hp (Nat.le_zero.1 hc)) (by rw [sub_zero]; exact ge_of_eq hy)
  · rintro ⟨y, _, hy, hr⟩
    rw [sub_zero] at hy
    exact ⟨y, hy, 0, le_rfl, hr.toPath⟩

lemma path_cross {st : Site d → Site d → ℕ → Prop} (hst : ∀ x y c, st x y c → Adj x y)
    {n : ℕ} {x y : Site d} {c : ℕ} (h : Path st x y c) (hx : supNorm x ≤ n) (hy : n ≤ supNorm y) :
    ∃ z, supNorm z = n ∧ ∃ c' ≤ c, Path st x z c' := by
  induction h with
  | nil x => exact ⟨x, le_antisymm hx hy, 0, le_rfl, Path.nil x⟩
  | @cons x w y a c hs _ ih =>
    rcases hx.eq_or_lt with e | hlt
    · exact ⟨x, e, 0, Nat.zero_le _, Path.nil x⟩
    · obtain ⟨z, hz, c', hc', hp⟩ := ih ((supNorm_adj (hst _ _ _ hs)).trans hlt) hy
      exact ⟨z, hz, a + c', by omega, Path.cons hs hp⟩

lemma boxTime_mono (hd : 2 ≤ d) (ω : Config d) : Monotone fun n => boxTime n ω := by
  intro n m hnm
  obtain ⟨y, hy, c, hc, hp⟩ := (lt_le_iff (bd_nonempty hd m) ω _).1 le_rfl
  obtain ⟨z, hz, c', hc', hp'⟩ := path_cross (fun _ _ _ h => h.1) hp (by simp)
    (le_of_le_of_eq hnm (Eq.symm hy))
  exact (lt_le_iff (bd_nonempty hd n) ω _).2 ⟨z, hz, c', hc'.trans hc, hp'⟩

lemma pc_mem (hd : 2 ≤ d) : 0 < pc d ∧ pc d ≤ 1 := ⟨(pc_spec hd).1, (pc_spec hd).2.1.le⟩

lemma box_gen (hd : 2 ≤ d) (n : ℕ) :
    0 < oneArm d n ∧ GenB (pm (Edge d) (pc d)) (boxTime n) (oneArm d n) := lt_gen (pc_mem hd) (bd_ne hd n)

lemma site_gen (hd : 2 ≤ d) (x : Site d) :
    0 < twoPoint x ∧ GenB (pm (Edge d) (pc d)) (siteTime x) (twoPoint x) :=
  lt_gen (A := {x}) (pc_mem hd) ⟨x, rfl, le_rfl⟩

lemma half_lt_log {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ log n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [log_two_gt_d9, log_le_log two_pos this]

/-- The additive constant for the one-arm bound. -/
def C1 (d : ℕ) : ℝ := log (2 * d * 6 ^ d)

lemma arm_log (hd : 2 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    -log (oneArm d n) ≤ ((d : ℝ) - 1) / 2 * log n + C1 d := by
  have hp := pc_mem hd
  have h := one_arm ⟨hp.1.le, hp.2⟩ n ((pc_spec hd).2.2 _)
  rw [← oneArm_eq hd] at h
  have hg := (box_gen hd n).1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : ((2 * d * (2 * (2 * n + 1) + 1) ^ (d - 1) : ℕ) : ℝ) ≤
      2 * d * 6 ^ d * (n : ℝ) ^ (d - 1) := by
    have : 2 * d * (2 * (2 * n + 1) + 1) ^ (d - 1) ≤ 2 * d * 6 ^ d * n ^ (d - 1) := by
      rw [mul_assoc (2 * d)]
      refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (show _ ≤ 6 * n by omega) _).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    exact_mod_cast this
  have h3 := log_nonneg (h.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    log_pow, Nat.cast_sub (by omega)] at h3
  have h4 : 0 ≤ C1 d := log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by norm_num)))
  unfold C1 at *
  push_cast at h3
  linarith

/-- The multiplicative constant for the two-point bound. -/
def C2 (d : ℕ) : ℝ := 2 * (d * (-log (pc d) + 2 * log (2 * d * 3 ^ d))) + 2 * d * d

lemma site_log (hd : 2 ≤ d) {n : ℕ} (hn : 2 ≤ n) {x : Site d} (hx : supNorm x ≤ n) :
    -log (twoPoint x) ≤ C2 d * log n := by
  have hp := pc_mem hd
  have hp0 := hp.1
  obtain ⟨U, hU⟩ := good_all hd ⟨hp.1.le, hp.2⟩ (pc_spec hd).2.2 (by omega) hx
  have hK := one_le_KK hd (n := n) (by omega)
  have hpos : 0 < (pc d * (1 / KK d n) ^ 2) ^ d := by positivity
  have hle : (pc d * (1 / KK d n) ^ 2) ^ d ≤ twoPoint x := hU.trans (Pb_mono _ fun ω h =>
    Nat.le_zero.1 ((lt_le_iff (Set.singleton_nonempty x) ω 0).2 ⟨x, rfl, 0, le_rfl, h.toPath⟩))
  have h1 := log_le_log hpos hle
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hKe : log (KK d n) = log (2 * d * 3 ^ d) + d * log n := by
    rw [KK, mul_pow, ← mul_assoc, log_mul (by positivity) (by positivity), log_pow (n : ℝ)]
  rw [log_pow, log_mul hp0.ne' (by positivity), log_pow, one_div, log_inv, hKe] at h1
  have h2 : 0 ≤ -log (pc d) := neg_nonneg.2 (log_nonpos hp0.le hp.2)
  have h3 : 0 ≤ log (2 * d * 3 ^ d) := log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by norm_num)))
  have h4 := mul_le_mul_of_nonneg_left (half_lt_log hn)
    (show 0 ≤ (d : ℝ) * (-log (pc d) + 2 * log (2 * d * 3 ^ d)) by positivity)
  unfold C2
  push_cast at h1
  nlinarith

end Fin1
end
end CriticalFPP.Proof

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section BC
variable {d : ℕ}

lemma markov {p g z μ k : ℝ} {T : Config d → ℕ} (hT : Measurable T) (hg : 0 < g)
    (hG : GenB (pm (Edge d) p) T g) (hz : 1 < z) (hμ : -log g ≤ μ) :
    Pb p (fun ω => k ≤ (T ω : ℝ)) ≤ exp ((z - 1) * μ - log z * k) := by
  have hz0 : 0 < z := by linarith
  obtain ⟨hi, he⟩ := int_ind (pm (Edge d) p) hT fun n => k ≤ (n : ℝ)
  obtain ⟨h1, h2⟩ := hG.2 z hz
  rw [rpow_one_sub hg] at h2
  rw [Pb, ← he, exp_sub, le_div_iff₀ (exp_pos _), mul_comm, ← integral_const_mul]
  refine le_trans (integral_mono (hi.const_mul _) h1 fun ω => ?_)
    (h2.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hμ (by linarith))))
  by_cases hc : k ≤ (T ω : ℝ)
  · simp only [ind_pos hc, mul_one]
    rw [← rpow_natCast, rpow_def_of_pos hz0]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hc (log_nonneg hz.le))
  · simp only [ind_neg hc, mul_zero]; positivity

lemma bc {p : ℝ} (f : ℕ → Config d → Prop) (b : ℕ → ℝ) (hb : Summable b)
    (h : ∀ j, Pb p (f j) ≤ b j) : ∀ᵐ ω ∂pm (Edge d) p, ∀ᶠ j in atTop, ¬ f j ω := by
  refine ae_eventually_notMem (s := fun j => {ω | f j ω}) (ne_top_of_le_ne_top hb.tsum_ofReal_ne_top
    (tsum_le_tsum fun j => ?_))
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (h j)

lemma chern {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ z c : ℝ, 1 < z ∧ 0 < c ∧ (z - 1) * a - log z * b ≤ -c := by
  set s := (b - a) / (2 * (a + 1)) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by positivity)
  have hz : 0 < 1 + s := by linarith
  have h1 : s / (1 + s) ≤ log (1 + s) := by
    have := one_sub_inv_le_log_of_pos hz
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  have h2 : a * s ≤ (b - a) / 2 := by
    rw [hs, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h3 : (1 + s) * a < b := by linarith
  refine ⟨1 + s, s / (1 + s) * (b - (1 + s) * a), by linarith,
    mul_pos (by positivity) (by linarith), ?_⟩
  have : (1 + s - 1) * a - s / (1 + s) * b = -(s / (1 + s) * (b - (1 + s) * a)) := by
    field_simp; ring
  rw [← this]
  have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ b by linarith)
  linarith

lemma as_box (hd : 2 ≤ d) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hμ : ∀ᶠ n : ℕ in atTop, -log (oneArm d n) ≤ (a + ε / 3) * log n) :
    ∀ᵐ ω ∂pm (Edge d) (pc d), ∀ᶠ n : ℕ in atTop, (boxTime n ω : ℝ) ≤ (a + ε) * log n := by
  obtain ⟨z, c, hz, hc, hzc⟩ := chern (a := a + ε / 3) (b := a + 2 * ε / 3) (by positivity)
    (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hμ
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hlog : ∀ j : ℕ, log ((2 ^ j : ℕ) : ℝ) = j * log 2 := fun j => by push_cast; rw [log_pow]
  let f : ℕ → Config d → Prop := fun j ω =>
    N ≤ j ∧ (a + 2 * ε / 3) * (j * log 2) ≤ (boxTime (2 ^ j) ω : ℝ)
  have hsum : Summable fun j : ℕ => exp (-c * log 2) ^ j :=
    summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by nlinarith))
  have := bc (p := pc d) f _ hsum fun j => ?_
  · filter_upwards [this] with ω hω
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hω
    obtain ⟨J', hJ'⟩ := exists_nat_ge (3 * (a + 2 * ε / 3) / ε)
    refine eventually_atTop.2 ⟨2 ^ (max (max J J') N + 1), fun n hn => ?_⟩
    have hn0 : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
    have hj : max (max J J') N + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
    have hlo := Nat.pow_log_le_self 2 hn0
    have hhi := (Nat.lt_pow_succ_log_self one_lt_two n).le
    generalize Nat.log 2 n = j at hj hlo hhi
    have h1 := hJ (j + 1) (by omega)
    simp only [f, not_and, not_le] at h1
    have h2 := h1 (by omega)
    have h3 : (boxTime n ω : ℝ) ≤ boxTime (2 ^ (j + 1)) ω := by
      exact_mod_cast boxTime_mono hd ω hhi
    have h4 : j * log 2 ≤ log n := hlog j ▸ log_le_log (by positivity) (by exact_mod_cast hlo)
    have h5 : 3 * (a + 2 * ε / 3) ≤ j * ε :=
      (div_le_iff₀ hε).1 (hJ'.trans (by exact_mod_cast (by omega : J' ≤ j)))
    have h6 := mul_le_mul_of_nonneg_right h5 hl2.le
    have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ a + ε by positivity)
    push_cast at h2
    nlinarith
  · by_cases hj : N ≤ j
    · have h1 := hN (2 ^ j) (hj.trans Nat.lt_two_pow_self.le)
      rw [hlog] at h1
      refine (Pb_mono _ fun ω h => h.2).trans
        ((markov (meas_lt (bd_nonempty hd _)) (box_gen hd _).1 (box_gen hd _).2 hz h1).trans ?_)
      rw [← exp_natCast_mul]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hzc (show 0 ≤ (j : ℝ) * log 2 by positivity)
      linarith
    · rw [Pb_congr _ (f := f j) (g := fun _ => False) fun _ => by simp [f, hj]]
      simp [Pb]; positivity

lemma as_site (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ n, 2 ≤ n → ∀ x : Site d, supNorm x = n → -log (twoPoint x) ≤ C * log n) :
    ∀ᵐ ω ∂pm (Edge d) (pc d),
      {x : Site d | ¬ (siteTime x ω : ℝ) ≤ (2 * C + d + 2) * log (supNorm x)}.Finite := by
  let K : ℝ := 2 * C + d + 2
  let f : ℕ → Config d → Prop := fun n ω => 2 ≤ n ∧
    ∃ x ∈ (bx (0 : Site d) n).filter fun x => supNorm x = n, K * log n ≤ (siteTime x ω : ℝ)
  have hsum : Summable fun n : ℕ => (3 : ℝ) ^ d * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  have hz : 1 < exp 1 := one_lt_exp_iff.2 one_pos
  have he : exp 1 - 1 ≤ 2 := by linarith [exp_one_lt_d9]
  have := bc (p := pc d) f _ hsum fun n => ?_
  · filter_upwards [this] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    refine (bx (0 : Site d) (N + 2)).finite_toSet.subset fun x hx => mem_coe.2 (mem_bx0.2 ?_)
    by_contra hc
    exact hN (supNorm x) (by omega) ⟨by omega, x, mem_filter.2 ⟨mem_bx0.2 le_rfl, rfl⟩,
      (not_le.1 hx).le⟩
  by_cases hn : 2 ≤ n
  swap
  · rw [Pb_congr _ (f := f n) (g := fun _ => False) fun _ => by simp [f, hn]]
    simp [Pb]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ log n := by linarith [half_lt_log hn]
  refine (Pb_mono _ fun ω h => h.2).trans ((Pb_union _ _ _).trans
    ((sum_le_card_nsmul _ _ (exp (-((d : ℝ) + 2) * log n)) fun x hx => ?_).trans ?_))
  · refine (markov (meas_lt (Set.singleton_nonempty x)) (site_gen hd x).1 (site_gen hd x).2 hz
      (hμ n hn x (mem_filter.1 hx).2)).trans (exp_le_exp.2 ?_)
    rw [log_exp]
    have := mul_le_mul_of_nonneg_right he (mul_nonneg hC hl)
    simp only [K]; linarith
  · have hcard : (((bx (0 : Site d) n).filter fun x => supNorm x = n).card : ℝ) ≤
        3 ^ d * (n : ℝ) ^ d := by
      rw [← mul_pow]
      refine (Nat.cast_le.2 ((card_filter_le _ _).trans (card_bx _ _).le)).trans ?_
      push_cast; gcongr; linarith
    have hexp : exp (-((d : ℝ) + 2) * log n) = 1 / ((n : ℝ) ^ d * (n : ℝ) ^ 2) := by
      rw [neg_mul, exp_neg, ← pow_add, ← rpow_natCast, rpow_def_of_pos (by positivity), one_div]
      push_cast; ring_nf
    rw [nsmul_eq_mul, hexp]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    field_simp

end BC
end
end CriticalFPP.Proof

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

lemma lattice :
  ∀ d : ℕ, 2 ≤ d →
    0 < pc d ∧ pc d < 1 ∧
    ∃ C C' : ℝ,
      -- (a) the mean passage time to the boundary
      (∀ n : ℕ, 2 ≤ n →
        0 < oneArm d n ∧
        Integrable (fun ω => (boxTime n ω : ℝ)) (perc d (pc d)) ∧
        ∫ ω, (boxTime n ω : ℝ) ∂(perc d (pc d)) ≤ -Real.log (oneArm d n) ∧
        -Real.log (oneArm d n) ≤ ((d : ℝ) - 1) / 2 * Real.log n + C) ∧
      -- (b) its tail
      (∀ n : ℕ, 2 ≤ n → TailControl (perc d (pc d)) (boxTime n) (-Real.log (oneArm d n))) ∧
      -- (c) almost sure growth
      (IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => -Real.log (oneArm d n) / Real.log n) ∧
        IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => -Real.log (oneArm d n) / Real.log n) ∧
        limsupRatio d ≤ ((d : ℝ) - 1) / 2 ∧
        ∀ L : ℝ, limsupRatio d ≤ L → ∀ ε : ℝ, 0 < ε →
          ∀ᵐ ω ∂(perc d (pc d)), ∀ᶠ n : ℕ in atTop,
            (boxTime n ω : ℝ) ≤ (L + ε) * Real.log n) ∧
      -- (d) point-to-point passage times
      (∀ n : ℕ, 2 ≤ n → ∀ x ∈ boundary d n,
        0 < twoPoint x ∧
        Integrable (fun ω => (siteTime x ω : ℝ)) (perc d (pc d)) ∧
        ∫ ω, (siteTime x ω : ℝ) ∂(perc d (pc d)) ≤ -Real.log (twoPoint x) ∧
        -Real.log (twoPoint x) ≤ C * Real.log n ∧
        TailControl (perc d (pc d)) (siteTime x) (-Real.log (twoPoint x))) ∧
      -- (e) almost sure point-to-point growth
      (∀ᵐ ω ∂(perc d (pc d)),
        {x : Site d | ¬ (siteTime x ω : ℝ) ≤ C' * Real.log (supNorm x)}.Finite) := by
  intro d hd
  obtain ⟨h0, h1, _⟩ := pc_spec hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hC1 : 0 ≤ C1 d := log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by norm_num)))
  have hC2 : 0 ≤ C2 d := by
    have : 0 ≤ -log (pc d) := neg_nonneg.2 (log_nonpos h0.le h1.le)
    have : 0 ≤ log (2 * d * 3 ^ d) := log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (by norm_num)))
    unfold C2; positivity
  set C := C1 d + C2 d
  have hC : 0 ≤ C := add_nonneg hC1 hC2
  have hbox : ∀ n, GraphBounds (pm (Edge d) (pc d)) (boxTime n) := fun n =>
    bounds_of_gen (meas_lt (bd_nonempty hd n)) fun _ => (box_gen hd n).2
  have hsite : ∀ x : Site d, GraphBounds (pm (Edge d) (pc d)) (siteTime x) := fun x =>
    bounds_of_gen (meas_lt (Set.singleton_nonempty x)) fun _ => (site_gen hd x).2
  set r : ℕ → ℝ := fun n => -log (oneArm d n) / log n
  have hr0 : ∀ n, 0 ≤ r n := fun n =>
    div_nonneg (neg_nonneg.2 (log_nonpos (box_gen hd n).1.le (Pb_le_one (pc d) fun ω => boxTime n ω = 0))) (log_natCast_nonneg n)
  have hr1 : ∀ n, 2 ≤ n → r n ≤ ((d : ℝ) - 1) / 2 + C1 d / log n := fun n hn => by
    have : 0 < log n := by linarith [half_lt_log hn]
    rw [div_le_iff₀ this, add_mul, div_mul_cancel₀ _ this.ne']
    exact arm_log hd hn
  have hlow : IsBoundedUnder (· ≥ ·) atTop r := ⟨0, eventually_map.2 (Eventually.of_forall hr0)⟩
  have hup : IsBoundedUnder (· ≤ ·) atTop r := ⟨((d : ℝ) - 1) / 2 + 2 * C1 d,
    eventually_map.2 (eventually_atTop.2 ⟨2, fun n hn => (hr1 n hn).trans (by
      have : C1 d / log n ≤ 2 * C1 d := by
        rw [div_le_iff₀ (by linarith [half_lt_log hn])]
        nlinarith [half_lt_log hn]
      linarith)⟩)⟩
  have hlim : limsupRatio d ≤ ((d : ℝ) - 1) / 2 := by
    refine le_of_forall_pos_le_add fun ε hε => limsup_le_of_le hlow.isCoboundedUnder_le ?_
    have ht : Tendsto (fun n : ℕ => C1 d / log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2, ht.eventually (ge_mem_nhds hε)] with n hn h
    exact (hr1 n hn).trans (by linarith)
  refine ⟨h0, h1, C, 2 * C + d + 2, fun n hn => ?_, fun n _ => (hbox n (box_gen hd n).1).2.2.2.2,
    ⟨hup, hlow, hlim, fun L hL ε hε => as_box hd ((le_limsup_of_le hup fun b hb => ?_).trans hL)
      hε ?_⟩, fun n hn x hx => ?_, as_site hd hC fun n hn x hx => ?_⟩
  · obtain ⟨g1, g2, _⟩ := hbox n (box_gen hd n).1
    exact ⟨(box_gen hd n).1, g1, g2, (arm_log hd hn).trans (by linarith)⟩
  · obtain ⟨n, hn⟩ := hb.exists; exact (hr0 n).trans hn
  · filter_upwards [eventually_ge_atTop 2, eventually_lt_of_limsup_lt
      (hL.trans_lt (lt_add_of_pos_right L (show 0 < ε / 3 by positivity))) hup] with n hn h
    exact ((div_lt_iff₀ (by linarith [half_lt_log hn])).1 h).le
  · obtain ⟨g1, g2, _, _, g5⟩ := hsite x (site_gen hd x).1
    refine ⟨(site_gen hd x).1, g1, g2, (site_log hd hn (le_of_eq hx)).trans ?_, g5⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (log_natCast_nonneg n)
  · exact (site_log hd hn hx.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (log_natCast_nonneg n))

end
end CriticalFPP.Proof

