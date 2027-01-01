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

public import OddDegreeKernel.Cusp.Main

/-! The cusp count: assembly. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset Matrix Real Inputs

variable {n nu : ℕ}

noncomputable section

/-- The three subpolynomial losses, packaged. -/
def Loss (Y L : ℝ) : Prop :=
  1 ≤ L ∧ (∀ D : Finset ℕ, (∀ d ∈ D, d ≠ 0 ∧ (d : ℝ) ≤ Y) → ∑ d ∈ D, wt d ≤ L) ∧
    (∀ D : Finset ℕ, (∀ d ∈ D, d ≠ 0 ∧ (d : ℝ) ≤ Y) → ∑ d ∈ D, (1 : ℝ) / d ≤ L) ∧
    ∀ m : ℕ, (m : ℝ) ≤ Y ^ 3 → (m.divisors.card : ℝ) ≤ L

lemma exists_loss {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, 1 ≤ K ∧ ∀ w : ℝ, 0 ≤ w →
    Loss (exp w) (K * exp (3 * w * η)) := by
  obtain ⟨C1, hC1, h1⟩ := sum_wt_le hη
  obtain ⟨C2, hC2, h2⟩ := sum_inv_le hη
  obtain ⟨C3, hC3, h3⟩ := card_divisors_le hη
  refine ⟨1 + C1 + C2 + C3, by linarith, fun w hw => ?_⟩
  have hY : 1 ≤ exp w := one_le_exp hw
  have e1 : exp w ^ η ≤ exp (3 * w * η) := by
    rw [← exp_mul]; exact exp_le_exp.2 (by nlinarith)
  have e2 : 1 ≤ exp (3 * w * η) := one_le_exp (by positivity)
  have hE := exp_pos (3 * w * η)
  refine ⟨by nlinarith, fun D hD => (h1 _ hY D hD).trans ?_, fun D hD => (h2 _ hY D hD).trans ?_,
    fun m hm => (h3 m).trans ?_⟩
  · exact mul_le_mul (by linarith) e1 (by positivity) (by linarith)
  · exact mul_le_mul (by linarith) e1 (by positivity) (by linarith)
  · refine mul_le_mul (by linarith) ((rpow_le_rpow (by positivity) hm hη.le).trans_eq ?_)
      (by positivity) (by linarith)
    rw [← exp_nat_mul, ← exp_mul]; norm_num

/-- The exponent bounding the minors. -/
def Edet (n : ℕ) : ℕ := n * (4 * n + 2) + 1

lemma det_bound {t C : ℝ} {a : ℕ → ℝ} (hnu : 2 * nu < n) (ht : 0 < t) (ha : Prof nu a)
    (hC : 1 ≤ C) (hCt : log C ≤ t) (hft : log n.factorial ≤ t) (ha0 : a 0 ≤ 2 * n)
    {M : Mx n ℤ} (hb : ∀ i j : Fin n, |(M i j : ℝ)| ≤ C * RR n nu t a i j)
    (I : Finset (Fin n)) : (dd (msk I M) : ℝ) ≤ exp (t * Edet n) := by
  have hs : ∀ i < n, prof n nu a i ≤ 2 * n := fun i hi =>
    ((prof_abs hnu ha (Nat.zero_le _) (Nat.zero_le i) (by omega)).2).trans ha0
  have hZ : ∀ i j, |((msk I M i j : ℤ) : ℝ)| ≤ exp (t * (4 * n + 2)) := by
    intro i j
    by_cases h : i ∈ I ∧ j ∈ I
    · rw [msk_in _ _ h.1 h.2]
      refine (hb i j).trans ?_
      rw [RR, ← exp_log (show 0 < C by linarith), ← exp_add, exp_le_exp]
      have : lr (prof n nu a) i j ≤ 4 * n + 1 := by
        unfold lr; linarith [hs i i.2, hs j j.2]
      nlinarith
    · rw [msk_out _ _ h]
      have : (1 : ℝ) ≤ exp (t * (4 * n + 2)) := one_le_exp (by positivity)
      split_ifs
      · simpa using this
      · simp; positivity
  have := abs_det_le _ hZ
  have e : (dd (msk I M) : ℝ) = |((msk I M).det : ℝ)| := by simp [dd]
  rw [e]
  refine this.trans ?_
  rw [← exp_nat_mul, ← exp_log (show (0 : ℝ) < n.factorial by positivity), ← exp_add, exp_le_exp]
  unfold Edet; push_cast; linarith

/-- Patterns as elements of a finite type. -/
def dec (f : Fin n → Fin n) (i : ℕ) : ℕ := if h : i < n then f ⟨i, h⟩ else n

lemma dec_eq (f : Fin n → Fin n) {i : ℕ} (hi : i < n) : dec f i = f ⟨i, hi⟩ := dite_eq_left hi

lemma exists_dec {B : Mx n ℚ} {p : ℕ → ℕ} (h : Pat B p) : ∃ f : Fin n → Fin n, Pat B (dec f) := by
  let f : Fin n → Fin n := fun i => ⟨p i, h.invol.lt i i.2⟩
  have hf : ∀ i < n, dec f i = p i := fun i hi => dec_eq f hi
  have e : ∀ k, Ix n (dec f) k = Ix n p k := fun k => by
    ext i; rw [mem_Ix, mem_Ix, hf i i.2]
  have o : ∀ k (i : Fin n), Op (dec f) k i ↔ Op p k i := fun k i => by
    rw [Op, Op, hf i i.2]
  refine ⟨f, ⟨fun i hi => by rw [hf i hi]; exact h.invol.lt i hi, fun i hi => by
    rw [hf i hi, hf _ (h.invol.lt i hi)]; exact h.invol.inv i hi⟩, ?_⟩
  have st := h.stage
  refine ⟨fun k hk => ?_, fun k hk i l hi => ?_, fun k hk i l hi => ?_, fun l i hl hi => ?_,
    fun l hl => ?_⟩
  · rw [e]; exact st.det k hk
  · rw [e]; exact st.supp k hk i l ((o k i).1 hi)
  · rw [e]; exact st.rad k hk i l ((o k i).1 hi)
  · rw [e, hf l l.2]; exact st.zero l i hl ((o _ i).1 hi)
  · rw [hf l l.2]; exact st.piv l hl

open Classical in
/-- A pattern chosen for each matrix. -/
def patOf (M : Mx n ℤ) : Fin n → Fin n :=
  if h : ∃ f : Fin n → Fin n, Pat (cq M) (dec f) then h.choose else id

lemma patOf_spec {M : Mx n ℤ} (hs : M.IsSymm) (hd : M.det ≠ 0) : Pat (cq M) (dec (patOf M)) := by
  obtain ⟨p, hp⟩ := exists_pat (cq_symm hs) (by rw [det_cq]; exact_mod_cast hd)
  have h := exists_dec hp
  rw [patOf, dite_eq_left h]; exact h.choose_spec

lemma pairs_cast (n : ℕ) : (pairs n : ℝ) = (n : ℝ) * (n - 1) / 2 := by
  rcases n with _ | n
  · simp [pairs]
  · have : 2 ∣ (n + 1) * (n + 1 - 1) := by
      rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
    rw [pairs, Nat.cast_div this (by norm_num), Nat.add_sub_cancel]; push_cast; ring

theorem cuspCount_aux (hd : Deg n) : Inputs.CuspCount n := by
  have h5 := hd.2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨theta n, theta_pos h5, fun nu hnu1 hnu2 κ hκ C0 ε hε => ?_⟩
  have hnu : 2 * nu < n := by unfold rk at hnu2; omega
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C0 1 := ⟨_, rfl⟩
  have hC : 1 ≤ C := hCdef ▸ le_max_right _ _
  have hCC : C0 ≤ C := hCdef ▸ le_max_left _ _
  have hE : (0 : ℝ) < Edet n := by unfold Edet; positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (6 * n * Edet n) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  obtain ⟨K, hK, hloss⟩ := exists_loss hη
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = exp (cst0 n C) * (4 * K ^ 2) ^ n := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  refine ⟨(n : ℝ) ^ n * K1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 2 (max C n.factorial))] with X hX
  intro al h1 h2 S hS
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hXC : C ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXf : (n.factorial : ℝ) ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hal0 : 0 < al 0 := by linarith [h1 0 hnu1]
  obtain ⟨t, htdef⟩ : ∃ t, t = log X := ⟨_, rfl⟩
  have ht : 0 < t := htdef ▸ log_pos (by linarith)
  have hXt : X = exp t := by rw [htdef, exp_log hX0]
  have hCt : log C ≤ t := htdef ▸ log_le_log (by linarith) hXC
  have hft : log n.factorial ≤ t := htdef ▸ log_le_log (by positivity) hXf
  obtain ⟨a, hadef⟩ : ∃ a, a = lg nu t al := ⟨_, rfl⟩
  have ha : Prof nu a := hadef ▸ lg_prof ht h1 h2
  have hRHS : X ^ ((pairs n : ℝ) + ε) * al 0 ^ (-theta n) =
      exp (t * ε) * exp (t * ((n : ℝ) * (n - 1) / 2 - theta n * a 0)) := by
    rw [rpow_def_of_pos hX0, rpow_def_of_pos hal0, ← exp_add, ← exp_add, pairs_cast, ← htdef,
      ← mul_lg (nu := nu) ht hnu1, ← hadef]
    congr 1; ring
  rw [weight_eq hnu ht h1, ← hadef, mul_assoc _ (X ^ _), hRHS]
  -- the loss
  obtain ⟨L, hLdef⟩ : ∃ L, L = K * exp (3 * (t * Edet n) * η) := ⟨_, rfl⟩
  have hloss' : Loss (exp (t * Edet n)) L := hLdef ▸ hloss _ (by positivity)
  have hLeq : exp (cst0 n C) * (4 * L ^ 2) ^ n = K1 * exp (t * ε) := by
    have : exp (t * ε) = (exp (3 * (t * Edet n) * η) ^ 2) ^ n := by
      rw [← pow_mul, ← exp_nat_mul, hηdef]; congr 1; push_cast; field_simp; ring
    rw [this, hLdef, hK1]; ring
  have hb : ∀ M ∈ S, ∀ i j : Fin n, |(M i j : ℝ)| ≤ C * RR n nu t a i j := by
    intro M hM i j
    have := (hS M hM).2.2.1 i j
    rw [scale_eq hnu ht h1 i.2, scale_eq hnu ht h1 j.2, ← hadef, hXt, ← exp_add, ← exp_add] at this
    refine this.trans ?_
    rw [RR, show t * lr (prof n nu a) i j = t * prof n nu a i + t * prof n nu a j + t by
      unfold lr; ring]
    exact mul_le_mul_of_nonneg_right hCC (exp_pos _).le
  have hpat : ∀ M ∈ S, Pat (cq M) (dec (patOf M)) := fun M hM =>
    patOf_spec (hS M hM).1 (by rw [(hS M hM).2.1]; exact hκ)
  have hadm : ∀ M ∈ S, Adm n nu (dec (patOf M)) := fun M hM =>
    adm_of_pat hnu (cq_symm (hS M hM).1) (by
      rw [det_cq, (hS M hM).2.1]; exact_mod_cast hκ) (hS M hM).2.2.2 (hpat M hM)
  set W := exp (-(t * rho n nu a))
  set Z := K1 * exp (t * ε) * exp (t * ((n : ℝ) * (n - 1) / 2 - theta n * a 0))
  have hW : 0 < W := exp_pos _
  have hZ : 0 ≤ Z := by positivity
  have hper : ∀ f ∈ S.image patOf,
      ((S.filter fun M => patOf M = f).card : ℝ) ≤ Z / W := by
    intro f hf
    obtain ⟨M0, hM0, rfl⟩ := mem_image.1 hf
    rw [le_div_iff₀ hW]; simp only [Z]; rw [← hLeq]
    have hA := hadm M0 hM0
    have hpiv := piv_bound hnu ht ha hC (hpat M0 hM0) (hb M0 hM0)
    have ha0 : a 0 ≤ 2 * n := by
      have := a0_le hA ha fun i hi => slack_of ht hC (hpiv i hi)
      have h3 : log C / t ≤ 1 := (div_le_one ht).2 hCt
      have h4 : (nu : ℝ) ≤ n := by exact_mod_cast (show nu ≤ n by omega)
      nlinarith [(Nat.cast_nonneg nu : (0 : ℝ) ≤ nu)]
    obtain ⟨l1, l2, l3, l4⟩ := hloss'
    refine count_pat (Y := exp (t * Edet n)) hd hA ht ha hC ⟨hA.invol, hC,
      fun _ _ _ _ => exp_pos _, RR_symm, fun i i' j h hi' _ => RR_mono hnu ht ha h hi', hpiv,
      fun M hM => (hS M (mem_filter.1 hM).1).1, fun M hM => ?_,
      fun M hM => hb M (mem_filter.1 hM).1,
      fun M hM k _ => det_bound hnu ht ha hC hCt hft ha0 (hb M (mem_filter.1 hM).1) _,
      l1, l2, l3, l4⟩ fun M hM => (hS M (mem_filter.1 hM).1).2.1
    obtain ⟨hM, e⟩ := mem_filter.1 hM
    exact e ▸ hpat M hM
  have htot := card_le_fiber' S patOf (Z / W) hper
  have hnp : ((S.image patOf).card : ℝ) ≤ (n : ℝ) ^ n := by
    have := card_le_univ (S.image patOf)
    simp only [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  rw [← le_div_iff₀ hW]
  refine htot.trans ?_
  rw [show (n : ℝ) ^ n * K1 * (exp (t * ε) * exp (t * ((n : ℝ) * (n - 1) / 2 - theta n * a 0)))
    / W = (n : ℝ) ^ n * (Z / W) by simp only [Z]; ring]
  exact mul_le_mul_of_nonneg_right hnp (by positivity)

end
end CountPart.Cusp

/-- The count of admissible matrices in the cusp. -/
theorem CountPart.cuspCount : Inputs.Contract.CuspCount := fun _ hd =>
  CountPart.Cusp.cuspCount_aux hd
