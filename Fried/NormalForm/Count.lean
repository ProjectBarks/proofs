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

public import Fried.NormalForm.Turns

/-! A field on the cover with a single zero of index one, whose imaginary part changes sign across a cut and whose real part changes sign across the transverse line, forces the cut to rise from right to left. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth Fried.Growth.Tile
open Fried.Invariance (Cov Deck pr pr_smul exists_smul above pr_above smul_inj lift_unique
  finite_smul_inter)

noncomputable section
open Classical

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

variable {d : Bool} {T₀ : Tile R}

/-! ### The two sides of the transverse line -/

lemma xside_V (k : ℤ) : xside d T₀ (c00 (go (!d) k T₀)) = 0 := by
  have key : ∀ k : ℤ, xside d T₀ (c00 (go (!d) (k + 1) T₀)) = xside d T₀ (c00 (go (!d) k T₀)) :=
    fun k => by rw [go_succ, xside_step, xcut_not, add_zero]
  induction k using Int.induction_on with
  | zero => rw [go_zero, xside_zero]
  | succ k ih => rw [key, ih]
  | pred k ih => rw [← key, sub_add_cancel, ih]

lemma xside_V' (k : ℤ) : xside d T₀ (c10 d (go (!d) k T₀)) = 1 := by
  have := cob_xside d T₀ d (go (!d) k T₀)
  rwa [xcut_self ⟨k, rfl⟩, cob, xside_V, sub_zero] at this

lemma xcut_cases (e : Bool) (T : Tile R) : xcut d T₀ e T = 0 ∨
    (e = d ∧ ∃ k, T = go (!d) k T₀ ∨ T = (go (!d) k T₀).rv d) := by
  by_cases he : e = d
  · subst he
    rcases _root_.em (OnV e T₀ T) with (⟨k, rfl⟩ | ⟨k, hk⟩) | h
    · exact .inr ⟨rfl, k, .inl rfl⟩
    · refine .inr ⟨rfl, k + 1, .inr ?_⟩
      rw [go_succ, hk, nx_turn]; exact (rv_rv _ _).symm
    · exact .inl (xcut_of_not h)
  · left; simp [xcut, he]

/-- The side function takes only the values `0` and `1` at vertices. -/
lemma xside_cases (T : Tile R) : xside d T₀ (c00 T) = 0 ∨ xside d T₀ (c00 T) = 1 := by
  let c : Cov S → ℤ := fun v => ind (0 < xside d T₀ v)
  have hc : ∀ e T, cob c e T = xcut d T₀ e T := fun e T => by
    rcases xcut_cases (d := d) (T₀ := T₀) e T with h | ⟨rfl, k, rfl | rfl⟩
    · have := (cob_xside d T₀ e T).trans h
      rw [cob, sub_eq_zero] at this
      rw [h, cob]; simp only [c, this, sub_self]
    · rw [xcut_self ⟨k, rfl⟩, cob]; simp only [c, xside_V, xside_V']; norm_num [ind]
    · rw [anti_xcut, anti_cob, xcut_self ⟨k, rfl⟩, cob]; simp only [c, xside_V, xside_V']
      norm_num [ind]
  have := const_of_cob (f := fun v => xside d T₀ v - c v) (fun e T => by
    have h1 := cob_xside d T₀ e T; have h2 := hc e T
    simp only [cob] at *; omega) T T₀
  simp only [c, xside_zero, ind] at this
  split_ifs at this <;> omega

lemma xside_cases' (e : Bool) (T : Tile R) : xside d T₀ (c10 e T) = 0 ∨ xside d T₀ (c10 e T) = 1 :=
  c10_eq e T ▸ xside_cases _

/-! ### The discrete cochain -/

/-- The sign `±1` attached to a side `0` or `1`. -/
def sgn1 (c : ℤ) : ℝ := if c = 1 then 1 else -1

/-- The discrete count of turns: minus one for each crossing of the transverse line above the cut. -/
def nc (d : Bool) (T₀ : Tile R) (s : Cov S → ℤ) : Coch R := fun e T =>
  -(s (c00 T) * s (c10 e T)) * xcut d T₀ e T

lemma anti_nc (s : Cov S → ℤ) : Anti (nc d T₀ s) := fun e T => by
  rw [nc, nc, c00_rv, c10_rv, anti_xcut]; ring

/-- The cochain of `Z` relative to the sides of the transverse line. -/
def xw (d : Bool) (T₀ : Tile R) (Z : Cov S → ℂ) : Coch R := wc Z fun v => side (xside d T₀ v)

/-- An edge along which `Z` stays in the half plane of one of its sides. -/
def GoodE (d : Bool) (T₀ : Tile R) (s : Cov S → ℤ) (Z : Cov S → ℂ) (e : Bool) (T : Tile R) : Prop :=
  0 < sgn1 (xside d T₀ (c00 T)) * (Z (c00 T)).re ∧
  0 < sgn1 (xside d T₀ (c10 e T)) * (Z (c10 e T)).re ∧
  ((xcut d T₀ e T = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < sgn1 (xside d T₀ (c00 T)) * (Z (ept e T t)).re) ∨
    (s (c10 e T) = s (c00 T) ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < sgn1 (s (c00 T)) * (Z (ept e T t)).im))

lemma re_side {c : ℤ} {z : ℂ} (h : 0 < sgn1 c * z.re) : 0 < (z * Complex.exp (-qt (side c))).re := by
  unfold sgn1 at h; unfold side
  split_ifs at h ⊢
  · rwa [re_q0, ← one_mul z.re]
  · rwa [re_qm2, ← neg_one_mul z.re]

lemma wc_eq {Z : Cov S → ℂ} {b : Cov S → ℤ} {e : Bool} {T : Tile R} {n : ℤ}
    (h : dlog (fun t => Z (ept e T t)) -
      (br (b (c10 e T)) (Z (c10 e T)) - br (b (c00 T)) (Z (c00 T))) = n * Thurston.tau) :
    wc Z b e T = n := by rw [wc, h, turns_eq]

/-- The correction between the branch of side `c` and the upper branch. -/
lemma br_up {c : ℤ} {z : ℂ} (h1 : 0 < sgn1 c * z.re) (h2 : 0 < z.im) :
    br 1 z = br (side c) z + ((1 - ind (c = 1) : ℤ) : ℂ) * Thurston.tau := by
  have h1' := re_side h1
  have h2' : 0 < (z * Complex.exp (-qt 1)).re := by rwa [re_q1]
  unfold side at h1' ⊢
  by_cases hc : c = 1
  · rw [ite_eq_left hc] at h1' ⊢
    rw [br_eq (i := 1) (j := 0) (by norm_num) h2' h1', ind_pos hc]; simp
  · rw [ite_eq_right hc] at h1' ⊢
    have e := br_add (-2) 1 z
    rw [show (-2 : ℤ) + 4 * 1 = 2 from rfl] at e
    have h3 : 0 < (z * Complex.exp (-qt 2)).re := by
      rw [exp_neg_qt 2 2 (-1) rfl, exp_qt_two]; rw [re_qm2] at h1'; simpa using h1'
    rw [br_eq (i := 1) (j := 2) (by norm_num) h2' h3, e, ind_neg hc]; simp

lemma br_down {c : ℤ} {z : ℂ} (h1 : 0 < sgn1 c * z.re) (h2 : 0 < -z.im) :
    br (-1) z = br (side c) z := by
  have h1' := re_side h1
  refine br_eq ?_ (by rwa [re_qm1]) h1'
  unfold side; split_ifs <;> norm_num

variable {s : Cov S → ℤ} {Z : Cov S → ℂ}

/-- On good edges the two cochains agree. -/
lemma GoodE.eq (hc : Continuous Z) (hs : ∀ v, s v = 0 ∨ s v = 1) {e : Bool} {T : Tile R}
    (hg : GoodE d T₀ s Z e T) : xw d T₀ Z e T = nc d T₀ s e T := by
  obtain ⟨h0, h1, hg⟩ := hg
  have hcz : ContinuousOn (fun t => Z (ept e T t)) (Icc 0 1) :=
    (hc.comp (continuous_ept e T)).continuousOn
  have hx := cob_xside d T₀ e T
  rw [cob] at hx
  refine wc_eq ?_
  rcases hg with ⟨hx0, hr⟩ | ⟨hse, hi⟩
  · have hce : xside d T₀ (c10 e T) = xside d T₀ (c00 T) := by omega
    rw [dlog_br _ hcz fun t ht => re_side (hr t ht), ept_zero, ept_one, hce, nc, hx0]
    simp
  have hn : nc d T₀ s e T = -(s (c00 T) * s (c00 T)) *
      (xside d T₀ (c10 e T) - xside d T₀ (c00 T)) := by rw [nc, hse, hx]
  rw [hn]
  rcases hs (c00 T) with hs0 | hs0
  · have hi' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < -(Z (ept e T t)).im := fun t ht => by
      simpa [hs0, sgn1] using hi t ht
    rw [dlog_br (-1) hcz fun t ht => by rw [re_qm1]; exact hi' t ht]
    have a := hi' 0 mem01; have b := hi' 1 mem11
    rw [ept_zero] at a ⊢; rw [ept_one] at b ⊢
    rw [br_down h0 a, br_down h1 b, hs0]; simp
  · have hi' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (Z (ept e T t)).im := fun t ht => by
      simpa [hs0, sgn1] using hi t ht
    rw [dlog_br 1 hcz fun t ht => by rw [re_q1]; exact hi' t ht]
    have a := hi' 0 mem01; have b := hi' 1 mem11
    rw [ept_zero] at a ⊢; rw [ept_one] at b ⊢
    rw [br_up h0 a, br_up h1 b, hs0]
    rcases xside_cases (d := d) (T₀ := T₀) T with c0 | c0 <;>
      rcases xside_cases' (d := d) (T₀ := T₀) e T with c1 | c1 <;>
      simp only [c0, c1, ind] <;> norm_num


/-! ### Summing over a large region -/

/-- The value of `s` on the `k`-th rung of the transverse line. -/
def rung (d : Bool) (T₀ : Tile R) (s : Cov S → ℤ) (k : ℤ) : ℤ :=
  s (c00 (go (!d) k T₀)) * s (c10 d (go (!d) k T₀))

lemma bd_nc (s : Cov S → ℤ) (k : ℤ) :
    bd (nc d T₀ s) (go (!d) k T₀) = eps d * (rung d T₀ s (k + 1) - rung d T₀ s k) := by
  rw [bd_frame (anti_nc s) d, rung, rung, go_succ]
  simp only [nc, xcut_not, xcut_self (show OnL (!d) T₀ (go (!d) k T₀) from ⟨k, rfl⟩),
    xcut_self (OnL.nx.2 (show OnL (!d) T₀ (go (!d) k T₀) from ⟨k, rfl⟩)), eps]
  ring

lemma bd_nc_out (s : Cov S → ℤ) {T : Tile R} (h : ¬ OnV d T₀ T) : bd (nc d T₀ s) T = 0 :=
  bd_zero fun e => by
    simp [nc, xcut_of_not h, xcut_of_not (onV_turn.not.2 h)]

lemma sum_same {K : Finset (Tile R)} {T : Tile R} (h1 : T ∈ K) (h2 : T.turn ∈ K) (a : ℤ) :
    ∑ U ∈ K, ind (Same U T) * a = 2 * a := by
  have : ∀ U, ind (Same U T) * a = (if U = T then a else 0) + if U = T.turn then a else 0 :=
    fun U => by
      by_cases e : U = T
      · subst e; simp [ind, Same, (turn_ne U).symm]
      · by_cases e' : U = T.turn
        · subst e'; simp [ind, Same, e]
        · simp [ind, Same, e, e']
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', h1, h2, ite_true, two_mul]

/-- **Counting.** If a field winds once around the tile `T` and around no other, and stays in
the half planes of its sides off finitely many edges, then the cut rises from right to left. -/
theorem chg_of_wind (hc : Continuous Z) (hZ : EdNZ R Z) (hs : ∀ v, s v = 0 ∨ s v = 1)

    (F : Finset (Tile R)) (hF : ∀ e, ∀ T ∉ F, GoodE d T₀ s Z e T)
    {T : Tile R} (hT : ∀ U, bd (xw d T₀ Z) U = ind (Same U T))
    (M₀ : ℕ) (hM : ∀ k : ℤ, (M₀ ≤ k ∨ k < -M₀) → rung d T₀ s (k + 1) = rung d T₀ s k) :
    Chg d T₀ (fun U => s (c00 U) * s (c10 d U)) (eps d) := by
  let F' := insert T F
  let M := M₀
  let W := (Finset.Ico (-(M : ℤ)) M).image fun k => go (!d) k T₀
  let K := tilesIn R (isCompact_tsqs (F' ∪ W))
  have hK : ∀ U ∈ F' ∪ W, U ∈ K ∧ U.turn ∈ K := fun U hU => by
    have : U ∈ K := (mem_tilesIn _).2 ⟨c00 U, c00_mem U, mem_biUnion hU (c00_mem U)⟩
    exact ⟨this, sq_tilesIn _ U this⟩
  have hst := stokes (K := K) (sq_tilesIn _) (c := fun e U => xw d T₀ Z e U - nc d T₀ s e U)
    (fun e U => by simp only [xw]; rw [anti_wc hZ hc, anti_nc]; ring) fun e U _ hU => by
      have hn : U ∉ F := fun h => hU ((mem_tilesIn _).2 ⟨c10 e U, c00_rv e U ▸ c00_mem _, mem_biUnion
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem h)) (c10_mem e U)⟩)
      rw [(hF e U hn).eq hc hs, sub_self]
  simp only [bd_sub, Finset.sum_sub_distrib, sub_eq_zero] at hst
  have e1 : ∑ U ∈ K, bd (xw d T₀ Z) U = 2 := by
    obtain ⟨a, b⟩ := hK T (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have := sum_same a b 1
    rw [mul_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [mul_one]; exact hT U
  have hW : ∀ k : ℤ, -(M : ℤ) ≤ k → k < M → go (!d) k T₀ ∈ K := fun k a b =>
    (hK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨a, b⟩)))).1
  have e2 : ∑ U ∈ K, bd (nc d T₀ s) U =
      2 * (eps d * (rung d T₀ s M - rung d T₀ s (-M))) := by
    have : ∀ U ∈ K, bd (nc d T₀ s) U = win M fun k =>
        ind (Same U (go (!d) k T₀)) * (eps d * (rung d T₀ s (k + 1) - rung d T₀ s k)) := by
      intro U _
      by_cases hV : OnV d T₀ U
      · obtain ⟨j, hj⟩ := onV_iff.1 hV
        have eb : bd (nc d T₀ s) U = eps d * (rung d T₀ s (j + 1) - rung d T₀ s j) := by
          rw [← bd_nc]; rcases hj with rfl | rfl; exacts [rfl, bd_turn _ _]
        rw [win_eq M j fun m hm => by
          rw [ind_neg fun h' => hm ((go_inj ((hj.symm.trans h').resolve_right
            fun h'' => OnL.not_turn ⟨m, rfl⟩ ⟨j, h''⟩)).symm), zero_mul], eb]
        split_ifs with hin
        · rw [ind_pos hj, one_mul]
        · rw [hM j (by omega), sub_self, mul_zero]
      · rw [bd_nc_out s hV, win_congr M fun k => show _ = (0 : ℤ) by
          rw [ind_neg fun h' => hV (onV_iff.2 ⟨k, h'⟩), zero_mul], win_zero]
    rw [Finset.sum_congr rfl this, ← win_tele M (rung d T₀ s)]
    simp only [win, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have := hW (i - M) (by omega) (by omega)
    exact sum_same this (sq_tilesIn _ _ this) _
  rw [e1, e2] at hst
  obtain ⟨a, b⟩ := eventually_const_int (fun k => rung d T₀ s (k + 1)) M₀ fun k hk => by
    rw [sub_add_cancel, hM k hk]
  simp only [sub_add_cancel] at a b
  have a' := a (M - 1) (by omega); have b' := b (-M - 1) (by omega)
  simp only [sub_add_cancel] at a' b'
  filter_upwards [eventually_ge_atTop (M₀ + 1)] with N hN
  have a2 := a (N - 1) (by omega); have b2 := b (-N - 1) (by omega)
  simp only [sub_add_cancel] at a2 b2
  change rung d T₀ s N - rung d T₀ s (-N) = _
  rw [a2, b2, ← a', ← b']
  cases d <;> simp only [eps] at hst ⊢ <;> simp at hst ⊢ <;> omega

end
end Fried.NormalForm
