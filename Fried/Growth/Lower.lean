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

public import Fried.Growth.Label

/-! Positive closed walks realize the geometric intersection number with every horizontal core
curve. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Set Filter Topology Function
open Fried.Invariance (Cov Deck pr above pr_above LoopLift)

noncomputable section

/-! ### Counting jumps -/

/-- The number of points of `F` before `x`. -/
def before (F : Finset ℝ) (x : ℝ) : ℕ := (F.filter (· < x)).card

lemma before_mono (F : Finset ℝ) {x y : ℝ} (h : x ≤ y) : before F x ≤ before F y :=
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_le h⟩

lemma before_lt (F : Finset ℝ) {x y : ℝ} (hx : x ∈ F) (h : x < y) : before F x + 1 ≤ before F y := by
  unfold before
  rw [← Finset.card_insert_of_notMem (a := x) (by simp)]
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_insert, Finset.mem_filter] at hz ⊢
  rcases hz with rfl | hz
  exacts [⟨hx, h⟩, ⟨hz.1, hz.2.trans h⟩]

/-- A function that can only increase by one right after points of `F` increases by at most
`F.card`. -/
lemma le_add_card (f : ℝ → ℕ) (F : Finset ℝ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᶠ y in 𝓝[Icc 0 1] x,
      f x ≤ f y ∧ (x < y → f y ≤ f x + if x ∈ F then 1 else 0)) :
    f 1 ≤ f 0 + F.card := by
  let Z : Set ℝ := {x | x ∈ Icc (0 : ℝ) 1 ∧ ∀ y ∈ Icc 0 x, f y ≤ f 0 + before F y}
  have h0 : (0 : ℝ) ∈ Z := ⟨mem01, fun y hy => by
    obtain rfl : y = 0 := le_antisymm hy.2 hy.1
    exact Nat.le_add_right _ _⟩
  have hbdd : BddAbove Z := ⟨1, fun x hx => hx.1.2⟩
  set c := sSup Z with hc
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ fun x hx => hx.1.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h c hcI)
  have near : ∀ y ∈ Icc (0 : ℝ) 1, |y - c| < ε →
      f c ≤ f y ∧ (c < y → f y ≤ f c + if c ∈ F then 1 else 0) := fun y hy hd =>
    hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hy⟩
  have below : ∀ y ∈ Ico 0 c, f y ≤ f 0 + before F y := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hy.2
    exact hz.2 y ⟨hy.1, hyz.le⟩
  have hcZ : c ∈ Z := by
    refine ⟨hcI, fun y hy => ?_⟩
    rcases hy.2.lt_or_eq with hy' | rfl
    · exact below y ⟨hy.1, hy'⟩
    rcases hcI.1.lt_or_eq with hpos | heq
    · set z := max 0 (c - ε / 2)
      have hz : z < c := max_lt hpos (by linarith)
      have hz0 : 0 ≤ z := le_max_left _ _
      have h1 := (near z ⟨hz0, hz.le.trans hcI.2⟩ (by
        rw [abs_lt]; constructor <;> linarith [le_max_right 0 (c - ε / 2)])).1
      have h2 := below z ⟨hz0, hz⟩
      have h3 := before_mono F hz.le
      omega
    · rw [← heq]; exact Nat.le_add_right _ _
  rcases hcI.2.lt_or_eq with hlt | heq
  · exfalso
    set w := min 1 (c + ε / 2)
    have hw : c < w := lt_min hlt (by linarith)
    have hw1 : w ≤ 1 := min_le_left _ _
    have hwZ : w ∈ Z := by
      refine ⟨⟨hcI.1.trans hw.le, hw1⟩, fun y hy => ?_⟩
      rcases le_or_gt y c with hyc | hyc
      · exact hcZ.2 y ⟨hy.1, hyc⟩
      have h1 := (near y ⟨hy.1, hy.2.trans hw1⟩ (by
        rw [abs_lt]; constructor <;> linarith [min_le_right 1 (c + ε / 2), hy.2])).2 hyc
      have h2 := hcZ.2 c ⟨hcI.1, le_rfl⟩
      split_ifs at h1 with hm
      · have := before_lt F hm hyc; omega
      · have := before_mono F hyc.le; omega
    exact (le_csSup hbdd hwZ).not_gt hw
  · have := hcZ.2 1 ⟨zero_le_one, heq.ge⟩
    exact this.trans (Nat.add_le_add_left (Finset.card_filter_le _ _) _)

/-! ### Depth on the cover -/

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}
variable [DecidableEq A] [DecidableEq B] (a : A)

/-- Unit weight on the row `a`. -/
def wt1 : A → ℕ := fun a' => if a' = a then 1 else 0

lemma wt1_le (a' : A) : wt1 a a' ≤ 1 := by unfold wt1; split_ifs <;> simp

lemma ww_wt1 (l : List (Ed Q)) : ww G (wt1 a) l = cnt G l (.inl a) := by
  unfold ww cnt
  congr 1
  refine List.map_congr_left fun e _ => ?_
  obtain ⟨_ | _, x⟩ := e <;> simp [ew, wt1, crs, lab]

variable (Λ : Cov S → Fib G)

/-- Depth of the bottom and top sides of a tile. -/
def dB (T : Tile R) : ℕ := dep (wt1 a) (Λ (T.f (0, 0)))
def dT (T : Tile R) : ℕ := dep (wt1 a) (Λ (T.f (0, 1)))

open Classical in
/-- The range of depths at a point. -/
def rng (T : Tile R) (p : Plane) : ℕ × ℕ :=
  if p.2 < 1 / 2 then (dB a Λ T, dB a Λ T) else if 1 / 2 < p.2 then (dT a Λ T, dT a Λ T)
  else (min (dB a Λ T) (dT a Λ T), max (dB a Λ T) (dT a Λ T))

lemma rng_lt (T : Tile R) {p : Plane} (h : p.2 < 1 / 2) : rng a Λ T p = (dB a Λ T, dB a Λ T) := by
  rw [rng, ite_eq_left h]
lemma rng_gt (T : Tile R) {p : Plane} (h : 1 / 2 < p.2) : rng a Λ T p = (dT a Λ T, dT a Λ T) := by
  rw [rng, ite_eq_right h.not_gt, ite_eq_left h]
lemma rng_eq (T : Tile R) {p : Plane} (h : p.2 = 1 / 2) :
    rng a Λ T p = (min (dB a Λ T) (dT a Λ T), max (dB a Λ T) (dT a Λ T)) := by
  rw [rng, h, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]

lemma dT_eq (T : Tile R) : dT a Λ T = dB a Λ T.up := by rw [dT, dB, T.f_up mem01]

variable {Λ}

lemma dep_right (hΛ : Labels R (tree G) Λ) (T : Tile R) : dB a Λ T.right = dB a Λ T := by
  rw [dB, dB, show T.right.f (0, 0) = (T.nx false).f (0, 0) from rfl, hΛ _ _ _ (T.lstep false)]
  rfl

lemma dT_right (hΛ : Labels R (tree G) Λ) (T : Tile R) : dT a Λ T.right = dT a Λ T := by
  have : LStep R (false, T.up.x) (T.f (0, 1)) (T.right.f (0, 1)) :=
    ⟨T.up, rfl, (T.f_up mem01).symm, by
      change T.up.f (1, 0) = _
      rw [← T.f_up mem11, T.f_right mem11]⟩
  rw [dT, dT, hΛ _ _ _ this]; rfl

lemma dT_close (hΛ : Labels R (tree G) Λ) (T : Tile R) :
    dT a Λ T ≤ dB a Λ T + wt1 a (G.row T.x.1) ∧ dB a Λ T ≤ dT a Λ T + wt1 a (G.row T.x.1) := by
  have : LStep R (true, T.x) (T.f (0, 0)) (T.f (0, 1)) := ⟨T, rfl, rfl, rfl⟩
  rw [dT, dB, hΛ _ _ _ this]
  exact dep_mv (wt1 a) (true, T.x) _

lemma linv_rng (hΛ : Labels R (tree G) Λ) : LInv R (rng a Λ) where
  turn T p _ := by
    have e1 : dB a Λ T.turn = dT a Λ T := by
      have : LStep R (false, T.up.x) (T.f (0, 1)) (T.turn.f (0, 0)) :=
        ⟨T.up, rfl, (T.f_up mem01).symm, by
          change T.up.f (1, 0) = _
          rw [← T.f_up mem11, Tile.turn_f, Tile.turnPt_00]⟩
      rw [dB, dT, hΛ _ _ _ this]; rfl
    have e2 : dT a Λ T.turn = dB a Λ T := by
      have : dT a Λ T.turn = dB a Λ T.right := by
        rw [dT, dB, Tile.turn_f, Tile.turnPt_01, T.f_right mem01]
      rw [this, dep_right a hΛ]
    simp only [rng, e1, e2, turnPt]
    rcases lt_trichotomy p.2 (1 / 2) with h | h | h
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left h]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right h.not_lt, ite_eq_right h.not_gt,
        min_comm, max_comm]
    · rw [ite_eq_left (by linarith), ite_eq_right h.not_gt, ite_eq_left h]
  right T y _ := by simp only [rng, dep_right a hΛ, dT_right a hΛ]
  up T s _ := by
    rw [rng_gt a Λ T (p := (s, 1)) (by norm_num), rng_lt a Λ T.up (p := (s, 0)) (by norm_num),
      dT_eq]

variable (R Λ) in
/-- The least depth at `u`. -/
def lo (u : Cov S) : ℕ := (ldesc (rng (R := R) a Λ) u).1

lemma lo_eq (hΛ : Labels R (tree G) Λ) (T : Tile R) {p : Plane} (hp : p ∈ unitSq) :
    lo R a Λ (T.f p) = (rng a Λ T p).1 := by rw [lo, (linv_rng a hΛ).ldesc_eq T hp]

lemma rng_bounds (T : Tile R) (p : Plane) :
    min (dB a Λ T) (dT a Λ T) ≤ (rng a Λ T p).1 ∧ (rng a Λ T p).1 ≤ (rng a Λ T p).2 ∧
      (rng a Λ T p).2 ≤ max (dB a Λ T) (dT a Λ T) := by
  unfold rng; split_ifs <;> simp only <;> omega

lemma lo_close (hΛ : Labels R (tree G) Λ) (T : Tile R) {p : Plane} (hp : p ∈ unitSq) :
    lo R a Λ (T.f p) ≤ dB a Λ T + 1 ∧ dB a Λ T ≤ lo R a Λ (T.f p) + 1 := by
  rw [lo_eq a hΛ T hp]
  have := rng_bounds (Λ := Λ) a T p; have := dT_close a hΛ T; have := wt1_le a (G.row T.x.1)
  omega

lemma eventually_rng (T : Tile R) (p : Plane) : ∀ᶠ r in 𝓝 p,
    (rng a Λ T p).1 ≤ (rng a Λ T r).1 ∧ (rng a Λ T r).2 ≤ (rng a Λ T p).2 := by
  rcases lt_trichotomy p.2 (1 / 2) with h | h | h
  · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with r hr
    rw [rng_lt a Λ T h, rng_lt a Λ T hr]; exact ⟨le_rfl, le_rfl⟩
  · refine Eventually.of_forall fun r => ?_
    rw [rng_eq a Λ T h]; have := rng_bounds (Λ := Λ) a T r
    exact ⟨this.1, this.2.2⟩
  · filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with r hr
    rw [rng_gt a Λ T h, rng_gt a Λ T hr]; exact ⟨le_rfl, le_rfl⟩

lemma rng_le (hΛ : Labels R (tree G) Λ) (T : Tile R) {p : Plane} (hp : p ∈ unitSq) :
    (rng a Λ T p).2 ≤ (rng a Λ T p).1 + 1 ∧
      (pr (T.f p) ∉ R.coreSet (.inl a) → (rng a Λ T p).2 ≤ (rng a Λ T p).1) := by
  have hc := dT_close a hΛ T
  have hw := wt1_le a (G.row T.x.1)
  rcases lt_trichotomy p.2 (1 / 2) with h | h | h
  · rw [rng_lt a Λ T h]; simp
  · rw [rng_eq a Λ T h]
    refine ⟨by simp only; omega, fun hn => ?_⟩
    have : G.row T.x.1 ≠ a := fun e => hn (by
      rw [T.proj' hp]; exact (mem_coreSet (v := .inl a) (x := T.x) hp).2 ⟨h, congrArg Sum.inl e⟩)
    simp only [wt1, this, ite_false] at hc
    simp only; omega
  · rw [rng_gt a Λ T h]; simp

open Classical in
/-- Along a lift of a loop, the depth grows by at most the number of crossings. -/
lemma lo_le (hΛ : Labels R (tree G) Λ) {c : Loop S} {γ : Deck S} {q : ℝ → Cov S}
    (hq : LoopLift c γ q) (F : Finset ℝ) (hF : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ R.coreSet (.inl a) → t ∈ F)
    : lo R a Λ (q 1) ≤ lo R a Λ (q 0) + F.card := by
  refine le_add_card (fun t => lo R a Λ (q t)) F fun x hx => ?_
  have := eventually_near (R := R) (q x) (fun T p r =>
    (rng a Λ T p).1 ≤ (rng a Λ T r).1 ∧ (rng a Λ T r).2 ≤ (rng a Λ T p).2)
    fun T p _ _ => mem_nhdsWithin_of_mem_nhds (eventually_rng a T p)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hq.cont.continuousAt.eventually this),
    self_mem_nhdsWithin] with y ⟨T, p, hp, r, hr, e1, e2, h1, h2⟩ hy
  rw [← e1, ← e2, lo_eq a hΛ T hp, lo_eq a hΛ T hr]
  refine ⟨h1, fun hxy => ?_⟩
  have h3 := (rng_bounds (Λ := Λ) a T r).2.1
  obtain ⟨h4, h5⟩ := rng_le a hΛ T hp
  split_ifs with hxF
  · omega
  · have := h5 fun hm => hxF (hF x ⟨hx.1, hxy.trans_le hy.2⟩ (by rwa [e1, hq.proj x hx] at hm))
    omega

/-- The parameters in `[0, 1)` at which `c` meets `d`. -/
lemma exists_params {X : Type} [TopologicalSpace X] {c d : Loop X} (h : crossings c d ≠ ⊤) :
    ∃ F : Finset ℝ, (∀ t ∈ Ico (0 : ℝ) 1, c t ∈ range d → t ∈ F) ∧
      (F.card : ℕ∞) ≤ crossings c d := by
  let K : Set ℝ := {t ∈ Ico (0 : ℝ) 1 | c t ∈ range d}
  have hinj : InjOn (fun t : ℝ => (t : UnitAddCircle)) K := fun s hs t ht e =>
    coe_inj_Ico hs.1 ht.1 e
  have hle : K.encard ≤ crossings c d := by
    rw [← hinj.encard_image]
    refine (encard_le_encard ?_).trans (encard_image_le Prod.fst _)
    rintro _ ⟨t, ⟨-, s, hs⟩, rfl⟩
    exact ⟨((t : UnitAddCircle), s), hs.symm, rfl⟩
  have hfin : K.Finite := encard_lt_top_iff.1 (hle.trans_lt h.lt_top)
  refine ⟨hfin.toFinset, fun t ht hm => hfin.mem_toFinset.2 ⟨ht, hm⟩, ?_⟩
  rwa [← hfin.encard_eq_coe_toFinset_card]

/-- A positive closed walk has the least number of crossings of each row in its class. -/
theorem cnt_le_intersectionNumber {x : Fr Q} {l : List (Ed Q)} (hl : Pos G x l x)
    (hc : (skel R).Closed l) :
    (cnt G l (.inl a) : ℕ∞) ≤ intersectionNumber ((skel R).loop l hc) (core R (.inl a)) := by
  refine le_intersectionNumber fun c H => ?_
  by_cases htop : crossings c (core R (.inl a)) = ⊤
  · rw [htop]; exact le_top
  obtain ⟨F, hF, hcard⟩ := exists_params htop
  refine le_trans ?_ hcard
  rw [Nat.cast_le, ← ww_wt1]
  let T₀ : Tile R := Tile.mk' x Tile.mem00 (above _) (pr_above _)
  obtain ⟨γ, hT₁⟩ := exists_LW_of_closed hc (a := T₀.f (0, 0)) (by
    rw [src_skel, Tile.mk'_f, pr_above]
    obtain _ | ⟨e, l⟩ := l
    · exact absurd rfl hc.ne
    · rw [← hl.1]; rfl)
  obtain ⟨p, hp, -⟩ := loopLift_of_LW hc hT₁
  obtain ⟨q, hq⟩ := exists_loopLift_of_homotopic H hp
  obtain ⟨Λ, hΛ, hΛ0⟩ := exists_labels (tree G) T₀ (root G)
  obtain ⟨T, r, hr, er⟩ := Tile.exists_mem (R := R) (q 0)
  obtain ⟨b, hb⟩ := reach_all T₀ T
  have step : ∀ m : ℕ, lo R a Λ (γ ^ m • q 0) ≤ lo R a Λ (q 0) + m * F.card := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := lo_le a hΛ (c := c) (γ := γ) (q := fun t => γ ^ m • q t)
        ⟨by have := hq.cont; fun_prop, fun t ht => hq.proj t ht, by
          rw [hq.close, smul_smul, smul_smul, ← pow_succ, pow_succ']⟩ F
        (fun t ht hm => hF t ht (by rwa [range_core]))
      simp only [hq.close] at this
      rw [pow_succ, mul_smul, Nat.succ_mul]; omega
  set m := 2 * ww G (wt1 a) b + 3 with hm
  have h1 := step m
  rw [← er, ← Tile.smul_f] at h1
  have h2 := (lo_close a hΛ (T.smul (γ ^ m)) hr).2
  have h3 := (lo_close a hΛ T hr).1
  have h4 : dB a Λ (T.smul (γ ^ m)) = dep (wt1 a) ((tree G).run b ((tree G).run (reps l m) (root G))) := by
    rw [dB, Tile.smul_f, hΛ.run (hb.smul _), hΛ.run (hT₁.reps m), hΛ0]
  have h5 : dB a Λ T = dep (wt1 a) ((tree G).run b (root G)) := by rw [dB, hΛ.run hb, hΛ0]
  have h6 := (dep_run (wt1 a) b ((tree G).run (reps l m) (root G))).2
  have h7 := (dep_run (wt1 a) b (root G)).1
  have h8 : dep (wt1 a) (root G) = 0 := rfl
  rw [dep_pos _ (hl.reps m), ww_reps] at h6
  by_contra hcon
  have : m * (F.card + 1) ≤ m * ww G (wt1 a) l := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add] at this
  omega

end
end Fried.Growth
