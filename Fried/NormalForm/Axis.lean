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

public import Fried.NormalForm.Periodic
public import Fried.NormalForm.Reduce

/-! The axis of a lifted cylinder and the transverse line through its base tile: translating far along the axis crosses the transverse line, and the flux across it is the change along it. -/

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

/-! ### Two transverse lines meet once -/

/-- Depth in the tree. -/
def dp (Λ : Cov S → Fib G) (u : Cov S) : ℕ := dep (fun _ => 1) (Λ u)

/-- Level of a tile in the tree. -/
def lvl (Λ : Cov S → Fib G) (T : Tile R) : ℕ := dp Λ (c00 T) + dp Λ (c01 false T)

lemma dp_right {Λ : Cov S → Fib G} (hΛ : Labels R (tree G) Λ) (T : Tile R) :
    dp Λ (c10 false T) = dp Λ (c00 T) := by rw [dp, dp, hΛ _ _ _ (lstep_c false T)]; rfl

lemma lvl_turn {Λ : Cov S → Fib G} (hΛ : Labels R (tree G) Λ) (T : Tile R) :
    lvl Λ T.turn = lvl Λ T := by
  have h1 : dp Λ (c11 T) = dp Λ (c01 false T) := by
    rw [c11_eq' false, dp_right hΛ, ← c01_eq]
  rw [lvl, lvl, c00_turn, c01_turn, h1, dp_right hΛ, add_comm]

lemma lvl_right {Λ : Cov S → Fib G} (hΛ : Labels R (tree G) Λ) (T : Tile R) :
    lvl Λ (T.nx false) = lvl Λ T := by
  rw [lvl, lvl, ← c10_eq, ← c11_eq, c11_eq' false, dp_right hΛ, dp_right hΛ, ← c01_eq]

lemma lvl_go {Λ : Cov S → Fib G} (hΛ : Labels R (tree G) Λ) (k : ℤ) (T : Tile R) :
    lvl Λ (go false k T) = lvl Λ T := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [go_succ, lvl_right hΛ, ih]
  | pred k ih => rw [← lvl_right hΛ, ← go_succ, sub_add_cancel, ih]

lemma dp_go {Λ : Cov S → Fib G} (hΛ : Labels R (tree G) Λ) {T : Tile R} (h0 : Λ (c00 T) = root G)
    (n : ℕ) : dp Λ (c00 (go true n T)) = n := by
  rw [dp, hΛ.run (lw_go true T n), h0, dep_pos _ (pos_range (G := G) true T.x n)]
  simp [ww, ew, Function.comp_def]

lemma lvl_up {Λ : Cov S → Fib G} (hΛ : Labels R (tree G) Λ) {T : Tile R} (h0 : Λ (c00 T) = root G)
    (n : ℕ) : lvl Λ (go true n T) = 2 * n + 1 := by
  have := dp_go hΛ h0 (n + 1)
  rw [Nat.cast_succ, go_succ] at this
  rw [lvl, dp_go hΛ h0, c01_eq, show (go true n T).nx (!false) = (go true n T).nx true from rfl, this]
  ring

/-- Same square. -/
def Same (T U : Tile R) : Prop := T = U ∨ T = U.turn

lemma Same.symm {T U : Tile R} (h : Same T U) : Same U T := by
  rcases h with rfl | rfl; exacts [.inl rfl, .inr (turn_turn _).symm]

lemma cross_aux {T : Tile R} {k : ℤ} {m : ℕ} (h : Same (go false k T) (go true m T)) : m = 0 := by
  obtain ⟨Λ, hΛ, h0⟩ := exists_labels (tree G) T (root G)
  have h1 := lvl_up hΛ h0 m
  have h2 := lvl_up hΛ h0 0
  have h3 := lvl_go hΛ k T
  rw [Nat.cast_zero, go_zero] at h2
  rcases h with h | h <;> rw [h] at h3
  · omega
  · rw [lvl_turn hΛ] at h3; omega

lemma go_neg_go (d : Bool) (k : ℤ) (T : Tile R) : go d (-k) (go d k T) = T := by
  rw [← go_add, neg_add_cancel, go_zero]

/-- A horizontal and a vertical line from `T` share only the square of `T`. -/
lemma cross_once {T : Tile R} {k j : ℤ} (h : Same (go false k T) (go true j T)) : k = 0 ∧ j = 0 := by
  have hj : j = 0 := by
    obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
    · exact_mod_cast cross_aux h
    · have e : go true (m : ℤ) (go true (-m) T) = T := by simpa using go_neg_go true (-m) T
      rcases h with h | h
      · have := cross_aux (T := go true (-m) T) (k := -k) (m := m) (by
          rw [e, ← h, go_neg_go]; exact .inl rfl)
        omega
      · have := cross_aux (T := go true (-m) T) (k := k) (m := m) (by
          rw [e]; right
          have := congrArg (fun U => (go false (-k) U).turn) h
          simp only [go_neg_go, go_turn, neg_neg, turn_turn] at this
          exact this.symm)
        omega
  subst hj
  rw [go_zero] at h
  rcases h with h | h
  · exact ⟨go_inj (h.trans (go_zero _ _).symm), rfl⟩
  · exact absurd h (go_ne_turn _ _ _)

lemma cross_once' {d : Bool} {T : Tile R} {k j : ℤ} (h : Same (go d k T) (go (!d) j T)) :
    k = 0 ∧ j = 0 := by
  cases d
  · exact cross_once h
  · exact (cross_once h.symm).symm

/-! ### The transverse line -/

/-- `T` is a tile of the line through `T₀` transverse to `d`. -/
def OnV (d : Bool) (T₀ T : Tile R) : Prop := OnL (!d) T₀ T ∨ OnL (!d) T₀ T.turn

variable {d : Bool} {T₀ : Tile R}

lemma onV_turn {T : Tile R} : OnV d T₀ T.turn ↔ OnV d T₀ T := by rw [OnV, OnV, turn_turn, or_comm]

lemma onV_iff {T : Tile R} : OnV d T₀ T ↔ ∃ j, Same T (go (!d) j T₀) := by
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, hj⟩)
    exacts [⟨j, .inl rfl⟩, ⟨j, .inr (by rw [hj, turn_turn])⟩]
  · rintro ⟨j, rfl | rfl⟩
    exacts [.inl ⟨j, rfl⟩, .inr ⟨j, (turn_turn _).symm⟩]

lemma xcut_of_not {e : Bool} {T : Tile R} (h : ¬ OnV d T₀ T) : xcut d T₀ e T = 0 := by
  unfold OnV at h; push Not at h; simp [xcut, h.1, h.2]

lemma onV_go {k : ℤ} : OnV d T₀ (go d k T₀) ↔ k = 0 :=
  ⟨fun h => let ⟨_, h⟩ := onV_iff.1 h; (cross_once' h).1, fun h => h ▸ .inl (onL_self _ _)⟩

lemma xside_step (e : Bool) (T : Tile R) :
    xside d T₀ (c00 (T.nx e)) = xside d T₀ (c00 T) + xcut d T₀ e T := by
  rw [← cob_xside, cob, c10_eq]; ring

lemma xcut_go (k : ℤ) : xcut d T₀ d (go d k T₀) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; rw [go_zero, xcut_self (onL_self _ _)]
  · exact xcut_of_not (onV_go.not.2 h)

lemma xside_go (k : ℤ) : xside d T₀ (c00 (go d k T₀)) = if 0 < k then 1 else 0 := by
  induction k using Int.induction_on with
  | zero => simp [xside_zero]
  | succ k ih =>
    rw [go_succ, xside_step, ih, xcut_go]
    split_ifs <;> omega
  | pred k ih =>
    have := xside_step (d := d) (T₀ := T₀) d (go d (-k - 1) T₀)
    rw [← go_succ, sub_add_cancel, ih, xcut_go] at this
    split_ifs at this ⊢ <;> omega

lemma xside_adv (n : ℤ) : xside d T₀ (adv d T₀ ^ n • c00 T₀) = if 0 < n then 1 else 0 := by
  have := xside_go (d := d) (T₀ := T₀) (0 + per' G d T₀.x * n)
  rw [go_per_mul, go_zero] at this
  refine this.trans ?_
  have hp : (0 : ℤ) < per' G d T₀.x := by exact_mod_cast per'_pos d T₀.x
  have : 0 < 0 + (per' G d T₀.x : ℤ) * n ↔ 0 < n := by
    rw [zero_add]; exact ⟨fun h => pos_of_mul_pos_right h hp.le, fun h => mul_pos hp h⟩
  simp only [this]

lemma Same.smul {T U : Tile R} (h : Same T U) (δ : Deck S) : Same (T.smul δ) (U.smul δ) := by
  rcases h with rfl | rfl; exacts [.inl rfl, .inr rfl]

lemma Same.trans {T U V : Tile R} (h : Same T U) (h' : Same U V) : Same T V := by
  rcases h with rfl | rfl
  · exact h'
  rcases h' with rfl | rfl
  exacts [.inr rfl, .inl (turn_turn _)]

lemma Same.go {T U : Tile R} (h : Same T U) (d : Bool) (k : ℤ) :
    Same (go d k T) (go d k U) ∨ Same (go d k T) (go d (-k) U) := by
  rcases h with rfl | rfl
  · exact .inl (.inl rfl)
  · exact .inr (.inr (go_turn d k U))

/-- The transverse line meets each orbit along the axis at most once. -/
lemma onV_unique {T : Tile R} {n : ℤ} (h : OnV d T₀ T) (h' : OnV d T₀ (T.smul (adv d T₀ ^ n))) :
    n = 0 := by
  obtain ⟨i, hi⟩ := onV_iff.1 h
  obtain ⟨j, hj⟩ := onV_iff.1 h'
  have e : ∃ l, Same (go d (0 + per' G d T₀.x * n) T₀) (go (!d) l T₀) := by
    rw [go_per_mul, go_zero]
    have := ((hi.symm.smul _).trans hj).go (!d) (-i)
    rw [go_smul, go_neg_go, ← go_add, ← go_add] at this
    exact this.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hp : (per' G d T₀.x : ℤ) ≠ 0 := by exact_mod_cast (per'_pos (G := G) d T₀.x).ne'
  have : 0 + (per' G d T₀.x : ℤ) * n = 0 := (cross_once' e.choose_spec).1
  rw [zero_add] at this
  exact (mul_eq_zero.1 this).resolve_left hp

lemma finite_onV (T : Tile R) : {n : ℤ | OnV d T₀ (T.smul (adv d T₀ ^ n))}.Finite := by
  refine Set.Subsingleton.finite fun a ha b hb => ?_
  have := onV_unique (n := b - a) ha (by
    rw [smul_smul', ← zpow_add, sub_add_cancel]; exact hb)
  omega

/-- Along a walk, the side is constant if no tile of the walk lies on the transverse line. -/
lemma walk_const {a b : Cov S} {l : List (Ed Q)} (h : LW R a l b) :
    ∃ F : Finset (Tile R), ∀ δ : Deck S, (∀ U ∈ F, ¬ OnV d T₀ (U.smul δ)) →
      xside d T₀ (δ • a) = xside d T₀ (δ • b) := by
  induction h with
  | nil => exact ⟨∅, fun _ _ => rfl⟩
  | @cons a b _ e l s _ ih =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨U, -, rfl, rfl⟩ := s
    refine ⟨insert U F, fun δ hδ => ?_⟩
    rw [← hF δ fun V hV => hδ V (Finset.mem_insert_of_mem hV), ← sw_end]
    have := xcut_of_not (e := e.1) (hδ U (Finset.mem_insert_self _ _))
    rw [← cob_xside, cob, sub_eq_zero] at this
    exact this.symm

/-- Translating far along the axis leads to the positive side, and backwards to the other. -/
lemma xside_lim (T : Tile R) :
    (∀ᶠ N : ℕ in atTop, xside d T₀ (adv d T₀ ^ (N : ℤ) • c00 T) = 1) ∧
      ∀ᶠ N : ℕ in atTop, xside d T₀ (adv d T₀ ^ (-(N : ℤ)) • c00 T) = 0 := by
  obtain ⟨l, hl⟩ := reach_all T₀ T
  obtain ⟨F, hF⟩ := walk_const (d := d) (T₀ := T₀) hl
  have hfin : {n : ℤ | ∃ U ∈ F, OnV d T₀ (U.smul (adv d T₀ ^ n))}.Finite :=
    (F.finite_toSet.biUnion fun U _ => finite_onV (d := d) (T₀ := T₀) U).subset
      fun n ⟨U, hU, h⟩ => mem_biUnion hU h
  obtain ⟨M, hM⟩ := (hfin.image Int.natAbs).bddAbove
  have key : ∀ n : ℤ, M < n.natAbs →
      xside d T₀ (adv d T₀ ^ n • c00 T) = if 0 < n then 1 else 0 := fun n hn => by
    rw [← xside_adv]
    exact (hF _ fun U hU h => absurd (hM ⟨n, ⟨U, hU, h⟩, rfl⟩) (not_le.2 hn)).symm
  constructor
  · filter_upwards [eventually_gt_atTop M] with N hN
    rw [key N (by simpa using hN), ite_eq_left (by omega)]
  · filter_upwards [eventually_gt_atTop M] with N hN
    rw [key (-N) (by simpa using hN), ite_eq_right (by omega)]


/-! ### Flux across the transverse line -/

lemma dual_go {g : Tile R → ℤ} (hg : ∀ T, g T.turn = g T) (k : ℤ) :
    dual g d (go (!d) k T₀) = eps d * (g (go (!d) k T₀) - g (go (!d) (k - 1) T₀)) := by
  have := dual_nx g (!d) (go (!d) (k - 1) T₀) hg
  rwa [Bool.not_not, ← go_succ, sub_add_cancel] at this

lemma cd_inj {a b : Bool × Tile R} (h : cd a = cd b) : a = b ∨ a = (b.1, b.2.rv b.1) := by
  obtain ⟨d, T⟩ := a; obtain ⟨e, U⟩ := b
  unfold cd at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, h⟩ := h
  · exact .inl (by rw [h])
  · exact .inr (by rw [h])
  · exact .inr (by rw [← h, rv_rv])
  · exact .inl (by rw [← rv_rv d T, h, rv_rv])

lemma mul_cd {c k : Coch R} (hc : Anti c) (hk : Anti k) (d : Bool) (T : Tile R) :
    c (cd (d, T)).1 (cd (d, T)).2 * k (cd (d, T)).1 (cd (d, T)).2 = c d T * k d T := by
  unfold cd; split_ifs
  · rfl
  · simp only; rw [hc, hk, neg_mul_neg]

/-- The flux across the transverse line is, up to sign, the change along it. -/
lemma flux_eq {g : Tile R → ℤ} (hg : ∀ T, g T.turn = g T) (M : ℕ)
    (hM : ∀ k : ℤ, (M ≤ k ∨ k < -M) → dual g d (go (!d) k T₀) = 0)
    (E : Finset (Bool × Tile R)) (hE : ∀ e ∈ E, IsC e.1 e.2)
    (hkE : ∀ d' T, dual g d' T * cob (xside d T₀) d' T ≠ 0 → cd (d', T) ∈ E) :
    ∑ e ∈ E, dual g e.1 e.2 * cob (xside d T₀) e.1 e.2 =
      eps d * (g (go (!d) (M - 1) T₀) - g (go (!d) (-M - 1) T₀)) := by
  have hcob : (cob (xside d T₀) : Coch R) = xcut d T₀ := funext fun e => funext fun T => cob_xside d T₀ e T
  rw [hcob] at hkE ⊢
  let I := Finset.Ico (-(M : ℤ)) M
  let ι : ℤ → Bool × Tile R := fun k => cd (d, go (!d) k T₀)
  have hι : ∀ k, dual g (ι k).1 (ι k).2 * xcut d T₀ (ι k).1 (ι k).2 = dual g d (go (!d) k T₀) :=
    fun k => by
      simp only [ι]; rw [mul_cd (anti_dual g) (anti_xcut d T₀), xcut_self ⟨k, rfl⟩, mul_one]
  have hinj : Set.InjOn ι I := fun a _ b _ h => by
    rcases cd_inj h with h | h
    · exact go_inj (congrArg Prod.snd h)
    · have h' : go (!d) a T₀ = ((go (!d) b T₀).pv (!d)).turn := congrArg Prod.snd h
      exact absurd ⟨a, h'⟩ (OnL.not_turn (OnL.nx.1 (by rw [pv_nx]; exact ⟨b, rfl⟩)))
  have hsupp : ∀ e T, dual g e T * xcut d T₀ e T ≠ 0 → ∃ k ∈ I, ι k = cd (e, T) := by
    intro e T h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    obtain rfl : e = d := by by_contra hne; simp [xcut, hne] at h2
    have hI : ∀ k, dual g e (go (!e) k T₀) ≠ 0 → k ∈ I := fun k hk => by
      rw [Finset.mem_Ico]; by_contra hn; exact hk (hM k (by omega))
    by_cases hV : OnV e T₀ T
    · rcases hV with ⟨k, rfl⟩ | ⟨k, hk⟩
      · exact ⟨k, hI k h1, rfl⟩
      · have : go (!e) (k + 1) T₀ = T.rv e := by
          rw [go_succ, hk, nx_turn]; rfl
        refine ⟨k + 1, hI _ (by rw [this, anti_dual]; exact neg_ne_zero.2 h1), ?_⟩
        simp only [ι, this, cd_rv]
    · exact absurd (xcut_of_not hV) h2
  let F : Bool × Tile R → ℤ := fun e => dual g e.1 e.2 * xcut d T₀ e.1 e.2
  have e1 : ∑ e ∈ E, F e = ∑ e ∈ E ∪ I.image ι, F e :=
    Finset.sum_subset Finset.subset_union_left fun e he hne => by_contra fun h => hne (by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ((Finset.mem_union.1 he).resolve_left hne)
      have h' : dual g d (go (!d) k T₀) ≠ 0 := by rwa [← hι]
      exact hkE _ _ (by rw [xcut_self ⟨k, rfl⟩, mul_one]; exact h'))
  have e2 : ∑ e ∈ I.image ι, F e = ∑ e ∈ E ∪ I.image ι, F e :=
    Finset.sum_subset Finset.subset_union_right fun e he hne => by_contra fun h => hne (by
      obtain ⟨k, hk, e'⟩ := hsupp _ _ h
      exact Finset.mem_image.2 ⟨k, hk, e'.trans
        (cd_cd (hE e ((Finset.mem_union.1 he).resolve_right hne)))⟩)
  change ∑ e ∈ E, F e = _
  rw [e1, ← e2, Finset.sum_image hinj]
  simp only [F]
  simp only [hι, dual_go hg, ← Finset.mul_sum]
  congr 1
  have := win_tele M fun k => g (go (!d) (k - 1) T₀)
  simp only [add_sub_cancel_right] at this
  rw [← this, win]
  refine Finset.sum_nbij' (fun k => (k + M).toNat) (fun i => (i : ℤ) - M) ?_ ?_ ?_ ?_ ?_
  rotate_left 4
  · intro k hk
    simp only [I, Finset.mem_Ico] at hk
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right]
  all_goals simp [I]
  all_goals intros
  all_goals omega

/-! ### The lifted cylinder -/

/-- The developed line of tiles through `T₀` in the cover. -/
def ldev (d : Bool) (T₀ : Tile R) (s y : ℝ) : Cov S := cat (fun k u => fp d (go d k T₀) u (cl y)) s

lemma ldev_join (k : ℤ) (y : ℝ) : fp d (go d k T₀) 1 (cl y) = fp d (go d (k + 1) T₀) 0 (cl y) := by
  rw [go_succ, fp_nx _ _ (cl_mem y)]

lemma ldev_apply (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    ldev d T₀ (k + u) y = fp d (go d k T₀) u y := by
  rw [ldev, cat_apply (fun k => ldev_join k y) k hu, ← fp_cl d _ u y, ← fp_cl d _ u (cl y), cl_eq (cl_mem y)]

@[fun_prop] lemma continuous_ldev {X : Type} [TopologicalSpace X] {s y : X → ℝ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun x => ldev d T₀ (s x) (y x) :=
  (continuous_cat (P := ℝ) (seg := fun k y u => fp d (go d k T₀) u (cl y))
    (fun k => by fun_prop) fun k y => ldev_join k y).comp (hy.prodMk hs)

lemma ldev_add (k : ℤ) (s y : ℝ) : ldev d T₀ (s + k) y = ldev d (go d k T₀) s y := by
  simp only [ldev, cat, Int.floor_add_intCast, go_add]
  congr 1; push_cast; ring

lemma ldev_per (n : ℤ) (s y : ℝ) :
    ldev d T₀ (s + per' G d T₀.x * n) y = adv d T₀ ^ n • ldev d T₀ s y := by
  have := ldev_add (d := d) (T₀ := T₀) (per' G d T₀.x * n) s y
  push_cast at this
  have e := go_per_mul d T₀ n 0
  rw [zero_add, go_zero] at e
  rw [this, e]; simp only [ldev, cat, go_smul, fp_smul]

lemma proj_ldev (s y : ℝ) : pr (ldev d T₀ s y) = dev R d T₀.x (s, cl y) := by
  obtain ⟨k, u, hu, rfl⟩ := exists_int_add s
  rw [ldev_apply k hu, dev_apply R d _ k hu (cl_mem y), ← fp_cl, cl_eq hu, proj_fp _ _ hu (cl_mem y),
    go_x]

variable (R) in
/-- The lifted cylinder through the chosen tile. -/
def lcyl (v : A ⊕ B) : LStrip (annulus R v) where
  f θ t := ldev (ax v) (tl R (base G v)) (lenR G v * θ) (hgt (ax v) (cl t))
  γ := adv (ax v) (tl R (base G v))
  cont := by fun_prop
  proj θ t := by
    rw [proj_ldev, cl_eq (hgt_mem (cl_mem t)), tl_x]; rfl
  per θ t := by
    have := ldev_per (d := ax v) (T₀ := tl R (base G v)) 1 (lenR G v * θ) (hgt (ax v) (cl t))
    rw [zpow_one, tl_x] at this
    rw [← this]; congr 1; simp [lenR]; ring

lemma lcyl_apply (v : A ⊕ B) (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (lcyl R v).f ((k + u) / lenR G v) t = fp (ax v) (go (ax v) k (tl R (base G v))) u (hgt (ax v) t) := by
  change ldev _ _ _ _ = _
  rw [mul_div_cancel₀ _ (lenR_pos v).ne', ldev_apply k hu, cl_eq ht]

end
end Fried.NormalForm
