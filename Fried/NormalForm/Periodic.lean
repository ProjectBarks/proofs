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

public import Fried.NormalForm.Chains

/-! Periodic chains along a deck transformation of infinite order: a periodic 2-chain whose boundary meets finitely many orbits and has zero flux across a transverse cut is constant off finitely many orbits. -/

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

/-! ### Free actions of `ℤ` -/

/-- A free action of `ℤ`. -/
structure ZA (X : Type) where
  mv : ℤ → X → X
  zero : ∀ x, mv 0 x = x
  add : ∀ m n x, mv (m + n) x = mv m (mv n x)
  free : ∀ n x, mv n x = x → n = 0

/-- Sum over the window `[-N, N)`. -/
def win {M : Type} [AddCommGroup M] (N : ℕ) (f : ℤ → M) : M := ∑ i ∈ Finset.range (2 * N), f (i - N)

lemma win_succ {M : Type} [AddCommGroup M] (N : ℕ) (f : ℤ → M) :
    win (N + 1) f = f (-N - 1) + win N f + f N := by
  rw [win, win, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ']
  have : ∀ i : ℕ, ((i + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) = i - N := fun i => by push_cast; ring
  simp only [this]
  rw [show ((0 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) = -N - 1 by push_cast; ring,
    show ((2 * N : ℕ) : ℤ) - N = N by push_cast; ring]
  abel

lemma win_tele {M : Type} [AddCommGroup M] (N : ℕ) (f : ℤ → M) :
    win N (fun n => f (n + 1) - f n) = f N - f (-N) := by
  induction N with
  | zero => simp [win]
  | succ N ih =>
    rw [win_succ, ih]; push_cast
    rw [show -(N : ℤ) - 1 + 1 = -N by ring, show -((N : ℤ) + 1) = -N - 1 by ring]; abel

lemma win_eq {M : Type} [AddCommGroup M] (N : ℕ) {f : ℤ → M} (n : ℤ)
    (hf : ∀ m, m ≠ n → f m = 0) : win N f = if -(N : ℤ) ≤ n ∧ n < N then f n else 0 := by
  induction N with
  | zero => rw [ite_eq_right (by omega)]; simp [win]
  | succ N ih =>
    rw [win_succ, ih]
    by_cases h1 : n = -N - 1
    · subst h1; rw [hf N (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; simp
    by_cases h2 : n = N
    · subst h2; rw [hf _ (Ne.symm h1), ite_eq_right (by omega), ite_eq_left (by omega)]; simp
    rw [hf _ (Ne.symm h1), hf _ (Ne.symm h2), zero_add, add_zero]
    congr 1; apply propext; omega

lemma map_win {M M' : Type} [AddCommGroup M] [AddCommGroup M'] (φ : M →+ M') (N : ℕ) (f : ℤ → M) :
    φ (win N f) = win N fun n => φ (f n) := map_sum _ _ _

lemma win_congr {M : Type} [AddCommGroup M] (N : ℕ) {f g : ℤ → M} (h : ∀ n, f n = g n) :
    win N f = win N g := by rw [funext h]

/-- A bound valid for all elements of a finite set. -/
lemma ev_all {X : Type} (E : Finset X) {P : X → ℕ → Prop} (h : ∀ x ∈ E, ∀ᶠ N in atTop, P x N) :
    ∀ᶠ N in atTop, ∀ x ∈ E, P x N := (eventually_all_finset E).2 h

namespace ZA
variable {X : Type} (Z : ZA X)

lemma mv_neg (n : ℤ) (x : X) : Z.mv (-n) (Z.mv n x) = x := by rw [← Z.add, neg_add_cancel, Z.zero]
lemma mv_neg' (n : ℤ) (x : X) : Z.mv n (Z.mv (-n) x) = x := by rw [← Z.add, add_neg_cancel, Z.zero]

lemma inj {m n : ℤ} {x : X} (h : Z.mv m x = Z.mv n x) : m = n := by
  have := Z.free (-n + m) x (by rw [Z.add, h, Z.mv_neg]); omega

/-- Same orbit. -/
def O (x y : X) : Prop := ∃ n, Z.mv n x = y

lemma O_self (x : X) : Z.O x x := ⟨0, Z.zero x⟩
lemma O_mv (n : ℤ) (x y : X) : Z.O (Z.mv n x) y ↔ Z.O x y :=
  ⟨fun ⟨m, h⟩ => ⟨m + n, by rw [Z.add, h]⟩, fun ⟨m, h⟩ => ⟨m + -n, by rw [← Z.add]; simpa using h⟩⟩
lemma O_mv' (n : ℤ) (x y : X) : Z.O x (Z.mv n y) ↔ Z.O x y :=
  ⟨fun ⟨m, h⟩ => ⟨-n + m, by rw [Z.add, h, Z.mv_neg]⟩, fun ⟨m, h⟩ => ⟨n + m, by rw [Z.add, h]⟩⟩
lemma O_symm {x y : X} : Z.O x y → Z.O y x := fun ⟨n, h⟩ => ⟨-n, by rw [← h, Z.mv_neg]⟩
lemma O_trans {x y z : X} : Z.O x y → Z.O y z → Z.O x z :=
  fun ⟨n, h⟩ ⟨m, h'⟩ => ⟨m + n, by rw [Z.add, h, h']⟩

/-- Representative of the orbit. -/
def rep (x : X) : X := have : Nonempty X := ⟨x⟩; Classical.epsilon (Z.O x)

lemma O_rep (x : X) : Z.O x (Z.rep x) := have : Nonempty X := ⟨x⟩; Classical.epsilon_spec (p := Z.O x) ⟨x, Z.O_self x⟩

lemma rep_eq {x y : X} (h : Z.O x y) : Z.rep x = Z.rep y := by
  rw [rep, rep, show Z.O x = Z.O y from funext fun z =>
    propext ⟨Z.O_trans (Z.O_symm h), Z.O_trans h⟩]

/-- Position in the orbit. -/
def ix (x : X) : ℤ := -(Z.O_rep x).choose

lemma mv_ix (x : X) : Z.mv (Z.ix x) (Z.rep x) = x := by
  have := Z.mv_neg (Z.O_rep x).choose x
  rwa [(Z.O_rep x).choose_spec] at this

lemma ix_mv (n : ℤ) (x : X) : Z.ix (Z.mv n x) = n + Z.ix x := by
  apply Z.inj (x := Z.rep x)
  rw [Z.add, Z.mv_ix]
  rw [Z.rep_eq (y := Z.mv n x) ⟨n, rfl⟩]
  exact Z.mv_ix _

lemma ix_rep (x : X) : Z.ix (Z.rep x) = 0 := by
  have := Z.ix_mv (Z.ix x) (Z.rep x); rw [Z.mv_ix] at this; omega

/-- Translation of chains. -/
def sh (n : ℤ) : Ch X →+ Ch X := lc fun x => one (Z.mv n x)

@[simp] lemma sh_one (n : ℤ) (x : X) : Z.sh n (one x) = one (Z.mv n x) := lc_one _ _

lemma sh_sh (m n : ℤ) (c : Ch X) : Z.sh m (Z.sh n c) = Z.sh (m + n) c := by
  rw [sh, sh, lc_lc]; simp [Z.add, sh]

lemma lc_sh {M : Type} [AddCommGroup M] (f : X → M) (n : ℤ) (c : Ch X) :
    lc f (Z.sh n c) = lc (fun x => f (Z.mv n x)) c := by
  rw [sh, lc_lc]; simp

lemma mem_supp_sh {n : ℤ} {c : Ch X} {y : X} (h : y ∈ (Z.sh n c).support) :
    ∃ x ∈ c.support, Z.mv n x = y := by
  obtain ⟨x, hx, hy⟩ := mem_supp_lc h
  exact ⟨x, hx, (Finset.mem_singleton.1 (Finsupp.support_single_subset hy)).symm⟩

/-- Periodization. -/
def per (c : Ch X) (y : X) : ℤ := lc (fun x => if Z.O x y then 1 else 0) c

lemma per_sh (n : ℤ) (c : Ch X) (y : X) : Z.per (Z.sh n c) y = Z.per c y := by
  simp [per, lc_sh, O_mv]
lemma per_mv (n : ℤ) (c : Ch X) (y : X) : Z.per c (Z.mv n y) = Z.per c y := by
  simp [per, O_mv']
lemma per_add (c c' : Ch X) (y : X) : Z.per (c + c') y = Z.per c y + Z.per c' y := map_add _ _ _
lemma per_sub (c c' : Ch X) (y : X) : Z.per (c - c') y = Z.per c y - Z.per c' y := map_sub _ _ _

lemma per_supp {c : Ch X} {y : X} (h : Z.per c y ≠ 0) : ∃ x ∈ c.support, Z.O x y := by
  by_contra hn
  exact h (lc_eq_zero fun x hx => ite_eq_right fun h' => hn ⟨x, hx, h'⟩)

/-- The chain between the representative and `x`. -/
def seg (x : X) : Ch X :=
  ∑ i ∈ Finset.Ico 0 (Z.ix x), one (Z.mv i (Z.rep x)) -
    ∑ i ∈ Finset.Ico (Z.ix x) 0, one (Z.mv i (Z.rep x))

lemma tele (r : X) (a : ℤ) (k : ℕ) :
    Z.sh 1 (∑ i ∈ Finset.Ico a (a + k), one (Z.mv i r)) -
      ∑ i ∈ Finset.Ico a (a + k), one (Z.mv i r) = one (Z.mv (a + k) r) - one (Z.mv a r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Ico_right_eq_Ico_add_one (by omega),
      Finset.sum_insert (by simp), map_add, sh_one, ← Z.add, add_comm 1, sub_eq_iff_eq_add.1 ih]
    abel

lemma tele' (r : X) {a b : ℤ} (h : a ≤ b) :
    Z.sh 1 (∑ i ∈ Finset.Ico a b, one (Z.mv i r)) -
      ∑ i ∈ Finset.Ico a b, one (Z.mv i r) = one (Z.mv b r) - one (Z.mv a r) := by
  obtain ⟨k, rfl⟩ := Int.le.dest h
  exact Z.tele r a k

lemma sh_seg (x : X) : Z.sh 1 (Z.seg x) - Z.seg x = one x - one (Z.rep x) := by
  nth_rw 3 [← Z.mv_ix x]
  rw [seg, map_sub, sub_sub_sub_comm]
  rcases le_total 0 (Z.ix x) with h | h
  · rw [Z.tele' _ h, Finset.Ico_eq_empty_of_le h, Z.zero]; simp
  · rw [Z.tele' _ h, Finset.Ico_eq_empty_of_le h, Z.zero]; simp

lemma seg_supp {x y : X} (h : y ∈ (Z.seg x).support) : Z.O x y := by
  by_contra hn
  apply Finsupp.mem_support_iff.1 h
  have : ∀ a b : ℤ, lc (fun z => if z = y then (1 : ℤ) else 0)
      (∑ i ∈ Finset.Ico a b, one (Z.mv i (Z.rep x))) = 0 := fun a b => by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [lc_one, ite_eq_right]
    rintro rfl; exact hn ((Z.O_mv' _ _ _).2 (Z.O_rep x))
  rw [← lc_ind, seg, map_sub, this, this, sub_zero]

lemma push_eq_zero {c : Ch X} (h : ∀ y, Z.per c y = 0) : lc (fun x => one (Z.rep x)) c = 0 := by
  ext y
  rw [← lc_ind, lc_lc, Finsupp.coe_zero, Pi.zero_apply]
  simp only [lc_one]
  by_cases hy : Z.rep y = y
  · refine Eq.trans ?_ (h y); unfold per
    refine lc_congr fun x _ => ?_
    have : Z.rep x = y ↔ Z.O x y := ⟨fun e => e ▸ Z.O_rep x, fun e => (Z.rep_eq e).trans hy⟩
    simp [this]
  · refine lc_eq_zero fun x _ => ite_eq_right ?_
    rintro rfl; exact hy (Z.rep_eq (Z.O_rep x)).symm

/-- A chain with zero periodization is a difference. -/
lemma exists_diff {c : Ch X} (h : ∀ y, Z.per c y = 0) :
    ∃ w : Ch X, Z.sh 1 w - w = c ∧ ∀ y ∈ w.support, ∃ x ∈ c.support, Z.O x y := by
  refine ⟨lc Z.seg c, ?_, fun y hy => ?_⟩
  · have : Z.sh 1 (lc Z.seg c) - lc Z.seg c = lc (fun x => one x - one (Z.rep x)) c :=
      hom_ext (f := ((Z.sh 1).comp (lc Z.seg)) - lc Z.seg) (g := lc fun x => one x - one (Z.rep x))
        (fun x => by simp [sh_seg]) c
    rw [this, lc_sub, Z.push_eq_zero h, sub_zero]
    exact hom_ext (f := lc one) (g := AddMonoidHom.id _) (fun _ => by simp) c
  · obtain ⟨x, hx, hy⟩ := mem_supp_lc hy
    exact ⟨x, hx, Z.seg_supp hy⟩

end ZA


/-! ### Pairings depend only on coefficients -/

/-- The chosen dart of each edge. -/
def IsC (d : Bool) (T : Tile R) : Prop := can G (d, T.x) = (d, T.x)

lemma isC_rv (d : Bool) (T : Tile R) : IsC d (T.rv d) ↔ ¬ IsC d T := by
  rw [IsC, IsC, ed_rv, can_rev_iff]

/-- The chosen dart of the edge of `e`. -/
def cd (e : Bool × Tile R) : Bool × Tile R := if IsC e.1 e.2 then e else (e.1, e.2.rv e.1)

lemma isC_cd (e : Bool × Tile R) : IsC (cd e).1 (cd e).2 := by
  unfold cd; split_ifs with h; exacts [h, (isC_rv _ _).2 h]

lemma rv_ne (d : Bool) (T : Tile R) : T.rv d ≠ T := fun h => by
  have := isC_rv d T; rw [h] at this; tauto

lemma pr1_eq_sum {k : Coch R} (hk : Anti k) (E : Finset (Bool × Tile R))
    (hE : ∀ e ∈ E, IsC e.1 e.2) (z : Ch1 R) (hz : ∀ e ∈ z.support, cd e ∈ E) :
    pr1 k z = ∑ e ∈ E, co z e.1 e.2 * k e.1 e.2 := by
  have key : pr1 k z = lc (fun x => ∑ e ∈ E, co (one x) e.1 e.2 * k e.1 e.2) z := by
    refine lc_congr fun x hx => ?_
    obtain ⟨d, T⟩ := x
    have hx' := hz _ hx
    rw [Finset.sum_eq_single (cd (d, T))]
    · simp only [co, pr1_one]
      by_cases h : IsC d T
      · simp [cd, h, rv_ne]
      · have : T.rv d ≠ T := rv_ne d T
        simp [cd, h, rv_rv, this, hk d T]
    · intro e he hne
      obtain ⟨e, U⟩ := e
      simp only [co, pr1_one]
      by_cases h1 : e = d
      · subst h1
        have hc := hE _ he
        have n1 : U ≠ T := by rintro rfl; simp [cd, hc] at hne
        have n2 : U.rv e ≠ T := by
          rintro rfl
          have : ¬ IsC e (U.rv e) := (isC_rv e U).not.2 (not_not.2 hc)
          simp [cd, this, rv_rv] at hne
        simp [n1, n2]
      · simp [h1]
    · exact fun h => absurd hx' h
  rw [key]
  clear key hz
  induction z using Finsupp.induction_linear with
  | zero => simp [co]
  | add a b ha hb => simp only [map_add, ha, hb, co_add, add_mul, Finset.sum_add_distrib]
  | single x n =>
    rw [show Finsupp.single x n = n • one x by simp [one], map_zsmul, lc_one, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show co (n • one x) e.1 e.2 = n * co (one x) e.1 e.2 from map_zsmul _ _ _]; ring

lemma pr1_eq_zero {k : Coch R} (hk : Anti k) {z : Ch1 R}
    (hz : ∀ d T, k d T ≠ 0 → co z d T = 0) : pr1 k z = 0 := by
  rw [pr1_eq_sum hk (z.support.image cd) (fun e he => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he; exact isC_cd x) z
    fun e he => Finset.mem_image_of_mem _ he]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases h : k e.1 e.2 = 0
  · rw [h, mul_zero]
  · rw [hz _ _ h, zero_mul]

lemma bd1_bd2 (g : Ch (Tile R)) : bd1 (bd2 g) = 0 := by
  ext v
  rw [← lc_ind, ← pr1_cob', pr1_bd2, Finsupp.coe_zero, Pi.zero_apply]
  exact lc_eq_zero fun T _ => bd_cob _ T

lemma c00_mem (T : Tile R) : c00 T ∈ tsq T := mem_tsq T _
lemma c10_mem (d : Bool) (T : Tile R) : c10 d T ∈ tsq T := mem_tsq T _

/-- Boundaries of 2-chains have no boundary at any vertex. -/
lemma bd1_apply_eq_zero {g : Tile R → ℤ} (hg : ∀ T, g T.turn = g T) {z : Ch1 R} (v : Cov S)
    (hz : ∀ d T, (c00 T = v ∨ c10 d T = v) → co z d T = dual g d T) : bd1 z v = 0 := by
  let K := tilesIn R (isCompact_singleton (x := v))
  let g' := mkc (K.filter fun T => T.x.2 = false) g
  have hK : ∀ T, v ∈ tsq T → co2 g' T = g T := fun T hT => by
    have m1 : T ∈ K := (mem_tilesIn _).2 ⟨v, hT, rfl⟩
    have m2 : T.turn ∈ K := sq_tilesIn _ T m1
    rw [co2_eq, lc_mkc]
    simp only [smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    have e : ∀ U : Tile R, T = U.turn ↔ U = T.turn := fun U =>
      ⟨fun h => by rw [h, turn_turn], fun h => by rw [h, turn_turn]⟩
    simp only [e, Finset.sum_ite_eq', Finset.mem_filter, m1, m2, true_and, turn_x, hg]
    rcases hx : T.x with ⟨q, _ | _⟩ <;> simp [halfTurn]
  have : bd1 (z - bd2 g') v = 0 := by
    rw [← lc_ind, ← pr1_cob']
    refine pr1_eq_zero (anti_cob _) fun d T h => ?_
    rw [co_sub, co_bd2]
    have hv : c00 T = v ∨ c10 d T = v := by
      by_contra hn; push Not at hn; simp [cob, hn.1, hn.2] at h
    have h1 : v ∈ tsq T := by rcases hv with rfl | rfl; exacts [c00_mem _, c10_mem _ _]
    have h2 : v ∈ tsq (T.rv d) := by
      rcases hv with rfl | rfl
      · rw [← c10_rv d]; exact c10_mem _ _
      · rw [← c00_rv]; exact c00_mem _
    rw [hz d T hv, dual, dual, hK _ h1, hK _ h2, sub_self]
  rwa [map_sub, bd1_bd2, sub_zero] at this

/-- A symmetric function on tiles with zero boundary is constant. -/
lemma const_of_dual {g : Tile R → ℤ} (hg : ∀ T, g T.turn = g T) (h : ∀ d T, dual g d T = 0)
    (T T' : Tile R) : g T = g T' := by
  have hn : ∀ d T, g T = g (T.nx d) := fun d T => by
    have := h (!d) (T.nx d)
    rw [dual_nx g d T hg] at this
    cases d <;> simp [eps] at this <;> omega
  have hL : LInv R fun T _ => g T := ⟨fun T _ _ => hg T, fun T _ _ => hn false T, fun T _ _ => hn true T⟩
  obtain ⟨l, hl⟩ := reach_all T T'
  have : ∀ {a b l}, LW R a l b → ldesc (fun T (_ : Plane) => g T) a = ldesc (fun T _ => g T) b := by
    intro a b l hw
    induction hw with
    | nil => rfl
    | @cons a b _ e l s _ ih =>
      obtain ⟨U, -, rfl, rfl⟩ := s
      rw [← ih, U.f_nx e.1]
      exact (hL.ldesc_eq U mem00).trans ((hn _ U).trans (hL.ldesc_eq _ mem00).symm)
  rw [← hL.ldesc_eq T mem00, ← hL.ldesc_eq T' mem00]; exact this hl


/-! ### Actions of a deck transformation -/

lemma zpow_ne_one {γ : Deck S} (hγ : ∀ n : ℕ, 0 < n → γ ^ n ≠ 1) {n : ℤ} (h : γ ^ n = 1) : n = 0 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast] at h; by_contra hn; exact hγ m (by omega) h
  · rw [zpow_neg, zpow_natCast, inv_eq_one] at h; by_contra hn; exact hγ m (by omega) h

section Act
variable {γ : Deck S} (hγ : ∀ n : ℕ, 0 < n → γ ^ n ≠ 1)

/-- Action on points. -/
def zV : ZA (Cov S) where
  mv n v := γ ^ n • v
  zero v := by simp
  add m n v := by rw [zpow_add, mul_smul]
  free n v h := zpow_ne_one hγ (smul_inj (u := v) (by rw [h, one_smul]))

/-- Action on tiles. -/
def zT : ZA (Tile R) where
  mv n T := T.smul (γ ^ n)
  zero T := by rw [zpow_zero, smul_one']
  add m n T := by rw [zpow_add, smul_smul']
  free n T h := zpow_ne_one hγ (smul_inj' (T := T) (by rw [h, smul_one']))

/-- Action on darts. -/
def zE : ZA (Bool × Tile R) where
  mv n e := (e.1, e.2.smul (γ ^ n))
  zero e := by rw [zpow_zero, smul_one']
  add m n e := by rw [zpow_add, smul_smul']
  free n e h := (zT hγ).free n e.2 (congrArg Prod.snd h)

@[simp] lemma zV_mv (n : ℤ) (v : Cov S) : (zV hγ).mv n v = γ ^ n • v := rfl
@[simp] lemma zT_mv (n : ℤ) (T : Tile R) : (zT hγ).mv n T = T.smul (γ ^ n) := rfl
@[simp] lemma zE_mv (n : ℤ) (e : Bool × Tile R) : (zE hγ).mv n e = (e.1, e.2.smul (γ ^ n)) := rfl

lemma bd1_sh (n : ℤ) (c : Ch1 R) : bd1 ((zE hγ).sh n c) = (zV hγ).sh n (bd1 c) := by
  rw [ZA.sh, show bd1 (lc _ c) = _ from lc_lc _ _ c, bd1, ZA.sh, lc_lc]
  simp [c00, c10]

/-- Periodization of a 1-chain. -/
def per1 (c : Ch1 R) : Coch R := fun d T => (zE hγ).per c (d, T) - (zE hγ).per c (d, T.rv d)

lemma per1_eq (c : Ch1 R) (d : Bool) (T : Tile R) : per1 hγ c d T =
    pr1 (fun e U => (if (zE hγ).O (e, U) (d, T) then 1 else 0) -
      if (zE hγ).O (e, U) (d, T.rv d) then 1 else 0) c := (lc_sub _ _ c).symm

lemma per1_sh (n : ℤ) (c : Ch1 R) (d : Bool) (T : Tile R) :
    per1 hγ ((zE hγ).sh n c) d T = per1 hγ c d T := by simp [per1, ZA.per_sh]

/-- Periodization of a 2-chain. -/
def per2 (g : Ch (Tile R)) (T : Tile R) : ℤ := (zT hγ).per g T + (zT hγ).per g T.turn

lemma per2_turn (g : Ch (Tile R)) (T : Tile R) : per2 hγ g T.turn = per2 hγ g T := by
  rw [per2, per2, turn_turn, add_comm]

lemma per1_bd2 (g : Ch (Tile R)) (d : Bool) (T : Tile R) :
    per1 hγ (bd2 g) d T = dual (per2 hγ g) d T := by
  have e1 : ∀ (e : Bool) (U V : Tile R), (zE hγ).O (e, U) (d, V) ↔ d = e ∧ (zT hγ).O U V :=
    fun e U V => ⟨fun ⟨n, h⟩ => ⟨(congrArg Prod.fst h).symm, n, congrArg Prod.snd h⟩,
      fun ⟨h, n, h'⟩ => ⟨n, Prod.ext h.symm h'⟩⟩
  have e2 : ∀ U V : Tile R, (zT hγ).O U V.turn ↔ (zT hγ).O U.turn V := fun U V =>
    exists_congr fun n => ⟨fun h => by
      change (U.smul _).turn = V; rw [show U.smul (γ ^ n) = V.turn from h, turn_turn],
      fun h => by change U.smul _ = _; rw [← h]; simp [turn_smul]⟩
  rw [per1_eq, pr1_bd2, dual, per2, per2, ZA.per, ZA.per, ZA.per, ZA.per, ← lc_add, ← lc_add,
    ← lc_sub, ← lc_mul]
  refine lc_congr fun U _ => ?_
  cases d <;> simp [bd, eps, e1, e2] <;> ring

lemma per_bd1 (c : Ch1 R) (v : Cov S) : (zV hγ).per (bd1 c) v =
    pr1 (cob fun u => if (zV hγ).O u v then 1 else 0) c := (pr1_cob' _ c).symm

lemma win_zero {M : Type} [AddCommGroup M] (N : ℕ) : win N (fun _ => (0 : M)) = 0 := by simp [win]

lemma win_add {M : Type} [AddCommGroup M] (N : ℕ) (f g : ℤ → M) :
    win N (fun n => f n + g n) = win N f + win N g := Finset.sum_add_distrib

lemma win_sub {M : Type} [AddCommGroup M] (N : ℕ) (f g : ℤ → M) :
    win N (fun n => f n - g n) = win N f - win N g := Finset.sum_sub_distrib _ _

lemma win_lc {X : Type} (N : ℕ) (f : ℤ → X → ℤ) (c : Ch X) :
    win N (fun n => lc (f n) c) = lc (fun x => win N fun n => f n x) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [win_zero]
  | add a b ha hb => simp only [map_add, win_add, ha, hb]
  | single x n => simp [win, Finset.mul_sum]

lemma win_fsum {X : Type} (N : ℕ) (E : Finset X) (f : ℤ → X → ℤ) :
    win N (fun n => ∑ x ∈ E, f n x) = ∑ x ∈ E, win N fun n => f n x := Finset.sum_comm

/-- Indicator of a proposition. -/
def ind (p : Prop) : ℤ := if p then 1 else 0

lemma ind_pos {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := ite_eq_right h

/-- Eventually the window sum of an indicator is the orbit indicator. -/
lemma ev_ind {X : Type} (Z : ZA X) (x y : X) : ∀ᶠ N in atTop,
    (win N fun n => ind (Z.mv n x = y)) = ind (Z.O x y) := by
  by_cases hx : Z.O x y
  · obtain ⟨n, hn⟩ := id hx
    filter_upwards [eventually_gt_atTop n.natAbs] with N hN
    rw [win_eq N n fun m hm => ind_neg fun e => hm (Z.inj (e.trans hn.symm)),
      ite_eq_left (by omega), ind_pos hn, ind_pos hx]
  · exact Eventually.of_forall fun N => by
      rw [ind_neg hx, win]
      exact Finset.sum_eq_zero fun i _ => ind_neg fun e => hx ⟨_, e⟩

lemma cd_cd {e : Bool × Tile R} (h : IsC e.1 e.2) : cd e = e := ite_eq_left h

/-- The chosen darts underlying `E`. -/
def cds (E : Finset (Bool × Tile R)) : Finset (Bool × Tile R) := E.image cd

lemma isC_cds {E : Finset (Bool × Tile R)} : ∀ e ∈ cds E, IsC e.1 e.2 := fun e he => by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he; exact isC_cd x

lemma mem_cds {E : Finset (Bool × Tile R)} {e : Bool × Tile R} (h : e ∈ E) : cd e ∈ cds E :=
  Finset.mem_image_of_mem _ h

lemma ev_co (c : Ch1 R) (d : Bool) (T : Tile R) : ∀ᶠ N in atTop,
    (win N fun n => co ((zE hγ).sh n c) d T) = per1 hγ c d T := by
  have h2 : ∀ᶠ N in atTop, ∀ x ∈ c.support,
      ((win N fun n => ind ((zE hγ).mv n x = (d, T))) = ind ((zE hγ).O x (d, T))) ∧
      ((win N fun n => ind ((zE hγ).mv n x = (d, T.rv d))) =
        ind ((zE hγ).O x (d, T.rv d))) :=
    ev_all _ fun x _ => (ev_ind _ _ _).and (ev_ind _ _ _)
  refine h2.mono fun N hN => ?_
  have h3 : ∀ n, co ((zE hγ).sh n c) d T = lc (fun x => ind ((zE hγ).mv n x = (d, T)) -
      ind ((zE hγ).mv n x = (d, T.rv d))) c := fun n => by
    rw [co, pr1, ZA.lc_sh]
    refine lc_congr fun x _ => ?_
    simp [ind, Prod.ext_iff, eq_comm (a := d), eq_comm (a := T), eq_comm (a := T.rv d)]
  simp only [h3, win_lc]
  rw [per1, ZA.per, ZA.per, ← lc_sub]
  refine lc_congr fun x hx => ?_
  obtain ⟨a1, a2⟩ := hN x hx
  rw [win_sub, a1, a2]; rfl

/-- The pairing of a cochain with all translates of a chain, when only the darts of `E`
can contribute. -/
lemma ev_pair {k : Coch R} (hk : Anti k) (E : Finset (Bool × Tile R))
    (hE : ∀ e ∈ E, IsC e.1 e.2) (c : Ch1 R)
    (hkE : ∀ n, ∀ x ∈ c.support, k x.1 (x.2.smul (γ ^ n)) ≠ 0 → cd ((zE hγ).mv n x) ∈ E) :
    ∀ᶠ N in atTop, (win N fun n => pr1 k ((zE hγ).sh n c)) =
      ∑ e ∈ E, per1 hγ c e.1 e.2 * k e.1 e.2 := by
  have h1 : ∀ n, pr1 k ((zE hγ).sh n c) = ∑ e ∈ E, co ((zE hγ).sh n c) e.1 e.2 * k e.1 e.2 := by
    intro n
    rw [pr1_eq_sum hk (E ∪ cds ((zE hγ).sh n c).support) (fun e he =>
      (Finset.mem_union.1 he).elim (hE e) (isC_cds e)) _
      fun e he => Finset.mem_union_right _ (mem_cds he)]
    refine (Finset.sum_subset Finset.subset_union_left fun e he hne => ?_).symm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ((Finset.mem_union.1 he).resolve_left hne)
    obtain ⟨x, hx, rfl⟩ := (zE hγ).mem_supp_sh hy
    have h0 : k x.1 (x.2.smul (γ ^ n)) = 0 := by_contra fun h => hne (hkE n x hx h)
    rw [show k (cd ((zE hγ).mv n x)).1 (cd ((zE hγ).mv n x)).2 = 0 by
      unfold cd; split_ifs
      · exact h0
      · rw [hk]; simp [h0], mul_zero]
  simp only [h1, win_fsum]
  refine (ev_all E fun e _ => ev_co hγ c e.1 e.2).mono fun N hN =>
    Finset.sum_congr rfl fun e he => ?_
  rw [← hN e he, win, win, Finset.sum_mul]


lemma cd_rv (d : Bool) (T : Tile R) : cd (d, T.rv d) = cd (d, T) := by
  by_cases h : IsC d T
  · simp [cd, h, isC_rv, rv_rv]
  · simp [cd, h, isC_rv]

/-- All darts of the tiles of `K`. -/
def darts (K : Finset (Tile R)) : Finset (Bool × Tile R) := Finset.univ ×ˢ K

lemma mem_darts {K : Finset (Tile R)} {d : Bool} {T : Tile R} : (d, T) ∈ darts K ↔ T ∈ K := by
  simp [darts]

lemma co_mkc {c : Coch R} (hc : Anti c) {E : Finset (Bool × Tile R)}
    (hE : ∀ e ∈ E, IsC e.1 e.2) {d : Bool} {T : Tile R} (h : cd (d, T) ∈ E) :
    co (mkc E fun e => c e.1 e.2) d T = c d T := by
  have key : ∀ d T, (d, T) ∈ E → co (mkc E fun e => c e.1 e.2) d T = c d T := fun d T h => by
    rw [co, pr1, lc_mkc, Finset.sum_eq_single (d, T)]
    · simp [rv_ne]
    · intro e he hne
      obtain ⟨e, U⟩ := e
      by_cases h1 : d = e
      · subst h1
        have n1 : T ≠ U := fun h => hne (by rw [h])
        have n2 : T.rv d ≠ U := by
          rintro rfl; exact (isC_rv d T).1 (hE _ he) (hE _ h)
        simp [n1, n2]
      · simp [h1]
    · exact fun h' => absurd h h'
  by_cases hC : IsC d T
  · rw [cd_cd hC] at h; exact key d T h
  · rw [← cd_rv, cd_cd ((isC_rv d T).2 hC)] at h
    have := anti_co (mkc E fun e => c e.1 e.2) d T
    rw [key _ _ h, hc] at this; omega

/-- The periodization of the boundary of `c` vanishes if `c` periodizes to a boundary. -/
lemma per_bd1_eq_zero {g : Tile R → ℤ} (hg : ∀ T, g T.turn = g T) {c : Ch1 R}
    (hc : ∀ d T, per1 hγ c d T = dual g d T) (v : Cov S) : (zV hγ).per (bd1 c) v = 0 := by
  let k : Coch R := cob fun u => ind (u = v)
  let K := tilesIn R (isCompact_singleton (x := v))
  let E := cds (darts K)
  have hmem : ∀ d T, (c00 T = v ∨ c10 d T = v) → cd (d, T) ∈ E := fun d T hv =>
    mem_cds (mem_darts.2 ((mem_tilesIn _).2
      ⟨v, by rcases hv with rfl | rfl; exacts [c00_mem _, c10_mem _ _], rfl⟩))
  have hkE : ∀ n, ∀ x ∈ c.support, k x.1 (x.2.smul (γ ^ n)) ≠ 0 → cd ((zE hγ).mv n x) ∈ E :=
    fun n x _ h => by
    refine hmem _ _ ?_
    by_contra hn; push Not at hn; simp [k, cob, ind, hn.1, hn.2] at h
  have hR : ∑ e ∈ E, per1 hγ c e.1 e.2 * k e.1 e.2 = 0 := by
    let z := mkc E fun e => dual g e.1 e.2
    have hz : bd1 z v = 0 := bd1_apply_eq_zero hg v fun d T hv =>
      co_mkc (anti_dual g) isC_cds (hmem d T hv)
    rw [← hz, ← lc_ind, ← pr1_cob', pr1, lc_mkc]
    simp [hc, k, ind, cob]
  have h2 : ∀ᶠ N in atTop, ∀ x ∈ c.support,
      ((win N fun n => ind ((zV hγ).mv n (c10 x.1 x.2) = v)) = ind ((zV hγ).O (c10 x.1 x.2) v)) ∧
      ((win N fun n => ind ((zV hγ).mv n (c00 x.2) = v)) = ind ((zV hγ).O (c00 x.2) v)) :=
    ev_all _ fun x _ => (ev_ind _ _ _).and (ev_ind _ _ _)
  obtain ⟨N, hN, hN2⟩ := ((ev_pair hγ (k := k) (anti_cob _) E isC_cds c hkE).and h2).exists
  rw [← hR, ← hN, per_bd1]
  simp only [pr1, ZA.lc_sh, win_lc]
  refine lc_congr fun x hx => ?_
  obtain ⟨a1, a2⟩ := hN2 x hx
  simp only [k, cob, win_sub]
  exact congrArg₂ (· - ·) a1.symm a2.symm

/-- A fundamental piece of a periodic cochain supported in finitely many orbits. -/
lemma exists_piece {c : Coch R} (hc : Anti c) (hinv : ∀ (n : ℤ) d T, c d (T.smul (γ ^ n)) = c d T)
    (F : Finset (Tile R)) (hF : ∀ d T, c d T ≠ 0 → ∃ U ∈ F, (zT hγ).O U T) :
    ∃ c₀ : Ch1 R, ∀ d T, per1 hγ c₀ d T = c d T := by
  let E : Finset (Bool × Tile R) := ((darts F).image (zE hγ).rep).filter fun e => IsC e.1 e.2
  have hO : ∀ (e d : Bool) (U T : Tile R), (zE hγ).O (e, U) (d, T) ↔ e = d ∧ (zT hγ).O U T :=
    fun e d U T => ⟨fun ⟨n, h⟩ => ⟨congrArg Prod.fst h, n, congrArg Prod.snd h⟩,
      fun ⟨h, n, h'⟩ => ⟨n, Prod.ext h h'⟩⟩
  have hrep : ∀ e ∈ E, (zE hγ).rep e = e := fun e he => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 he).1
    exact ((zE hγ).rep_eq ((zE hγ).O_rep x)).symm
  have hsum : ∀ d T, (zE hγ).per (mkc E fun e => c e.1 e.2) (d, T) =
      if IsC d T then c d T else 0 := fun d T => by
    rw [ZA.per, lc_mkc]
    have hC : (zE hγ).O ((zE hγ).rep (d, T)) (d, T) := (zE hγ).O_symm ((zE hγ).O_rep _)
    have huniq : ∀ e ∈ E, e ≠ (zE hγ).rep (d, T) →
        c e.1 e.2 • (if (zE hγ).O e (d, T) then (1 : ℤ) else 0) = 0 := fun e he hne => by
      rw [ite_eq_right fun h => hne ((hrep e he).symm.trans ((zE hγ).rep_eq h)), smul_zero]
    obtain ⟨⟨e, U⟩, hr⟩ : ∃ r, (zE hγ).rep (d, T) = r := ⟨_, rfl⟩
    rw [hr] at hC huniq
    obtain ⟨rfl, n, hn⟩ := (hO _ _ _ _).1 hC
    simp only [zT_mv] at hn
    subst hn
    have hO' : (zE hγ).O (e, U) (e, U.smul (γ ^ n)) := ⟨n, rfl⟩
    have hCe : IsC e (U.smul (γ ^ n)) ↔ IsC e U := Iff.rfl
    simp only [hCe, hinv]
    by_cases h : IsC e U
    · rw [ite_eq_left h]
      by_cases hm : (e, U) ∈ E
      · rw [Finset.sum_eq_single_of_mem _ hm huniq, ite_eq_left hO']; simp
      · rw [Finset.sum_eq_zero fun x hx => huniq x hx fun e' => hm (e' ▸ hx)]
        by_contra hne
        obtain ⟨V, hV, hVO⟩ := hF e U (Ne.symm hne)
        refine hm (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(e, V), mem_darts.2 hV, ?_⟩, h⟩)
        rw [← hr]; exact (zE hγ).rep_eq ((hO _ _ _ _).2 ⟨rfl, ((zT hγ).O_mv' n V U).2 hVO⟩)
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun x hx => huniq x hx fun e' =>
        h (by subst e'; exact (Finset.mem_filter.1 hx).2)
  refine ⟨mkc E fun e => c e.1 e.2, fun d T => ?_⟩
  rw [per1, hsum, hsum]
  by_cases h : IsC d T
  · simp [h, isC_rv]
  · simp [h, isC_rv, hc d T]

/-- **A periodic 2-chain with zero flux is constant off finitely many orbits.** -/
theorem const_of_flux {g : Tile R → ℤ} (hg : ∀ T, g T.turn = g T)
    (hinv : ∀ (n : ℤ) T, g (T.smul (γ ^ n)) = g T)
    (F : Finset (Tile R)) (hF : ∀ d T, dual g d T ≠ 0 → ∃ U ∈ F, (zT hγ).O U T)
    {χ : Cov S → ℤ} (hχ : ∀ T : Tile R, (∀ᶠ N : ℕ in atTop, χ (γ ^ (N : ℤ) • c00 T) = 1) ∧
      ∀ᶠ N : ℕ in atTop, χ (γ ^ (-(N : ℤ)) • c00 T) = 0)
    (hflux : ∀ E : Finset (Bool × Tile R), (∀ e ∈ E, IsC e.1 e.2) →
      (∀ d T, dual g d T * cob χ d T ≠ 0 → cd (d, T) ∈ E) →
      ∑ e ∈ E, dual g e.1 e.2 * cob χ e.1 e.2 = 0) (T₁ : Tile R) :
    ∃ (F' : Finset (Tile R)) (m : ℤ), ∀ T, (∀ U ∈ F', ¬ (zT hγ).O U T ∧ ¬ (zT hγ).O U T.turn) →
      g T = m := by
  have hdi : ∀ (n : ℤ) d T, dual g d (T.smul (γ ^ n)) = dual g d T := fun n d T => by
    rw [dual, dual, rv_smul, hinv, hinv]
  obtain ⟨c₀, hc₀⟩ := exists_piece hγ (anti_dual g) hdi F hF
  obtain ⟨w, hw, hws⟩ := (zV hγ).exists_diff (per_bd1_eq_zero hγ hg hc₀)
  have hwv : ∀ v ∈ w.support, IsV R v := fun v hv => by
    obtain ⟨x, hx, n, rfl⟩ := hws v hv
    obtain ⟨T, rfl⟩ := isV_bd1 hx
    exact ⟨T.smul (γ ^ n), rfl⟩
  have hχv : ∀ v, IsV R v → (∀ᶠ N : ℕ in atTop, χ (γ ^ (N : ℤ) • v) = 1) ∧
      ∀ᶠ N : ℕ in atTop, χ (γ ^ (-(N : ℤ)) • v) = 0 := fun v ⟨T, h⟩ => h ▸ hχ T
  -- the finite set of relevant darts
  have hfin : ∀ x : Bool × Tile R, {n : ℤ | cob χ x.1 (x.2.smul (γ ^ n)) ≠ 0}.Finite := by
    rintro ⟨d, T⟩
    obtain ⟨a1, a2⟩ := hχ T
    obtain ⟨b1, b2⟩ := hχv _ ⟨_, (c10_eq d T).symm⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((a1.and a2).and (b1.and b2))
    refine (Set.finite_Icc (-(N : ℤ)) N).subset fun n hn => ?_
    by_contra hout
    rw [mem_Icc, not_and_or, not_le, not_le] at hout
    apply hn
    change χ (γ ^ n • c10 d T) - χ (γ ^ n • c00 T) = 0
    rcases hout with h | h
    · obtain ⟨M, rfl⟩ : ∃ M : ℕ, n = -M := ⟨n.natAbs, by omega⟩
      rw [(hN M (by omega)).1.2, (hN M (by omega)).2.2, sub_self]
    · obtain ⟨M, rfl⟩ : ∃ M : ℕ, n = M := ⟨n.toNat, by omega⟩
      rw [(hN M (by omega)).1.1, (hN M (by omega)).2.1, sub_self]
  let E := cds (c₀.support.biUnion fun x => (hfin x).toFinset.image fun n => (zE hγ).mv n x)
  have hkE : ∀ n, ∀ x ∈ c₀.support, cob χ x.1 (x.2.smul (γ ^ n)) ≠ 0 →
      cd ((zE hγ).mv n x) ∈ E := fun n x hx h =>
    mem_cds (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ ((hfin x).mem_toFinset.2 h)⟩)
  have hfl := hflux E isC_cds fun d T h => by
    have hp : per1 hγ c₀ d T ≠ 0 := by rw [hc₀]; exact left_ne_zero_of_mul h
    have hk0 := right_ne_zero_of_mul h
    by_cases h1 : (zE hγ).per c₀ (d, T) = 0
    · obtain ⟨⟨e, U⟩, hx, n, hn⟩ := (zE hγ).per_supp (y := (d, T.rv d)) fun h2 => hp (by
        rw [per1, h1, h2, sub_self])
      simp only [zE_mv, Prod.mk.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      have := hkE n (e, U) hx (by simp only; rw [hn, anti_cob]; exact neg_ne_zero.2 hk0)
      rwa [zE_mv, hn, cd_rv] at this
    · obtain ⟨⟨e, U⟩, hx, n, hn⟩ := (zE hγ).per_supp h1
      simp only [zE_mv, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact hkE n _ hx hk0
  have hlim : ∀ᶠ N : ℕ in atTop, ∀ v ∈ w.support,
      χ (γ ^ (N : ℤ) • v) = 1 ∧ χ (γ ^ (-(N : ℤ)) • v) = 0 :=
    ev_all _ fun v hv => (hχv v (hwv v hv)).1.and (hχv v (hwv v hv)).2
  obtain ⟨N, hN, hN2⟩ := ((ev_pair hγ (anti_cob χ) E isC_cds c₀ hkE).and hlim).exists
  simp only [hc₀, hfl] at hN
  have htel : ∀ n, pr1 (cob χ) ((zE hγ).sh n c₀) =
      lc χ ((zV hγ).sh (n + 1) w) - lc χ ((zV hγ).sh n w) := fun n => by
    rw [pr1_cob', bd1_sh, ← hw, map_sub, map_sub, ZA.sh_sh]
  rw [win_congr N htel, win_tele N fun n => lc χ ((zV hγ).sh n w), ZA.lc_sh, ZA.lc_sh,
    lc_eq_zero (f := fun x => χ ((zV hγ).mv (-N) x)) fun v hv => (hN2 v hv).2, sub_zero,
    lc_congr (f := fun x => χ ((zV hγ).mv N x)) (g := fun _ => (1 : ℤ)) fun v hv => (hN2 v hv).1] at hN
  obtain ⟨f, hf⟩ := exists_fill0 T₁ hwv hN
  obtain ⟨g₀, hg₀⟩ := exists_fill (z := c₀ - ((zE hγ).sh 1 f - f)) (by
    rw [map_sub, map_sub, bd1_sh, hf, hw, sub_self]) T₁
  have hD : ∀ d T, dual (fun T => g T - per2 hγ g₀ T) d T = 0 := fun d T => by
    rw [dual_sub, ← hc₀, ← per1_bd2]
    have : per1 hγ (bd2 g₀) d T = per1 hγ (c₀ - ((zE hγ).sh 1 f - f)) d T := by
      rw [← sub_eq_zero]
      have e : ∀ a b : Ch1 R, per1 hγ a d T - per1 hγ b d T = per1 hγ (a - b) d T := fun a b => by
        simp only [per1_eq, map_sub]
      rw [e, per1_eq]
      refine pr1_eq_zero (fun e U => ?_) fun e U _ => by rw [co_sub, hg₀, co_bd2, sub_self]
      have o : ∀ V W : Tile R, (zE hγ).O (e, V.rv e) (d, W) ↔ (zE hγ).O (e, V) (d, W.rv d) :=
        fun V W => by
          by_cases h : e = d
          · subst h
            refine exists_congr fun n => ?_
            simp only [zE_mv, Prod.mk.injEq, true_and, ← rv_smul]
            exact ⟨fun h => by rw [← h, rv_rv], fun h => by rw [h, rv_rv]⟩
          · simp [ZA.O, h]
      rw [o, o, rv_rv]; ring
    rw [this]
    simp only [per1, ZA.per_sub, ZA.per_sh]; ring
  have hC := const_of_dual (g := fun T => g T - per2 hγ g₀ T)
    (fun T => by rw [hg, per2_turn]) hD
  refine ⟨g₀.support, g T₁ - per2 hγ g₀ T₁, fun T hT => ?_⟩
  have z1 : (zT hγ).per g₀ T = 0 := by_contra fun h => by
    obtain ⟨U, hU, hO⟩ := (zT hγ).per_supp h; exact (hT U hU).1 hO
  have z2 : (zT hγ).per g₀ T.turn = 0 := by_contra fun h => by
    obtain ⟨U, hU, hO⟩ := (zT hγ).per_supp h; exact (hT U hU).2 hO
  have := hC T T₁
  simpa [per2, z1, z2] using this

end Act

end
end Fried.NormalForm
