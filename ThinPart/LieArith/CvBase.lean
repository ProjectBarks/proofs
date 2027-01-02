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

public import ThinPart.LieArith.CvGauss

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)


/-! # Positive roots, reflections, and generation of unipotent groups by root groups -/

open Shared.Tor (ev_add' ev_smul' pr_self)

/-- Every root has coordinates of one sign. -/
def Sgn (S : RSys) : Prop := ∀ i, (∀ j, 0 ≤ S.A i j) ∨ ∀ j, S.A i j ≤ 0

/-- The height of a root. -/
def hgt (S : RSys) (i : Fin S.m) : ℤ := S.ev (fun _ => 1) i

/-- The height outside the `j`-th coordinate. -/
def hgt' (S : RSys) (j : Fin S.r) (i : Fin S.m) : ℤ := S.ev (Pi.single j (-1) + fun _ => 1) i

/-- The standard regular coweight. -/
def μ0 (S : RSys) : Fin S.r → ℤ := lift S fun _ => 1

/-- The coweight vanishing on the `j`-th simple root. -/
def μj (S : RSys) (j : Fin S.r) : Fin S.r → ℤ := lift S (Pi.single j (-1) + fun _ => 1)

/-- The invariant form on coweights. -/
def kap (S : RSys) (w w' : Fin S.r → ℤ) : ℤ := ∑ l, S.ev w l * S.ev w' l

section Comb
variable {S : RSys}

theorem hgt_eq (i : Fin S.m) : hgt S i = ∑ j, S.A i j := by simp [hgt, RSys.ev_apply]
theorem hgt'_eq (j : Fin S.r) (i : Fin S.m) : hgt' S j i = hgt S i - S.A i j := by
  rw [hgt', ev_add', hgt]; simp [RSys.ev_apply, Pi.single_apply]; ring
@[simp] theorem hgt_s (j : Fin S.r) : hgt S (S.s j) = 1 := S.ev_s _ _
@[simp] theorem hgt_neg (i : Fin S.m) : hgt S (S.neg i) = -hgt S i := S.ev_neg _ _
@[simp] theorem hgt'_s (j : Fin S.r) : hgt' S j (S.s j) = 0 := by simp [hgt']
@[simp] theorem hgt'_neg (j : Fin S.r) (i : Fin S.m) : hgt' S j (S.neg i) = -hgt' S j i :=
  S.ev_neg _ _

theorem hgt'_sum (j : Fin S.r) (i : Fin S.m) : hgt' S j i = ∑ l ∈ univ.erase j, S.A i l := by
  rw [hgt'_eq, hgt_eq, ← add_sum_erase _ _ (mem_univ j)]; ring

theorem pr_s (j : Fin S.r) (i : Fin S.m) : pr S (S.s j) i = S.cor i j := S.ev_s _ _

theorem pr_eq_sum (i l : Fin S.m) : pr S i l = ∑ j, S.A i j * pr S (S.s j) l := by
  simp only [pr_s]; simp [pr, RSys.ev_apply]

theorem C_self (j : Fin S.r) : S.C j j = 2 := by
  rw [← S.cor_s, ← pr_s, pr_self]

theorem ev_rfc (i l : Fin S.m) (w : Fin S.r → ℤ) : S.ev (rfc S i w) l = rf S i (S.A l) ⬝ᵥ w :=
  (rf_dot S i _ w).symm

theorem rf_s (j : Fin S.r) (i : Fin S.m) (l : Fin S.r) :
    rf S (S.s j) (S.A i) l = S.A i l - if l = j then pr S i (S.s j) else 0 := by
  simp [rf, S.A_s, Pi.single_apply]; rfl

namespace Sgn
variable (hS : Sgn S)
include hS

theorem nonneg {i : Fin S.m} (h : 0 < hgt S i) (j : Fin S.r) : 0 ≤ S.A i j :=
  (hS i).elim (· j) fun h' => absurd h (not_lt.2 (by rw [hgt_eq]; exact sum_nonpos fun l _ => h' l))

theorem ne (i : Fin S.m) : hgt S i ≠ 0 := fun h => by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.ne i)
  rw [hgt_eq] at h
  rcases hS i with h' | h'
  · exact hj ((sum_eq_zero_iff_of_nonneg fun l _ => h' l).1 h j (mem_univ j))
  · exact hj ((sum_eq_zero_iff_of_nonpos fun l _ => h' l).1 h j (mem_univ j))

theorem rgl : Rgl S (μ0 S) := fun i => by
  rw [μ0, dg_lift]; exact mul_ne_zero (det_sq_pos S).ne' (hS.ne i)

theorem pos_of {i : Fin S.m} {j : Fin S.r} (h : 0 < S.A i j) : 0 < hgt S i := by
  rcases lt_or_gt_of_ne (hS.ne i) with h' | h'
  · have := hS.nonneg (i := S.neg i) (by rw [hgt_neg]; omega) j
    rw [S.A_neg, Pi.neg_apply] at this; omega
  · exact h'

theorem exists_pr {i : Fin S.m} (h : 0 < hgt S i) : ∃ j, 0 < pr S (S.s j) i := by
  by_contra! hc
  have : pr S i i ≤ 0 := by
    rw [pr_eq_sum]; exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hS.nonneg h j) (hc j)
  rw [pr_self] at this; omega

end Sgn

theorem dg_μ0_pos {i : Fin S.m} : 0 < dg S (μ0 S) i ↔ 0 < hgt S i := by
  rw [μ0, dg_lift]; exact mul_pos_iff_of_pos_left (det_sq_pos S)
theorem dg_μj_pos {j : Fin S.r} {i : Fin S.m} : 0 < dg S (μj S j) i ↔ 0 < hgt' S j i := by
  rw [μj, dg_lift]; exact mul_pos_iff_of_pos_left (det_sq_pos S)
theorem dg_nμ0_pos {i : Fin S.m} : 0 < dg S (-μ0 S) i ↔ 0 < hgt S (S.neg i) := by
  rw [dg_negμ, ← dg_neg, dg_μ0_pos]
theorem dg_nμj_pos {j : Fin S.r} {i : Fin S.m} :
    0 < dg S (-μj S j) i ↔ 0 < hgt' S j (S.neg i) := by
  rw [dg_negμ, ← dg_neg, dg_μj_pos]

theorem kap_pos {w : Fin S.r → ℤ} {i : Fin S.m} (h : S.ev w i ≠ 0) : 0 < kap S w w :=
  (mul_self_pos.2 h).trans_le (single_le_sum (f := fun l => S.ev w l * S.ev w l)
    (fun _ _ => mul_self_nonneg _) (mem_univ i))

theorem kap_cor_pos (i : Fin S.m) : 0 < kap S (S.cor i) (S.cor i) :=
  kap_pos (i := i) (by rw [S.ev_cor]; norm_num)

theorem kap_rfc (i : Fin S.m) (w w' : Fin S.r → ℤ) :
    kap S (rfc S i w) w' - kap S w (rfc S i w') =
      S.ev w' i * kap S w (S.cor i) - S.ev w i * kap S (S.cor i) w' := by
  simp only [kap, rfc, ev_sub', ev_smul', mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- `π` is the reflection of the root `i`. -/
def IsRf (S : RSys) (i : Fin S.m) (π : Equiv.Perm (Fin S.m)) : Prop :=
  ∀ a, S.A (π a) = rf S i (S.A a)

theorem IsRf.kp {i : Fin S.m} {π : Equiv.Perm (Fin S.m)} (hπ : IsRf S i π) (w : Fin S.r → ℤ) :
    S.ev w i * kap S (S.cor i) (S.cor i) = 2 * kap S (S.cor i) w := by
  have h1 : ∀ w a, S.ev (rfc S i w) a = S.ev w (π a) := fun w a => by
    rw [ev_rfc, ev_dot S w, hπ]
  have h2 : ∀ a, π (π a) = a := fun a => S.inj (by rw [hπ, hπ, rf_rf])
  have inv : kap S (rfc S i (S.cor i)) w = kap S (S.cor i) (rfc S i w) :=
    Fintype.sum_equiv π _ _ fun a => by simp only [h1, h2]
  have := kap_rfc i (S.cor i) w
  rw [inv, sub_self, S.ev_cor] at this; linarith

theorem kap_comm (w w' : Fin S.r → ℤ) : kap S w w' = kap S w' w :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem pr_pos_comm {i l : Fin S.m} {π π' : Equiv.Perm (Fin S.m)} (hπ : IsRf S i π)
    (hπ' : IsRf S l π') (h : 0 < pr S i l) : 0 < pr S l i := by
  have h1 := hπ.kp (S.cor l)
  have h2 := hπ'.kp (S.cor i)
  have h4 := kap_comm (S.cor l) (S.cor i)
  have h3 : 0 < S.ev (S.cor l) i * kap S (S.cor i) (S.cor i) := mul_pos h (kap_cor_pos i)
  exact pos_of_mul_pos_left (show 0 < S.ev (S.cor i) l * kap S (S.cor l) (S.cor l) by omega)
    (kap_cor_pos l).le

theorem rf_self (i : Fin S.m) : rf S i (S.A i) = S.A (S.neg i) := by
  rw [rf, show S.A i ⬝ᵥ S.cor i = 2 from S.two i, S.A_neg, two_smul]; abel

theorem IsRf.self {i : Fin S.m} {π : Equiv.Perm (Fin S.m)} (hπ : IsRf S i π) : π i = S.neg i :=
  S.inj ((hπ i).trans (rf_self i))

theorem IsRf.neg {i : Fin S.m} {π : Equiv.Perm (Fin S.m)} (hπ : IsRf S i π) : π (S.neg i) = i :=
  S.inj (by rw [hπ, ← rf_self, rf_rf])

theorem hgt_rf {j : Fin S.r} {π : Equiv.Perm (Fin S.m)} (hπ : IsRf S (S.s j) π) (i : Fin S.m) :
    hgt S (π i) = hgt S i - pr S i (S.s j) := by
  rw [hgt_eq, hgt_eq]; simp [rf_s, hπ i, sum_sub_distrib]

end Comb

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {μ : Fin X.S.r → ℤ}

/-! ### Reflections -/

theorem cst_rfc (i : Fin X.S.m) (w : Fin X.S.r → ℤ) :
    cst F w - X.S.ev (cst F w) i • cst F (X.S.cor i) = cst F (rfc X.S i w) := by
  ext j; rw [ev_cst]; simp [rfc, cst]

/-- The permutation induced by the Weyl element of `i`. -/
def wπ (P : Rep X F) (i : Fin X.S.m) : Equiv.Perm (Fin X.S.m) := (nc_W (P := P) i).tr.perm

theorem pm_W (i : Fin X.S.m) : Pm P (P.W i 1) (P.wπ i) := (nc_W i).pm

theorem isRf (i : Fin X.S.m) : IsRf X.S i (P.wπ i) := fun a => by
  set b := P.wπ i a
  have : rf X.S i (X.S.A b) = X.S.A a := funext fun j => by
    have h := (pm_W (P := P) i).cart (cst F (Pi.single j 1))
    rw [ac_W_cart, cst_rfc] at h
    have h2 := congrArg (fun t => X.S.ev t b) (P.R.cart_injective h)
    simp only [b, (pm_W (P := P) i).isAut.ev_act, ev_cst, ev_rfc, Int.cast_inj] at h2
    rw [ev_dot, dotProduct_single, dotProduct_single, mul_one, mul_one] at h2
    exact h2
  rw [← this, rf_rf]

include P in
theorem red {j : Fin X.S.r} {i : Fin X.S.m} (h : ∀ l, l ≠ j → X.S.A i l = 0) :
    i = X.S.s j ∨ i = X.S.neg (X.S.s j) := by
  have e : X.S.A i = X.S.A i j • X.S.A (X.S.s j) := funext fun l => by
    by_cases hl : l = j
    · subst hl; simp [X.S.A_s]
    · simp [h l hl, hl, X.S.A_s]
  have h2 : X.S.A i j * pr X.S (X.S.s j) i = 2 := by
    rw [← pr_self X.S i, pr_eq_sum i i, sum_eq_single j (fun l _ hl => by rw [h l hl, zero_mul])
      (by simp)]
  have two : ∀ i, X.S.A i = X.S.A (X.S.s j) + X.S.A (X.S.s j) → False := fun i e =>
    P.R.sum_ne _ _ _ e (P.hc.alt _)
  have hk : X.S.A i j = 1 ∨ X.S.A i j = -1 ∨ X.S.A i j = 2 ∨ X.S.A i j = -2 := by
    have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ h2)
    have := Nat.le_of_dvd (by norm_num) this
    have h0 : X.S.A i j ≠ 0 := fun h0 => by simp [h0] at h2
    change (X.S.A i j).natAbs ≤ 2 at this
    omega
  rcases hk with hk | hk | hk | hk <;> rw [hk] at e
  · exact .inl (X.S.inj (by rw [e, one_smul]))
  · exact .inr (X.S.inj (by rw [e, X.S.A_neg, neg_one_smul]))
  · exact (two i (by rw [e, two_smul])).elim
  · exact (two (X.S.neg i) (by rw [X.S.A_neg, e, neg_smul, neg_neg, two_smul])).elim

include P in
theorem hgt'_pos (hS : Sgn X.S) {j : Fin X.S.r} {i : Fin X.S.m} :
    0 < hgt' X.S j i ↔ 0 < hgt X.S i ∧ i ≠ X.S.s j := by
  have side : ∀ i, 0 < hgt X.S i → i ≠ X.S.s j → 0 < hgt' X.S j i := fun i hi hne => by
    rw [hgt'_sum]
    by_contra! h0
    have := (sum_eq_zero_iff_of_nonneg fun l _ => hS.nonneg hi l).1
      (le_antisymm h0 (sum_nonneg fun l _ => hS.nonneg hi l))
    rcases red (P := P) (j := j) fun l hl => this l (mem_erase.2 ⟨hl, mem_univ l⟩) with h | h
    · exact hne h
    · rw [h, hgt_neg, hgt_s] at hi; omega
  constructor
  · intro h
    refine ⟨?_, by rintro rfl; simp at h⟩
    rcases lt_or_gt_of_ne (hS.ne i) with h' | h'
    · have : 0 ≤ hgt' X.S j (X.S.neg i) := by
        rw [hgt'_sum]; exact sum_nonneg fun l _ => hS.nonneg (by rw [hgt_neg]; omega) l
      rw [hgt'_neg] at this; omega
    · exact h'
  · exact fun h => side i h.1 h.2

include P in
/-- Induction along simple reflections. -/
theorem ind_rf (hS : Sgn X.S) {p : Fin X.S.m → Prop} (h1 : ∀ j, p (X.S.s j))
    (h2 : ∀ j i, p i → p (P.wπ (X.S.s j) i)) (h3 : ∀ i, p i → p (X.S.neg i)) (i : Fin X.S.m) :
    p i := by
  have key : ∀ n : ℕ, ∀ i, hgt X.S i = n → 0 < hgt X.S i → p i := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hn hi
      by_cases hs : ∃ j, i = X.S.s j
      · obtain ⟨j, rfl⟩ := hs; exact h1 j
      obtain ⟨j, hj⟩ := hS.exists_pr hi
      have hr := isRf (P := P) (X.S.s j)
      have hp := pr_pos_comm hr (isRf (P := P) i) hj
      have hne : i ≠ X.S.s j := fun e => hs ⟨j, e⟩
      obtain ⟨l, hl, hl0⟩ := exists_ne_zero_of_sum_ne_zero
        (show ∑ l ∈ univ.erase j, X.S.A i l ≠ 0 by
          rw [← hgt'_sum]; exact ((hgt'_pos (P := P) hS).2 ⟨hi, hne⟩).ne')
      have hl' := (mem_erase.1 hl).1
      have hpos : 0 < hgt X.S (P.wπ (X.S.s j) i) := hS.pos_of (j := l) (by
        rw [hr, rf_s, if_neg hl', sub_zero]; have := hS.nonneg hi l; omega)
      have := hgt_rf hr i
      have := h2 j _ (ih _ (by omega) _ (Int.toNat_of_nonneg hpos.le).symm hpos)
      rwa [show P.wπ (X.S.s j) (P.wπ (X.S.s j) i) = i from X.S.inj (by rw [hr, hr, rf_rf])] at this
  rcases lt_or_gt_of_ne (hS.ne i) with h | h
  · have h' : 0 < hgt X.S (X.S.neg i) := by rw [hgt_neg]; omega
    simpa [X.S.neg_neg] using h3 _ (key _ _ (Int.toNat_of_nonneg h'.le).symm h')
  · exact key _ _ (Int.toNat_of_nonneg h.le).symm h

/-! ### Generation by root groups -/

variable (P μ) in
/-- The displacement of the grading element. -/
def dsp (u : Pr X F) : Vec X.D F := ac u (P.H μ) - P.H μ

theorem dsp_E {k : ℤ} (hk : 1 ≤ k) {x : Vec X.D F} (hx : UpV (X.dl μ) k x) {l : Fin X.D}
    (hl : X.dl μ l ≤ k) : P.dsp μ (P.E x) l = -(X.dl μ l * x l) := by
  have := P.ac_E_sub hk hx (P.upV_cart (cst F (X.S.C *ᵥ μ)) μ) l (by omega)
  rw [Pi.sub_apply, sub_eq_zero, br_swap P.hc, Pi.neg_apply, ← H, br_H] at this
  exact this

theorem dsp_mul {k : ℤ} (hk : 1 ≤ k) {x y : Vec X.D F} (hx : UpV (X.dl μ) k x)
    (hy : UpV (X.dl μ) k y) {l : Fin X.D} (hl : X.dl μ l ≤ k) :
    P.dsp μ (P.E x * P.E y) l = P.dsp μ (P.E x) l + P.dsp μ (P.E y) l := by
  have h1 : UpV (X.dl μ) k (P.dsp μ (P.E y)) := by
    have := ((P.up_ad hy).exp_sub (by omega)).mv (P.upV_cart (cst F (X.S.C *ᵥ μ)) μ)
    rwa [sub_mulVec, one_mulVec, ← coe_E_snd (P.nil_of_upV (hy.mono hk)), add_zero] at this
  have h2 := ((P.up_ad hx).exp_sub (by omega)).mv h1 l (by omega)
  rw [sub_mulVec, one_mulVec, ← coe_E_snd (P.nil_of_upV (hx.mono hk))] at h2
  change (ac (P.E x) (ac (P.E y) (P.H μ) - P.H μ) - (ac (P.E y) (P.H μ) - P.H μ)) l = 0 at h2
  simp only [dsp, ac_mul, ac_sub, Pi.sub_apply, Pi.add_apply] at h2 ⊢
  linear_combination h2

/-- A subgroup containing the root groups of degree at least `k` contains `Uk`. -/
theorem Uk_le {K : Subgroup (Pr X F)} {k : ℤ} (hk : 1 ≤ k)
    (hK : ∀ i t, k ≤ dg X.S μ i → P.xr i t ∈ K) : P.Uk μ k hk ≤ K := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  suffices ∀ (n : ℕ) (k' : ℤ), k ≤ k' → bnd (X.dl μ) ≤ k' + n → ∀ x, UpV (X.dl μ) k' x →
      P.E x ∈ K from this (bnd (X.dl μ)) k le_rfl (by omega) x hx
  intro n
  induction n with
  | zero => intro k' _ h x hx; rw [hx.eq_zero (by simpa using h), E_zero]; exact one_mem _
  | succ n ih =>
    intro k' hk' hn x hx
    have hk1 := hk.trans hk'
    suffices ∀ (c : ℕ) x, UpV (X.dl μ) k' x →
        (univ.filter fun i => dg X.S μ i = k' ∧ rc x i ≠ 0).card ≤ c → P.E x ∈ K from
      this _ x hx le_rfl
    intro c
    induction c with
    | zero =>
      intro x hx hc
      refine ih (k' + 1) (by omega) (by push_cast at hn; omega) x (upV_iff.2 ⟨.inr ?_, fun i hi => ?_⟩)
      · exact (upV_iff.1 hx).1.resolve_left (by omega)
      · by_contra h0
        exact absurd hc (not_le.2 (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, by
          by_contra h; exact h0 ((upV_iff.1 hx).2 i (by omega)), h0⟩⟩))
    | succ c ihc =>
      intro x hx hc
      by_cases hex : ∃ i, dg X.S μ i = k' ∧ rc x i ≠ 0
      swap
      · push Not at hex
        exact ihc x hx (by
          rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ h => h.2 (hex i h.1))]; omega)
      obtain ⟨i, hi, hi0⟩ := hex
      have hy : UpV (X.dl μ) k' ((-rc x i) • P.R.e i) := (P.upV_e hi.ge).smul _
      obtain ⟨z, hz, e⟩ := exists_E_mul (P := P) hk1 hy hx
      have hzl : ∀ l, dg X.S μ l = k' → rc z l = rc x l - if l = i then rc x i else 0 :=
        fun l hl => by
          have hd : X.dl μ (X.ix (.inr l)) ≤ k' := by rw [X.dl_inr, hl]
          have := dsp_mul (P := P) hk1 hy hx hd
          rw [e, dsp_E hk1 hz hd, dsp_E hk1 hy hd, dsp_E hk1 hx hd, X.dl_inr, Pi.smul_apply,
            smul_eq_mul, show P.R.e i (X.ix (.inr l)) = _ from P.rc_e i l] at this
          have hne : (dg X.S μ l : F) ≠ 0 := Int.cast_ne_zero.2 (by omega)
          refine mul_left_cancel₀ hne ?_
          simp only [rc] at this ⊢
          split_ifs at this ⊢ <;> linear_combination -this
      have hzK : P.E z ∈ K := ihc z hz (by
        refine Nat.le_of_lt_succ ((card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩).trans_le hc)
        · rw [mem_filter] at hl ⊢
          refine ⟨mem_univ _, hl.2.1, fun h0 => hl.2.2 ?_⟩
          rw [hzl l hl.2.1, h0, if_neg (by rintro rfl; exact hi0 h0), sub_zero]
        · have := (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ i, hi, hi0⟩))).2.2
          exact this (by rw [hzl i hi, if_pos rfl, sub_self]))
      have : P.E x = P.xr i (rc x i) * P.E z := by
        rw [← e, ← mul_assoc]; change _ = P.xr i _ * P.xr i _ * _; rw [← xr_add]; simp
      rw [this]; exact mul_mem (hK i _ (by omega)) hzK

theorem U_le {K : Subgroup (Pr X F)} (hK : ∀ i t, 0 < dg X.S μ i → P.xr i t ∈ K) :
    P.U μ ≤ K := Uk_le le_rfl hK

theorem G0_le {K : Subgroup (Pr X F)} (hK : ∀ i t, P.xr i t ∈ K) : P.G0 ≤ K :=
  iSup_le fun _ => U_le fun i t _ => hK i t

theorem U_mono {ν : Fin X.S.r → ℤ} (h : ∀ i, 0 < dg X.S μ i → 0 < dg X.S ν i) :
    P.U μ ≤ P.U ν := U_le fun _ t hi => xr_mem_U (h _ hi) t

/-- Root groups of nonnegative degree normalize `U`. -/
theorem xr_conj_U {i : Fin X.S.m} (hi : 0 ≤ dg X.S μ i) (t : F) {u : Pr X F} (hu : u ∈ P.U μ) :
    P.xr i t * u * (P.xr i t)⁻¹ ∈ P.U μ :=
  conj_mem_U (E_mem_Nrm ((nil_e i).smul t)) (fun x hx => by
    rw [ac, xr, coe_E_snd ((nil_e i).smul t)]
    have := (((P.up_ad ((P.upV_e hi).smul t)).exp_sub le_rfl).add Up.one).mv hx
    rwa [sub_add_cancel, zero_add] at this) hu

/-- Splitting off one root group. -/
theorem exists_split {ν : Fin X.S.r → ℤ} {i : Fin X.S.m} (hi : dg X.S ν i = 0)
    (h : ∀ l, 0 < dg X.S μ l → l = i ∨ 0 < dg X.S ν l) {u : Pr X F} (hu : u ∈ P.U μ) :
    ∃ t, ∃ v ∈ P.U ν, u = P.xr i t * v := by
  let K : Subgroup (Pr X F) :=
    { carrier := {u | ∃ t, ∃ v ∈ P.U ν, u = P.xr i t * v}
      one_mem' := ⟨0, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s, v, hv, rfl⟩ ⟨t, w, hw, rfl⟩
        refine ⟨s + t, _, mul_mem (xr_conj_U hi.ge (-t) hv) hw, ?_⟩
        rw [xr_add, xr_neg]; group
      inv_mem' := by
        rintro _ ⟨s, v, hv, rfl⟩
        exact ⟨-s, _, xr_conj_U hi.ge s (inv_mem hv), by rw [xr_neg]; group⟩ }
  refine U_le (K := K) (fun l t hl => ?_) hu
  rcases h l hl with rfl | hl
  · exact ⟨t, 1, one_mem _, by simp⟩
  · exact ⟨0, _, xr_mem_U hl t, by simp⟩

/-- `G0` is generated by the simple root groups of both signs. -/
theorem G0_le_s (hS : Sgn X.S) {K : Subgroup (Pr X F)} (h1 : ∀ j t, P.xr (X.S.s j) t ∈ K)
    (h2 : ∀ j t, P.xr (X.S.neg (X.S.s j)) t ∈ K) : P.G0 ≤ K := by
  have hW : ∀ j, P.W (X.S.s j) 1 ∈ K := fun j => mul_mem (mul_mem (h1 _ _) (h2 _ _)) (h1 _ _)
  have st : ∀ j i, (∀ t, P.xr i t ∈ K) → ∀ t, P.xr (P.wπ (X.S.s j) i) t ∈ K := fun j i hi t => by
    obtain ⟨c, hc, e⟩ := (pm_W (P := P) (X.S.s j)).conj_xr i
    rw [← mul_div_cancel₀ t hc, ← e]
    exact mul_mem (mul_mem (hW j) (hi _)) (inv_mem (hW j))
  exact G0_le fun i => (ind_rf (P := P) hS
    (p := fun i => (∀ t, P.xr i t ∈ K) ∧ ∀ t, P.xr (X.S.neg i) t ∈ K) (fun j => ⟨h1 j, h2 j⟩)
    (fun j i hi => ⟨st j i hi.1, by rw [← (pm_W (P := P) _).isAut.neg]; exact st j _ hi.2⟩)
    (fun i hi => ⟨hi.2, by rw [X.S.neg_neg]; exact hi.1⟩) i).1

end Rep

end

end LieArith.Cv
