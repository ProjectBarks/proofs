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

public import OddDegreeKernel.NonabelianLayers.Val
public import OddDegreeKernel.NonabelianLayers.SLn
import all OddDegreeKernel.NonabelianLayers.Val

/-! # The local group `SL_n(ℚ_v)` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

noncomputable section

open OddDegreeKernel Inputs Matrix
open Matrix.SpecialLinearGroup (diag2n diag2n_coe)

/-- The index set of the non-root coordinates. -/
abbrev Ix (Z : Setup) : Type := Fin (Z.n - 1)

/-- `n × n` matrices. -/
abbrev M3 (Z : Setup) (R : Type) : Type := Matrix (Option (Ix Z)) (Option (Ix Z)) R

/-- `SL_n(ℚ_v)`. -/
abbrev G3 (Z : Setup) (v : Place) := SLg (Option (Ix Z)) (Kv v)

/-- Vectors indexed by the non-root coordinates. -/
abbrev Vc (Z : Setup) (v : Place) : Type := Ix Z → Kv v

theorem card_ix (Z : Setup) : Fintype.card (Ix Z) + 1 = Z.n := by
  have := Z.five_le; simp; omega

theorem four_le_card (Z : Setup) : 4 ≤ Fintype.card (Ix Z) := by
  have := Z.five_le; have := card_ix Z; omega

instance (Z : Setup) : Nontrivial (Ix Z) :=
  Fintype.one_lt_card_iff_nontrivial.1 (by have := four_le_card Z; omega)

/-- Reindexing `Fin n`. -/
def rix (Z : Setup) : Fin Z.n ≃ Option (Ix Z) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, card_ix])

/-- Reindexing `SL_n`. -/
abbrev rsl (Z : Setup) (v : Place) : SLn Z.n (Kv v) ≃* G3 Z v :=
  Matrix.SpecialLinearGroup.reindex _ (rix Z)

variable {Z : Setup} {v : Place}

/-! ## Depth of matrices -/

/-- Every entry of `A` lies in `p^n ℤ_v`. -/
def MDp (n : ℕ) (A : M3 Z (Kv v)) : Prop := ∀ i j, Dp v n (A i j)

theorem one_mem_Ov (i j : (Option (Ix Z))) : (1 : M3 Z (Kv v)) i j ∈ Ov v := by
  rw [Matrix.one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]

theorem MDp.mono {m n : ℕ} {A : M3 Z (Kv v)} (h : m ≤ n) (hA : MDp n A) : MDp m A :=
  fun i j => (hA i j).mono h

theorem MDp.add {n : ℕ} {A B : M3 Z (Kv v)} (hA : MDp n A) (hB : MDp n B) : MDp n (A + B) :=
  fun i j => (hA i j).add (hB i j)

theorem MDp.sub {n : ℕ} {A B : M3 Z (Kv v)} (hA : MDp n A) (hB : MDp n B) : MDp n (A - B) :=
  fun i j => (hA i j).sub (hB i j)

theorem MDp.neg {n : ℕ} {A : M3 Z (Kv v)} (hA : MDp n A) : MDp n (-A) := fun i j => (hA i j).neg

theorem MDp.mul {m n : ℕ} {A B : M3 Z (Kv v)} (hA : MDp m A) (hB : MDp n B) :
    MDp (m + n) (A * B) := fun i j => by
  rw [Matrix.mul_apply]; exact Dp.sum fun k _ => (hA i k).mul (hB k j)

theorem MDp.mul_left {n : ℕ} {A B : M3 Z (Kv v)} (hB : MDp n B) (hA : MDp 0 A) : MDp n (A * B) := by
  simpa using hA.mul hB

theorem MDp.mul_right {n : ℕ} {A B : M3 Z (Kv v)} (hA : MDp n A) (hB : MDp 0 B) :
    MDp n (A * B) := (hA.mul hB : MDp (n + 0) _)

theorem MDp.nsmul {n : ℕ} {A : M3 Z (Kv v)} (hA : MDp n A) (k : ℕ) : MDp n (k • A) := by
  rw [← Nat.cast_smul_eq_nsmul (Kv v)]
  exact fun i j => (hA i j).mul_left (natCast_mem _ _)

theorem mdp_one : MDp 0 (1 : M3 Z (Kv v)) := fun i j => Dp.zero_iff.2 (one_mem_Ov i j)

theorem mdp_of_sub {g : G3 Z v} {n : ℕ} (h : MDp n (mat g - 1)) : MDp 0 (mat g) := by
  simpa using (h.mono (Nat.zero_le n)).add mdp_one

theorem mdp_inv {g : G3 Z v} (h : MDp 0 (mat g)) : MDp 0 (mat g⁻¹) := by
  have h' : ∀ i j, mat g i j ∈ Ov v := fun i j => Dp.zero_iff.1 (h i j)
  let A : M3 Z (Ov v) := Matrix.of fun i j => ⟨mat g i j, h' i j⟩
  have e : mat g⁻¹ = (Ov v).subtype.mapMatrix A.adjugate := by
    rw [RingHom.map_adjugate]; rfl
  intro i j
  rw [e]; exact Dp.zero_iff.2 (A.adjugate i j).2

variable (Z v) in
/-- `K_v(n)` in `SL₃(ℚ_v)`. -/
def Cg (n : ℕ) : Subgroup (G3 Z v) where
  carrier := {g | MDp n (mat g - 1)}
  one_mem' i j := by simpa using Dp.zero (v := v) n
  mul_mem' {g h} hg hh := by
    change MDp n (mat g * mat h - 1)
    have : mat g * mat h - 1 = mat g * (mat h - 1) + (mat g - 1) := by noncomm_ring
    rw [this]; exact (MDp.mul_left hh (mdp_of_sub hg)).add hg
  inv_mem' {g} hg := by
    change MDp n (mat g⁻¹ - 1)
    have : mat g⁻¹ - 1 = -(mat g⁻¹ * (mat g - 1)) := by
      rw [mul_sub, mat_inv_mul, mul_one, neg_sub]
    rw [this]; exact (MDp.mul_left hg (mdp_inv (mdp_of_sub hg))).neg

theorem mem_Cg {n : ℕ} {g : G3 Z v} : g ∈ Cg Z v n ↔ MDp n (mat g - 1) := Iff.rfl

theorem mem_Cg_iff {n : ℕ} {g : SLn Z.n (Kv v)} : rsl Z v g ∈ Cg Z v n ↔ SLCong n g := by
  refine ⟨fun h i j => ?_, fun h i j => Dp.vdeep.2 ?_⟩
  · have := Dp.vdeep.1 (h (rix Z i) (rix Z j))
    change VDeep v n ((g : Mat Z.n (Kv v)) ((rix Z).symm (rix Z i))
      ((rix Z).symm (rix Z j)) - _) at this
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      if_congr (rix Z).injective.eq_iff rfl rfl] at this
  · have := h ((rix Z).symm i) ((rix Z).symm j)
    rw [Matrix.one_apply, if_congr (rix Z).symm.injective.eq_iff rfl rfl] at this
    exact this

theorem Cg_anti {m n : ℕ} (h : m ≤ n) : Cg Z v n ≤ Cg Z v m := fun _ hg => MDp.mono h hg

theorem mem_Cg0 {g : G3 Z v} : g ∈ Cg Z v 0 ↔ ∀ i j, mat g i j ∈ Ov v :=
  ⟨fun h i j => Dp.zero_iff.1 (mdp_of_sub h i j), fun h =>
    MDp.sub (fun i j => Dp.zero_iff.2 (h i j)) mdp_one⟩

theorem conj_mem_Cg {n : ℕ} {k g : G3 Z v} (hk : k ∈ Cg Z v 0) (hg : g ∈ Cg Z v n) :
    k * g * k⁻¹ ∈ Cg Z v n := by
  rw [mem_Cg, mat_mul, mat_mul]
  have : mat k * mat g * mat k⁻¹ - 1 = mat k * (mat g - 1) * mat k⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, mat_mul_inv]
  rw [this]
  exact (MDp.mul_left hg (mdp_of_sub hk)).mul_right (mdp_of_sub (inv_mem hk))

theorem conj_mem_Cg' {n : ℕ} {k g : G3 Z v} (hk : k ∈ Cg Z v 0) (hg : g ∈ Cg Z v n) :
    k⁻¹ * g * k ∈ Cg Z v n := by simpa using conj_mem_Cg (inv_mem hk) hg

theorem inv_mul_mem_Cg {n : ℕ} {g h : G3 Z v} (hg : g ∈ Cg Z v 0) (H : MDp n (mat h - mat g)) :
    g⁻¹ * h ∈ Cg Z v n := by
  rw [mem_Cg, mat_mul, ← mat_inv_mul g, ← mul_sub]
  exact H.mul_left (mdp_of_sub (inv_mem hg))

/-! ### Index and the pro-`p` property -/

/-- A cover of `K_v` by cosets of `K_v(n)`. -/
theorem exists_cover_Cg (n : ℕ) :
    ∃ T : Finset (G3 Z v), T.card ≤ (v.prime ^ n) ^ (Z.n * Z.n) ∧ (∀ c ∈ T, c ∈ Cg Z v 0) ∧
      ∀ g ∈ Cg Z v 0, ∃ c ∈ T, c⁻¹ * g ∈ Cg Z v n := by
  classical
  let f : G3 Z v → M3 Z (ZMod (v.prime ^ n)) := fun g => (mat g).map (red v n)
  let r : M3 Z (ZMod (v.prime ^ n)) → G3 Z v := fun A =>
    if h : ∃ g ∈ Cg Z v 0, f g = A then h.choose else 1
  have hr : ∀ A, r A ∈ Cg Z v 0 := fun A => by
    simp only [r]; split_ifs with h
    exacts [h.choose_spec.1, one_mem _]
  refine ⟨Finset.univ.image r, Finset.card_image_le.trans ?_, fun c hc => ?_, fun g hg => ?_⟩
  · change Fintype.card (Option (Ix Z) → Option (Ix Z) → ZMod (v.prime ^ n)) ≤ _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_option, card_ix, ← pow_mul]
  · obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 hc; exact hr A
  · have h : ∃ g' ∈ Cg Z v 0, f g' = f g := ⟨g, hg, rfl⟩
    have e : r (f g) = h.choose := dite_eq_left h
    refine ⟨r (f g), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [e]
    obtain ⟨h1, h2⟩ := h.choose_spec
    exact inv_mul_mem_Cg h1 fun i j =>
      (red_eq_iff (mem_Cg0.1 hg i j) (mem_Cg0.1 h1 i j)).1 (congrFun (congrFun h2 i) j).symm

theorem tv_mem_Cg {n : ℕ} {i j : (Option (Ix Z))} (h : i ≠ j) {c : Kv v} (hc : Dp v n c) :
    tv h c ∈ Cg Z v n := fun a b => by
  rw [mat_tv, add_sub_cancel_left, single_apply]
  split_ifs
  exacts [hc, Dp.zero n]

theorem dp_of_tv_mem_Cg {n : ℕ} {i j : (Option (Ix Z))} {h : i ≠ j} {c : Kv v} (hc : tv h c ∈ Cg Z v n) :
    Dp v n c := by
  simpa [mat_tv] using hc i j

/-- All coordinates lie in `p^n ℤ_v`. -/
def Dp2 (n : ℕ) (x : Vc Z v) : Prop := ∀ i, Dp v n (x i)

theorem un_mem_Cg {n : ℕ} {x : Vc Z v} : un x ∈ Cg Z v n ↔ Dp2 n x := by
  refine ⟨fun h i => un_sub_one_apply x i ▸ h none (some i), fun h a b => ?_⟩
  rcases un_sub_one_cases x a b with e | ⟨i, e⟩ <;> rw [e]
  exacts [Dp.zero n, h i]

theorem un_sub (x y : Vc Z v) : un (x - y) = un x * (un y)⁻¹ := by
  rw [un_inv, ← un_add, sub_eq_add_neg]

theorem un_neg_add (x y : Vc Z v) : (un x)⁻¹ * un y = un (y - x) := by
  rw [un_inv, ← un_add, neg_add_eq_sub]

theorem un_nsmul (x : Vc Z v) (n : ℕ) : un (n • x) = un x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, un_add, ih, pow_succ]

theorem un_commute (x y : Vc Z v) : Commute (un x) (un y) := by
  change un x * un y = un y * un x
  rw [← un_add, ← un_add, add_comm]

/-! ## Diagonal elements -/

theorem isDiag_det {g : G3 Z v} {d : Option (Ix Z) → Kv v} (h : IsDg g d) : ∏ i, d i = 1 := by
  rw [← det_diagonal, ← h]; exact g.2

theorem isDiag_apply {g : G3 Z v} {d : (Option (Ix Z)) → Kv v} (h : IsDg g d) (i : (Option (Ix Z))) :
    mat g i i = d i := by rw [show mat g = diagonal d from h, diagonal_apply_eq]

theorem isDiag_ne {g : G3 Z v} {d : Option (Ix Z) → Kv v} (h : IsDg g d) (i : Option (Ix Z)) :
    d i ≠ 0 := fun h0 => zero_ne_one ((Finset.prod_eq_zero (Finset.mem_univ i) h0).symm.trans
      (isDiag_det h))

theorem isDiag_mul {g g' : G3 Z v} {d d' : (Option (Ix Z)) → Kv v} (h : IsDg g d) (h' : IsDg g' d') :
    IsDg (g * g') (d * d') := by
  change mat g * mat g' = _
  rw [show mat g = diagonal d from h, show mat g' = diagonal d' from h', diagonal_mul_diagonal]; rfl

theorem isDiag_inv {g : G3 Z v} {d : (Option (Ix Z)) → Kv v} (h : IsDg g d) :
    IsDg g⁻¹ fun i => (d i)⁻¹ := mat_inv_eq (by
  rw [show mat g = diagonal d from h, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (isDiag_ne h i)))

theorem isDiag_pow {g : G3 Z v} {d : (Option (Ix Z)) → Kv v} (h : IsDg g d) (n : ℕ) :
    IsDg (g ^ n) (d ^ n) := by
  change mat (g ^ n) = _
  rw [mat_pow, show mat g = diagonal d from h, diagonal_pow]

theorem isDiag_commute {g g' : G3 Z v} {d d' : (Option (Ix Z)) → Kv v} (h : IsDg g d)
    (h' : IsDg g' d') : Commute g g' :=
  sl_ext ((isDiag_mul h h').trans (by rw [mul_comm]; exact (isDiag_mul h' h).symm))

theorem isDiag_mem_Cg {g : G3 Z v} {d : (Option (Ix Z)) → Kv v} (h : IsDg g d) {n : ℕ} :
    g ∈ Cg Z v n ↔ ∀ i, Dp v n (d i - 1) := by
  refine ⟨fun H i => by simpa [isDiag_apply h] using H i i, fun H i j => ?_⟩
  rw [show mat g = diagonal d from h, ← diagonal_one, diagonal_sub, diagonal_apply]
  split_ifs
  exacts [H i, Dp.zero n]

/-- Scaling of all coordinates. -/
def sc (c x : Vc Z v) : Vc Z v := fun i => c i * x i

/-- The ratios `d₀/dᵢ`. -/
def rt (d : Option (Ix Z) → Kv v) : Vc Z v := fun i => d none / d (some i)

theorem isDiag_mul_un {g : G3 Z v} {d : Option (Ix Z) → Kv v} (h : IsDg g d) (x : Vc Z v) :
    g * un x = un (sc (rt d) x) * g := by
  apply sl_ext
  rw [mat_mul, mat_mul, mat_un, mat_un, add_mul, mul_add, one_mul, mul_one, h]
  congr 1
  ext a b
  rw [mul_diagonal, diagonal_mul, vecMulVec_apply, vecMulVec_apply]
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp only [e0, sc, rt, ext0_none, ext0_some, Pi.zero_apply, mul_zero, zero_mul, one_mul]
  rw [mul_right_comm _ (x b), div_mul_cancel₀ _ (isDiag_ne h (some b))]

theorem isDiag_conj_apply {g : G3 Z v} {d : (Option (Ix Z)) → Kv v} (h : IsDg g d) (k : G3 Z v)
    (i j : (Option (Ix Z))) : (mat (g * k * g⁻¹) - 1) i j = d i / d j * (mat k - 1) i j := by
  have : mat (g * k * g⁻¹) - 1 = mat g * (mat k - 1) * mat g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, mat_mul_inv]; rfl
  rw [this, show mat g = diagonal d from h, show mat g⁻¹ = diagonal _ from isDiag_inv h,
    mul_diagonal, diagonal_mul]
  ring

/-! ## The cocharacter -/

/-- The entries of `bb^e`. -/
def bbd (Z : Setup) (v : Place) (e : ℕ) : Option (Ix Z) → Kv v :=
  ext0 (pp v ((Z.n - 1) * e)) fun _ => (pp v e)⁻¹

theorem bbd_det (e : ℕ) : ∏ o, bbd Z v e o = 1 := by
  rw [Fintype.prod_option]
  simp only [bbd, ext0_none, ext0_some, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, pp, ← pow_mul, mul_comm e]
  exact mul_inv_cancel₀ (pow_ne_zero _ (prime_ne_zero v))

variable (Z v) in
/-- `bb^e = diag(p^{(n-1)e}, p^{-e}, …, p^{-e})`. -/
def bb (e : ℕ) : G3 Z v := ⟨diagonal (bbd Z v e), by rw [det_diagonal, bbd_det]⟩

theorem isDiag_bb (e : ℕ) : IsDg (bb Z v e) (bbd Z v e) := rfl

theorem pp_lv (e : ℕ) : pp v (Z.n * e) = pp v ((Z.n - 1) * e) * pp v e := by
  rw [← pp_add, ← add_one_mul, Nat.sub_add_cancel (by have := Z.five_le; omega)]

theorem bb_mul_un (e : ℕ) (x : Vc Z v) :
    bb Z v e * un x = un (pp v (Z.n * e) • x) * bb Z v e := by
  have := pp_ne (v := v) e
  rw [isDiag_mul_un (isDiag_bb e)]
  congr 2
  ext i
  simp only [sc, rt, bbd, ext0_none, ext0_some, pp_lv (Z := Z), Pi.smul_apply, smul_eq_mul,
    div_inv_eq_mul]

theorem bb_inv_mul_un (e : ℕ) (x : Vc Z v) :
    (bb Z v e)⁻¹ * un x = un ((pp v (Z.n * e))⁻¹ • x) * (bb Z v e)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, bb_mul_un, smul_smul, mul_inv_cancel₀ (pp_ne _),
    one_smul, mul_inv_cancel_right]

theorem dp_bb_ratio (e : ℕ) (i j : Option (Ix Z)) :
    pp v (Z.n * e) * (bbd Z v e i / bbd Z v e j) ∈ Ov v := by
  have h1 := pp_ne (v := v) e
  have h2 := pp_ne (v := v) ((Z.n - 1) * e)
  rcases i with _ | i <;> rcases j with _ | j <;> simp only [bbd, ext0_none, ext0_some]
  · rw [div_self h2, mul_one]; exact pp_mem _
  · rw [div_inv_eq_mul, ← pp_lv (Z := Z)]; exact mul_mem (pp_mem _) (pp_mem _)
  · rw [pp_lv (Z := Z), show pp v ((Z.n - 1) * e) * pp v e * ((pp v e)⁻¹ / pp v ((Z.n - 1) * e))
      = 1 by field_simp]
    exact one_mem _
  · rw [div_self (inv_ne_zero h1), mul_one]; exact pp_mem _

theorem conj_bb_inv_mem_Cg {a e : ℕ} {g : G3 Z v} (hg : g ∈ Cg Z v (a + Z.n * e)) :
    (bb Z v e)⁻¹ * g * bb Z v e ∈ Cg Z v a := fun i j => by
  have := isDiag_conj_apply (isDiag_inv (isDiag_bb (Z := Z) (v := v) e)) g i j
  rw [inv_inv] at this
  rw [this, inv_div_inv]
  obtain ⟨y, hy, he⟩ := Dp.iff.1 (hg i j)
  rw [he]
  exact Dp.iff.2 ⟨_, mul_mem (dp_bb_ratio e j i) hy, by ring⟩

/-! ## Subgroups containing `K_v` -/

theorem exists_pow_inv_mul_mem {a : Kv v} (ha : a ∉ Ov v) (c : Kv v) :
    ∃ m : ℕ, a⁻¹ ^ m * c ∈ Ov v := by
  have h1 : 1 < ‖a‖ := not_le.1 fun h => ha ((Ord.norm_le_one_iff_mem v a).1 h)
  have h2 : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1
  have ht : Filter.Tendsto (fun m : ℕ => a⁻¹ ^ m * c) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2).mul_const c
  exact (ht.eventually ((Valued.isOpen_valuationSubring (Kv v)).mem_nhds (zero_mem _))).exists

theorem tv_mem_Cg0 {i j : Option (Ix Z)} (h : i ≠ j) {c : Kv v} (hc : c ∈ Ov v) : tv h c ∈ Cg Z v 0 :=
  tv_mem_Cg h (Dp.zero_iff.2 hc)

/-! ## Subgroups containing `K_v` -/

theorem tv_mem_of_comm {H : Subgroup (G3 Z v)} {i j l : Option (Ix Z)} (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {c d : Kv v} (hc : tv hij c ∈ H) (hd : tv hjl d ∈ H) :
    tv hil (c * d) ∈ H := by
  rw [← tv_comm hij hjl hil]
  exact mul_mem (mul_mem (mul_mem hc hd) (inv_mem hc)) (inv_mem hd)

/-- Every transvection in position `(i, j)` lies in `H`. -/
def AllTv (H : Subgroup (G3 Z v)) {i j : Option (Ix Z)} (h : i ≠ j) : Prop := ∀ c, tv h c ∈ H

section Over

variable {H : Subgroup (G3 Z v)} (hK : Cg Z v 0 ≤ H)
include hK

theorem AllTv.right {i j l : Option (Ix Z)} {h : i ≠ j} (H1 : AllTv H h) (hjl : j ≠ l) (hil : i ≠ l) :
    AllTv H hil := fun c => by
  simpa using tv_mem_of_comm h hjl hil (H1 c) (hK (tv_mem_Cg0 hjl (one_mem _)))

theorem AllTv.left {i j l : Option (Ix Z)} {h : i ≠ j} (H1 : AllTv H h) (hli : l ≠ i) (hlj : l ≠ j) :
    AllTv H hlj := fun c => by
  simpa using tv_mem_of_comm hli h hlj (hK (tv_mem_Cg0 hli (one_mem _))) (H1 c)

/-- A subgroup containing `K_v` and every transvection in one position is everything. -/
theorem eq_top_of_allTv {i j l : Option (Ix Z)} (h : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (H1 : AllTv H h) : H = ⊤ := by
  have H2 : AllTv H h.symm :=
    ((H1.left hK hil.symm hjl.symm).right hK h.symm hil.symm).left hK hjl h.symm
  have row : ∀ b (hb : i ≠ b), AllTv H hb := fun b hb => by
    by_cases e : j = b
    · subst e; exact H1
    · exact H1.right hK e hb
  have col : ∀ a (ha : a ≠ i), AllTv H ha := fun a ha => by
    by_cases e : a = j
    · subst e; exact H2
    · exact H2.left hK e ha
  have : Nontrivial (Option (Ix Z)) := ⟨⟨i, j, h⟩⟩
  refine eq_top_of_tv_mem fun a b hab c => ?_
  by_cases ha : i = a
  · subst ha; exact row b hab c
  by_cases hb : b = i
  · subst hb; exact col a hab c
  simpa using tv_mem_of_comm (Ne.symm ha) (Ne.symm hb) hab (col a _ c)
    (hK (tv_mem_Cg0 _ (one_mem _)))

/-- A subgroup containing `K_v` and a non-integral transvection is everything. -/
theorem eq_top_of_big_tv {i j l : Option (Ix Z)} (h : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {a : Kv v} (ha : a ∉ Ov v) (hm : tv h a ∈ H) : H = ⊤ := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (zero_mem _)
  have hai : a⁻¹ ∈ Ov v := ((Ov v).mem_or_inv_mem a).resolve_left ha
  have int : ∀ {a b : Option (Ix Z)} (hab : a ≠ b) {c : Kv v}, c ∈ Ov v → tv hab c ∈ H :=
    fun hab _ hc => hK (tv_mem_Cg0 hab hc)
  have hD : diag2n h a ha0 ∈ H := by
    rw [diag2n_eq]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hm (int _ (neg_mem hai)))
      hm) (int _ (by simp))) (int _ (one_mem _))) (int _ (by simp))
  have hdiag : IsDg (diag2n h a ha0)
      fun r => if r = i then a else if r = j then a⁻¹ else 1 := rfl
  have step : ∀ c, tv hil c ∈ H → tv hil (a * c) ∈ H := fun c hc => by
    rw [← mul_inv_eq_iff_eq_mul.2 (hdiag.mul_tv hil (c := c) (c' := a * c)
      (by simp [hil.symm, hjl.symm]))]
    exact mul_mem (mul_mem hD hc) (inv_mem hD)
  have iter : ∀ (m : ℕ) c, tv hil c ∈ H → tv hil (a ^ m * c) ∈ H := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro c hc; rw [pow_succ', mul_assoc]; exact step _ (ih c hc)
  refine eq_top_of_allTv hK hil h hjl.symm fun c => ?_
  obtain ⟨m, hm⟩ := exists_pow_inv_mul_mem ha c
  have := iter m _ (int hil hm)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, one_mul] at this

omit hK in
theorem un_mul_tv {i j : Ix Z} (hij : i ≠ j) (x : Vc Z v) :
    un x * tv (fun e => hij (Option.some_injective _ e) : some i ≠ some j) (1 : Kv v) =
      tv (fun e => hij (Option.some_injective _ e) : some i ≠ some j) 1 *
        un (x + Pi.single j (x i)) := by
  refine rk1_conj ?_ ?_
  · rw [mat_tv, add_mulVec, one_mulVec, single_mulVec]; simp [e0]
  · rw [mat_tv, vecMul_add, vecMul_one]
    have : ext0 0 x ᵥ* single (some i) (some j) (1 : Kv v) = Pi.single (some j) (x i) := by
      ext k
      by_cases hk : k = some j
      · subst hk; simp [vecMul, dotProduct, single_apply]
      · simp [vecMul, dotProduct, single_apply, hk, Ne.symm hk]
    rw [this]
    ext (_ | k)
    · simp
    · simp [Pi.single_apply]

/-- A proper subgroup containing `K_v` meets the unipotent group in its integral points. -/
theorem un_mem_iff_of_ne_top (hH : H ≠ ⊤) (x : Vc Z v) : un x ∈ H ↔ Dp2 0 x := by
  refine ⟨fun hx i => Dp.zero_iff.2 ?_, fun hx => hK (un_mem_Cg.2 hx)⟩
  by_contra hc
  obtain ⟨j, hj⟩ := exists_ne i
  have hij : some i ≠ some j := fun e => hj (Option.some_injective _ e).symm
  have hy := hK (tv_mem_Cg0 hij (one_mem _))
  have e : un (x + Pi.single j (x i)) = (tv hij 1)⁻¹ * un x * tv hij 1 := by
    rw [mul_assoc, un_mul_tv hj.symm, inv_mul_cancel_left]
  have h2 : un (Pi.single j (x i)) ∈ H := by
    rw [← add_sub_cancel_left x (Pi.single j (x i)), ← un_neg_add, e]
    exact mul_mem (inv_mem hx) (mul_mem (mul_mem (inv_mem hy) hx) hy)
  rw [un_single] at h2
  exact hH (eq_top_of_big_tv hK _ (Option.some_ne_none i).symm hij.symm hc h2)

end Over

end

end LayerPart.NA
