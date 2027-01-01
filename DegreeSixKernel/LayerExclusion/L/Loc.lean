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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.L.Val
public import DegreeSixKernel.LayerExclusion.L.SLn
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The local group `SL₆(ℚ_v)`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open Matrix
open Matrix.SpecialLinearGroup (diag2n diag2n_coe)

/-- Columns of the `2 × 4` block: plane and line. -/
abbrev Cl := Bool × Bool
/-- Index set: the first plane and the other two planes. -/
abbrev Ix := Bool ⊕ Cl
/-- Positions in the `2 × 4` block. -/
abbrev Ps := Bool × Cl
/-- `6 × 6` matrices. -/
abbrev M6 (R : Type) : Type := Matrix Ix Ix R
/-- `SL₆(ℚ_v)`. -/
abbrev G6 (v : Place) := SLg Ix (Kv v)
/-- Coordinates on the unipotent radical. -/
abbrev Vc (v : Place) : Type := Ps → Kv v

variable {v : Place}

/-! ## Depth of matrices -/

/-- Every entry of `A` lies in `p^n ℤ_v`. -/
def MDp (n : ℕ) (A : M6 (Kv v)) : Prop := ∀ i j, Dp v n (A i j)

theorem one_mem_Ov (i j : Ix) : (1 : M6 (Kv v)) i j ∈ Ov v := by
  rw [Matrix.one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]

theorem MDp.mono {m n : ℕ} {A : M6 (Kv v)} (h : m ≤ n) (hA : MDp n A) : MDp m A :=
  fun i j => (hA i j).mono h

theorem MDp.add {n : ℕ} {A B : M6 (Kv v)} (hA : MDp n A) (hB : MDp n B) : MDp n (A + B) :=
  fun i j => (hA i j).add (hB i j)

theorem MDp.sub {n : ℕ} {A B : M6 (Kv v)} (hA : MDp n A) (hB : MDp n B) : MDp n (A - B) :=
  fun i j => (hA i j).sub (hB i j)

theorem MDp.neg {n : ℕ} {A : M6 (Kv v)} (hA : MDp n A) : MDp n (-A) := fun i j => (hA i j).neg

theorem MDp.mul {m n : ℕ} {A B : M6 (Kv v)} (hA : MDp m A) (hB : MDp n B) :
    MDp (m + n) (A * B) := fun i j => by
  rw [Matrix.mul_apply]; exact Dp.sum fun k _ => (hA i k).mul (hB k j)

theorem MDp.mul_left {n : ℕ} {A B : M6 (Kv v)} (hB : MDp n B) (hA : MDp 0 A) : MDp n (A * B) := by
  simpa using hA.mul hB

theorem MDp.mul_right {n : ℕ} {A B : M6 (Kv v)} (hA : MDp n A) (hB : MDp 0 B) :
    MDp n (A * B) := (hA.mul hB : MDp (n + 0) _)

theorem MDp.nsmul {n : ℕ} {A : M6 (Kv v)} (hA : MDp n A) (k : ℕ) : MDp n (k • A) := by
  rw [← Nat.cast_smul_eq_nsmul (Kv v)]
  exact fun i j => (hA i j).mul_left (natCast_mem _ _)

theorem mdp_one : MDp 0 (1 : M6 (Kv v)) := fun i j => Dp.zero_iff.2 (one_mem_Ov i j)

theorem mdp_of_sub {g : G6 v} {n : ℕ} (h : MDp n (mat g - 1)) : MDp 0 (mat g) := by
  simpa using (h.mono (Nat.zero_le n)).add mdp_one

theorem mdp_inv {g : G6 v} (h : MDp 0 (mat g)) : MDp 0 (mat g⁻¹) := by
  have h' : ∀ i j, mat g i j ∈ Ov v := fun i j => Dp.zero_iff.1 (h i j)
  let A : M6 (Ov v) := Matrix.of fun i j => ⟨mat g i j, h' i j⟩
  have e : mat g⁻¹ = (Ov v).subtype.mapMatrix A.adjugate := by
    rw [RingHom.map_adjugate]; rfl
  intro i j
  rw [e]; exact Dp.zero_iff.2 (A.adjugate i j).2

variable (v) in
/-- `K_v(n)` in `SL₃(ℚ_v)`. -/
def Cg (n : ℕ) : Subgroup (G6 v) where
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

theorem mem_Cg {n : ℕ} {g : G6 v} : g ∈ Cg v n ↔ MDp n (mat g - 1) := Iff.rfl
theorem mem_Cg_iff {d n : ℕ} (r : Fin d ≃ Ix) {g : SLn d (Kv v)} :
    Matrix.SpecialLinearGroup.reindex _ r g ∈ Cg v n ↔ SLCong n g := by
  refine ⟨fun h i j => ?_, fun h i j => Dp.vdeep.2 ?_⟩
  · have := Dp.vdeep.1 (h (r i) (r j))
    change VDeep v n ((g : Mat d (Kv v)) (r.symm (r i)) (r.symm (r j)) - _) at this
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      if_congr r.injective.eq_iff rfl rfl] at this
  · have := h (r.symm i) (r.symm j)
    rw [Matrix.one_apply, if_congr r.symm.injective.eq_iff rfl rfl] at this
    exact this

theorem Cg_anti {m n : ℕ} (h : m ≤ n) : Cg v n ≤ Cg v m := fun _ hg => MDp.mono h hg

theorem mem_Cg0 {g : G6 v} : g ∈ Cg v 0 ↔ ∀ i j, mat g i j ∈ Ov v :=
  ⟨fun h i j => Dp.zero_iff.1 (mdp_of_sub h i j), fun h =>
    MDp.sub (fun i j => Dp.zero_iff.2 (h i j)) mdp_one⟩

theorem conj_mem_Cg {n : ℕ} {k g : G6 v} (hk : k ∈ Cg v 0) (hg : g ∈ Cg v n) :
    k * g * k⁻¹ ∈ Cg v n := by
  rw [mem_Cg, mat_mul, mat_mul]
  have : mat k * mat g * mat k⁻¹ - 1 = mat k * (mat g - 1) * mat k⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, mat_mul_inv]
  rw [this]
  exact (MDp.mul_left hg (mdp_of_sub hk)).mul_right (mdp_of_sub (inv_mem hk))

theorem conj_mem_Cg' {n : ℕ} {k g : G6 v} (hk : k ∈ Cg v 0) (hg : g ∈ Cg v n) :
    k⁻¹ * g * k ∈ Cg v n := by simpa using conj_mem_Cg (inv_mem hk) hg

theorem inv_mul_mem_Cg {n : ℕ} {g h : G6 v} (hg : g ∈ Cg v 0) (H : MDp n (mat h - mat g)) :
    g⁻¹ * h ∈ Cg v n := by
  rw [mem_Cg, mat_mul, ← mat_inv_mul g, ← mul_sub]
  exact H.mul_left (mdp_of_sub (inv_mem hg))

/-! ### Index and the pro-`p` property -/

/-- A cover of `K_v` by cosets of `K_v(n)`. -/
theorem exists_cover_Cg (n : ℕ) :
    ∃ T : Finset (G6 v), T.card ≤ (v.prime ^ n) ^ 36 ∧ (∀ c ∈ T, c ∈ Cg v 0) ∧
      ∀ g ∈ Cg v 0, ∃ c ∈ T, c⁻¹ * g ∈ Cg v n := by
  classical
  let f : G6 v → M6 (ZMod (v.prime ^ n)) := fun g => (mat g).map (red v n)
  let r : M6 (ZMod (v.prime ^ n)) → G6 v := fun A =>
    if h : ∃ g ∈ Cg v 0, f g = A then h.choose else 1
  have hr : ∀ A, r A ∈ Cg v 0 := fun A => by
    simp only [r]; split_ifs with h
    exacts [h.choose_spec.1, one_mem _]
  refine ⟨Finset.univ.image r, Finset.card_image_le.trans ?_, fun c hc => ?_, fun g hg => ?_⟩
  · change Fintype.card (Ix → Ix → ZMod (v.prime ^ n)) ≤ _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]; rfl
  · obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 hc; exact hr A
  · have h : ∃ g' ∈ Cg v 0, f g' = f g := ⟨g, hg, rfl⟩
    have e : r (f g) = h.choose := dite_eq_left h
    refine ⟨r (f g), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [e]
    obtain ⟨h1, h2⟩ := h.choose_spec
    exact inv_mul_mem_Cg h1 fun i j =>
      (red_eq_iff (mem_Cg0.1 hg i j) (mem_Cg0.1 h1 i j)).1 (congrFun (congrFun h2 i) j).symm

theorem tv_mem_Cg {n : ℕ} {i j : Ix} (h : i ≠ j) {c : Kv v} (hc : Dp v n c) :
    tv h c ∈ Cg v n := fun a b => by
  rw [mat_tv, add_sub_cancel_left, single_apply]
  split_ifs
  exacts [hc, Dp.zero n]

theorem dp_of_tv_mem_Cg {n : ℕ} {i j : Ix} {h : i ≠ j} {c : Kv v} (hc : tv h c ∈ Cg v n) :
    Dp v n c := by
  simpa [mat_tv] using hc i j

/-- All coordinates lie in `p^n ℤ_v`. -/
def Dp2 (n : ℕ) (x : Vc v) : Prop := ∀ i, Dp v n (x i)

/-! ## The unipotent radical -/

/-- The block matrix `!![0, x; 0, 0]`. -/
def upM (x : Vc v) : M6 (Kv v) := Matrix.of fun i j => match i, j with
  | .inl a, .inr b => x (a, b)
  | _, _ => 0

@[simp] theorem upM_lr (x : Vc v) (a : Bool) (b : Cl) : upM x (.inl a) (.inr b) = x (a, b) := rfl
@[simp] theorem upM_ll (x : Vc v) (a b : Bool) : upM x (.inl a) (.inl b) = 0 := rfl
@[simp] theorem upM_rl (x : Vc v) (a : Cl) (b : Bool) : upM x (.inr a) (.inl b) = 0 := rfl
@[simp] theorem upM_rr (x : Vc v) (a b : Cl) : upM x (.inr a) (.inr b) = 0 := rfl

theorem upM_mul (x y : Vc v) : upM x * upM y = 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

theorem upM_add (x y : Vc v) : upM (x + y) = upM x + upM y := by
  ext (i | i) (j | j) <;> simp

theorem upM_zero : upM (0 : Vc v) = 0 := by
  ext (i | i) (j | j) <;> rfl

theorem det_un (x : Vc v) : (1 + upM x).det = 1 := by
  have : (1 : M6 (Kv v)) + upM x = fromBlocks 1 (Matrix.of fun a j => x (a, j)) 0 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [this, det_fromBlocks_zero₂₁]; simp

/-- The element `u(x)` of the unipotent radical. -/
def un (x : Vc v) : G6 v := ⟨1 + upM x, det_un x⟩

theorem mat_un (x : Vc v) : mat (un x) = 1 + upM x := rfl

theorem un_add (x y : Vc v) : un (x + y) = un x * un y := sl_ext (by
  rw [mat_mul, mat_un, mat_un, mat_un, upM_add, add_mul, mul_add, mul_add, upM_mul]
  simp only [one_mul, mul_one, add_zero]; abel)

@[simp] theorem un_zero : un (0 : Vc v) = 1 := sl_ext (by rw [mat_un, upM_zero, add_zero]; rfl)

theorem un_inv (x : Vc v) : (un x)⁻¹ = un (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [← un_add, add_neg_cancel, un_zero])

theorem un_mem_Cg {n : ℕ} {x : Vc v} : un x ∈ Cg v n ↔ Dp2 n x := by
  rw [mem_Cg, mat_un, add_sub_cancel_left]
  refine ⟨fun h p => h (.inl p.1) (.inr p.2), fun h => ?_⟩
  rintro (i | i) (j | j)
  exacts [Dp.zero n, h (i, j), Dp.zero n, Dp.zero n]

theorem un_single (a : Bool) (j : Cl) (c : Kv v) :
    un (Pi.single (a, j) c) = tv (Sum.inl_ne_inr : (Sum.inl a : Ix) ≠ Sum.inr j) c := by
  refine sl_ext ?_
  rw [mat_tv, mat_un]
  congr 1
  ext (i | i) (k | k) <;> simp [single_apply, Pi.single_apply, eq_comm]

theorem un_sub (x y : Vc v) : un (x - y) = un x * (un y)⁻¹ := by
  rw [un_inv, ← un_add, sub_eq_add_neg]

theorem un_neg_add (x y : Vc v) : (un x)⁻¹ * un y = un (y - x) := by
  rw [un_inv, ← un_add, neg_add_eq_sub]

theorem un_nsmul (x : Vc v) (n : ℕ) : un (n • x) = un x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, un_add, ih, pow_succ]

theorem un_commute (x y : Vc v) : Commute (un x) (un y) := by
  change un x * un y = un y * un x
  rw [← un_add, ← un_add, add_comm]

/-! ## Diagonal elements -/

theorem isDiag_det {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) : ∏ i, d i = 1 := by
  rw [← det_diagonal, ← h]; exact g.2

theorem isDiag_apply {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) (i : Ix) :
    mat g i i = d i := by rw [show mat g = diagonal d from h, diagonal_apply_eq]

theorem isDiag_ne {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) (i : Ix) :
    d i ≠ 0 := fun h0 => zero_ne_one ((Finset.prod_eq_zero (Finset.mem_univ i) h0).symm.trans
      (isDiag_det h))

theorem isDiag_mul {g g' : G6 v} {d d' : Ix → Kv v} (h : IsDg g d) (h' : IsDg g' d') :
    IsDg (g * g') (d * d') := by
  change mat g * mat g' = _
  rw [show mat g = diagonal d from h, show mat g' = diagonal d' from h', diagonal_mul_diagonal]; rfl

theorem isDiag_inv {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) :
    IsDg g⁻¹ fun i => (d i)⁻¹ := mat_inv_eq (by
  rw [show mat g = diagonal d from h, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (isDiag_ne h i)))

theorem isDiag_pow {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) (n : ℕ) :
    IsDg (g ^ n) (d ^ n) := by
  change mat (g ^ n) = _
  rw [mat_pow, show mat g = diagonal d from h, diagonal_pow]

theorem isDiag_commute {g g' : G6 v} {d d' : Ix → Kv v} (h : IsDg g d)
    (h' : IsDg g' d') : Commute g g' :=
  sl_ext ((isDiag_mul h h').trans (by rw [mul_comm]; exact (isDiag_mul h' h).symm))

theorem isDiag_mem_Cg {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) {n : ℕ} :
    g ∈ Cg v n ↔ ∀ i, Dp v n (d i - 1) := by
  refine ⟨fun H i => by simpa [isDiag_apply h] using H i i, fun H i j => ?_⟩
  rw [show mat g = diagonal d from h, ← diagonal_one, diagonal_sub, diagonal_apply]
  split_ifs
  exacts [H i, Dp.zero n]

/-- Scaling of all coordinates. -/
def sc (c x : Vc v) : Vc v := fun i => c i * x i

/-- The ratios `d_a/d_b`. -/
def rt (d : Ix → Kv v) : Vc v := fun p => d (.inl p.1) / d (.inr p.2)

theorem isDiag_mul_un {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) (x : Vc v) :
    g * un x = un (sc (rt d) x) * g := by
  apply sl_ext
  rw [mat_mul, mat_mul, mat_un, mat_un, add_mul, mul_add, one_mul, mul_one, h]
  congr 1
  ext a b
  rw [mul_diagonal, diagonal_mul]
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [sc, rt, upM_lr, upM_ll, upM_rl, upM_rr, mul_zero, zero_mul]
  rw [mul_right_comm _ (x _), div_mul_cancel₀ _ (isDiag_ne h _)]

theorem isDiag_conj_apply {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) (k : G6 v)
    (i j : Ix) : (mat (g * k * g⁻¹) - 1) i j = d i / d j * (mat k - 1) i j := by
  have : mat (g * k * g⁻¹) - 1 = mat g * (mat k - 1) * mat g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, mat_mul_inv]; rfl
  rw [this, show mat g = diagonal d from h, show mat g⁻¹ = diagonal _ from isDiag_inv h,
    mul_diagonal, diagonal_mul]
  ring

/-! ## The cocharacter -/

/-- The entries of the element acting by `z²` on the first plane and by `z⁻¹` elsewhere. -/
def ztd {K : Type*} [Field K] (z : K) : Ix → K := Sum.elim (fun _ => z ^ 2) fun _ => z⁻¹

theorem ztd_det {K : Type*} [Field K] {z : K} (hz : z ≠ 0) : ∏ o, ztd z o = 1 := by
  simp [ztd, Fintype.sum_prod_type]
  field_simp

/-- The element acting by `z²` on the first plane and by `z⁻¹` elsewhere. -/
def zt {z : Kv v} (hz : z ≠ 0) : G6 v := ⟨diagonal (ztd z), by rw [det_diagonal, ztd_det hz]⟩

theorem isDiag_zt {z : Kv v} (hz : z ≠ 0) : IsDg (zt hz) (ztd z) := rfl

theorem zt_mul_un {z : Kv v} (hz : z ≠ 0) (x : Vc v) : zt hz * un x = un (z ^ 3 • x) * zt hz := by
  rw [isDiag_mul_un (isDiag_zt hz)]
  congr 1; congr 1
  ext i
  simp only [sc, rt, ztd, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, ]
  rw [div_inv_eq_mul]; ring_nf

variable (v) in
/-- The entries of `bb^e`. -/
def bbd (e : ℕ) : Ix → Kv v := ztd (pp v e)

variable (v) in
/-- `bb^e = diag(p^{2e}, p^{2e}, p^{-e}, …, p^{-e})`. -/
def bb (e : ℕ) : G6 v := zt (pp_ne e)

theorem isDiag_bb (e : ℕ) : IsDg (bb v e) (bbd v e) := rfl

theorem pp_lv (e : ℕ) : pp v (3 * e) = pp v e ^ 2 * pp v e := by
  simp only [pp]; ring

theorem bb_mul_un (e : ℕ) (x : Vc v) : bb v e * un x = un (pp v (3 * e) • x) * bb v e := by
  rw [bb, zt_mul_un, show pp v (3 * e) = pp v e ^ 3 by rw [pp_lv]; ring]

theorem bb_inv_mul_un (e : ℕ) (x : Vc v) :
    (bb v e)⁻¹ * un x = un ((pp v (3 * e))⁻¹ • x) * (bb v e)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, bb_mul_un, smul_smul, mul_inv_cancel₀ (pp_ne _),
    one_smul, mul_inv_cancel_right]

theorem dp_bb_ratio (e : ℕ) (i j : Ix) : pp v (3 * e) * (bbd v e i / bbd v e j) ∈ Ov v := by
  have h1 := pp_ne (v := v) e
  have h2 := pow_ne_zero 2 h1
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [bbd, ztd, Sum.elim_inl, Sum.elim_inr]
  · rw [div_self h2, mul_one]; exact pp_mem _
  · rw [div_inv_eq_mul, ← pp_lv]; exact mul_mem (pp_mem _) (pp_mem _)
  · rw [pp_lv, show pp v e ^ 2 * pp v e * ((pp v e)⁻¹ / pp v e ^ 2) = 1 by field_simp]
    exact one_mem _
  · rw [div_self (inv_ne_zero h1), mul_one]; exact pp_mem _

theorem conj_bb_inv_mem_Cg {a e : ℕ} {g : G6 v} (hg : g ∈ Cg v (a + 3 * e)) :
    (bb v e)⁻¹ * g * bb v e ∈ Cg v a := fun i j => by
  have := isDiag_conj_apply (isDiag_inv (isDiag_bb (v := v) e)) g i j
  rw [inv_inv] at this
  rw [this, inv_div_inv]
  obtain ⟨y, hy, he⟩ := Dp.iff.1 (hg i j)
  rw [he]
  exact Dp.iff.2 ⟨_, mul_mem (dp_bb_ratio e j i) hy, by ring⟩

/-! ## Subgroups containing `K_v` -/

theorem exists_pow_inv_mul_mem {a : Kv v} (ha : a ∉ Ov v) (c : Kv v) :
    ∃ m : ℕ, a⁻¹ ^ m * c ∈ Ov v := by
  have h1 : 1 < ‖a‖ := not_le.1 fun h => ha ((norm_le_one_iff_mem v a).1 h)
  have h2 : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1
  have ht : Filter.Tendsto (fun m : ℕ => a⁻¹ ^ m * c) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2).mul_const c
  exact (ht.eventually ((Valued.isOpen_valuationSubring (Kv v)).mem_nhds (zero_mem _))).exists

theorem tv_mem_Cg0 {i j : Ix} (h : i ≠ j) {c : Kv v} (hc : c ∈ Ov v) : tv h c ∈ Cg v 0 :=
  tv_mem_Cg h (Dp.zero_iff.2 hc)

/-! ## Subgroups containing `K_v` -/

theorem tv_mem_of_comm {H : Subgroup (G6 v)} {i j l : Ix} (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {c d : Kv v} (hc : tv hij c ∈ H) (hd : tv hjl d ∈ H) :
    tv hil (c * d) ∈ H := by
  rw [← tv_comm hij hjl hil]
  exact mul_mem (mul_mem (mul_mem hc hd) (inv_mem hc)) (inv_mem hd)

/-- Every transvection in position `(i, j)` lies in `H`. -/
def AllTv (H : Subgroup (G6 v)) {i j : Ix} (h : i ≠ j) : Prop := ∀ c, tv h c ∈ H

section Over

variable {H : Subgroup (G6 v)} (hK : Cg v 0 ≤ H)
include hK

theorem AllTv.right {i j l : Ix} {h : i ≠ j} (H1 : AllTv H h) (hjl : j ≠ l) (hil : i ≠ l) :
    AllTv H hil := fun c => by
  simpa using tv_mem_of_comm h hjl hil (H1 c) (hK (tv_mem_Cg0 hjl (one_mem _)))

theorem AllTv.left {i j l : Ix} {h : i ≠ j} (H1 : AllTv H h) (hli : l ≠ i) (hlj : l ≠ j) :
    AllTv H hlj := fun c => by
  simpa using tv_mem_of_comm hli h hlj (hK (tv_mem_Cg0 hli (one_mem _))) (H1 c)

/-- A subgroup containing `K_v` and every transvection in one position is everything. -/
theorem eq_top_of_allTv {i j l : Ix} (h : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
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
  have : Nontrivial Ix := ⟨⟨i, j, h⟩⟩
  refine eq_top_of_tv_mem fun a b hab c => ?_
  by_cases ha : i = a
  · subst ha; exact row b hab c
  by_cases hb : b = i
  · subst hb; exact col a hab c
  simpa using tv_mem_of_comm (Ne.symm ha) (Ne.symm hb) hab (col a _ c)
    (hK (tv_mem_Cg0 _ (one_mem _)))

/-- A subgroup containing `K_v` and a non-integral transvection is everything. -/
theorem eq_top_of_big_tv {i j l : Ix} (h : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {a : Kv v} (ha : a ∉ Ov v) (hm : tv h a ∈ H) : H = ⊤ := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (zero_mem _)
  have hai : a⁻¹ ∈ Ov v := ((Ov v).mem_or_inv_mem a).resolve_left ha
  have int : ∀ {a b : Ix} (hab : a ≠ b) {c : Kv v}, c ∈ Ov v → tv hab c ∈ H :=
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
/-- Conjugating by a column operation. -/
theorem un_mul_tvc {i j : Cl} (hij : i ≠ j) (c : Kv v) (x : Vc v) :
    un x * tv (fun e => hij (Sum.inr_injective e) : (Sum.inr i : Ix) ≠ Sum.inr j) c =
      tv (fun e => hij (Sum.inr_injective e) : (Sum.inr i : Ix) ≠ Sum.inr j) c *
        un (x + fun p => if p.2 = j then x (p.1, i) * c else 0) := by
  apply sl_ext
  have h0 : ∀ y : Vc v, single (Sum.inr i : Ix) (Sum.inr j) c * upM y = 0 := fun y => by
    ext (a | a) (b | b) <;> simp [Matrix.mul_apply, single_apply]
  have h1 : upM x * single (Sum.inr i : Ix) (Sum.inr j) c =
      upM fun p => if p.2 = j then x (p.1, i) * c else 0 := by
    ext (a | a) (b | b)
    · simp [Matrix.mul_apply, single_apply]
    · by_cases hb : b = j
      · subst hb; simp [Matrix.mul_apply, single_apply]
      · simp [Matrix.mul_apply, single_apply, hb, Ne.symm hb]
    · simp [Matrix.mul_apply, single_apply]
    · simp [Matrix.mul_apply, single_apply]
  simp only [mat_mul, mat_un, mat_tv, mul_add, add_mul, one_mul, mul_one, h0, h1, upM_add,
    add_zero]
  abel

/-- A proper subgroup containing `K_v` meets the unipotent group in its integral points. -/
theorem un_mem_iff_of_ne_top (hH : H ≠ ⊤) (x : Vc v) : un x ∈ H ↔ Dp2 0 x := by
  refine ⟨fun hx ⟨a, i⟩ => Dp.zero_iff.2 ?_, fun hx => hK (un_mem_Cg.2 hx)⟩
  by_contra hc
  let j : Cl := (!i.1, i.2)
  have hj : i ≠ j := fun e => by simpa [j] using congrArg Prod.fst e
  have hij : (Sum.inr i : Ix) ≠ Sum.inr j := fun e => hj (Sum.inr_injective e)
  have hy := hK (tv_mem_Cg0 hij (one_mem _))
  let y : Vc v := fun p => if p.2 = j then x (p.1, i) * 1 else 0
  have e : un (x + y) = (tv hij 1)⁻¹ * un x * tv hij 1 := by
    rw [mul_assoc, un_mul_tvc hj, inv_mul_cancel_left]
  have h2 : un y ∈ H := by
    rw [← add_sub_cancel_left x y, ← un_neg_add, e]
    exact mul_mem (inv_mem hx) (mul_mem (mul_mem (inv_mem hy) hx) hy)
  have hab : (Sum.inl (!a) : Ix) ≠ Sum.inl a := by simp
  have hz := hK (tv_mem_Cg0 hab (one_mem _))
  have e2 : tv hab (1 : Kv v) * un y = un (y + Pi.single (!a, j) (x (a, i))) * tv hab 1 := by
    apply sl_ext
    have h0 : ∀ y : Vc v, upM y * single (Sum.inl (!a) : Ix) (Sum.inl a : Ix) (1 : Kv v) = 0 :=
      fun y => by
      ext (r | r) (s | s) <;> simp [Matrix.mul_apply, single_apply]
    have h1 : single (Sum.inl (!a) : Ix) (Sum.inl a) (1 : Kv v) * upM y =
        upM (Pi.single (!a, j) (x (a, i))) := by
      ext (r | r) (s | s)
      · simp [Matrix.mul_apply, single_apply]
      · cases a <;> cases r <;> by_cases hs : s = j <;>
          simp [Matrix.mul_apply, single_apply, y, hs]
      · simp [Matrix.mul_apply, single_apply]
      · simp [Matrix.mul_apply, single_apply]
    simp only [mat_mul, mat_un, mat_tv, mul_add, add_mul, one_mul, mul_one, h0, h1, upM_add,
      add_zero]
    abel
  have e3 : un (y + Pi.single (!a, j) (x (a, i))) = tv hab 1 * un y * (tv hab 1)⁻¹ := by
    rw [e2, mul_inv_cancel_right]
  have h3 : un (Pi.single (!a, j) (x (a, i))) ∈ H := by
    rw [← add_sub_cancel_left y (Pi.single _ _), ← un_neg_add, e3]
    exact mul_mem (inv_mem h2) (mul_mem (mul_mem hz h2) (inv_mem hz))
  rw [un_single] at h3
  exact hH (eq_top_of_big_tv hK _ hab Sum.inr_ne_inl hc h3)

end Over

end

end LayerExclusion.L
end
