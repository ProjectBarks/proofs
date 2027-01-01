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

public import CubicKernel.Base
public import CubicKernel.Windows.Val
public import CubicKernel.Group.SL3

@[expose] public section

/-!
# The local group `SL₃(ℚ_v)`: congruence subgroups, unipotent group, torus, cocharacter
-/

set_option linter.unusedSectionVars false

namespace CubicKernel.Layers

open CubicKernel.Defs CubicKernel.Core Matrix

noncomputable section

variable {v : Place}

/-- `SL₃(ℚ_v)`. -/
abbrev G3 (v : Place) := SL3 (Kv v)

/-! ## Depth of matrices -/

/-- Every entry of `A` lies in `p^n ℤ_v`. -/
def MDp (n : ℕ) (A : M3 (Kv v)) : Prop := ∀ i j, Dp v n (A i j)

theorem one_mem_Ov (i j : Fin 3) : (1 : M3 (Kv v)) i j ∈ Ov v := by
  rw [Matrix.one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]

theorem MDp.mono {m n : ℕ} {A : M3 (Kv v)} (h : m ≤ n) (hA : MDp n A) : MDp m A :=
  fun i j => (hA i j).mono h

theorem MDp.add {n : ℕ} {A B : M3 (Kv v)} (hA : MDp n A) (hB : MDp n B) : MDp n (A + B) :=
  fun i j => (hA i j).add (hB i j)

theorem MDp.sub {n : ℕ} {A B : M3 (Kv v)} (hA : MDp n A) (hB : MDp n B) : MDp n (A - B) :=
  fun i j => (hA i j).sub (hB i j)

theorem MDp.neg {n : ℕ} {A : M3 (Kv v)} (hA : MDp n A) : MDp n (-A) := fun i j => (hA i j).neg

theorem MDp.mul {m n : ℕ} {A B : M3 (Kv v)} (hA : MDp m A) (hB : MDp n B) :
    MDp (m + n) (A * B) := fun i j => by
  rw [Matrix.mul_apply]; exact Dp.sum fun k _ => (hA i k).mul (hB k j)

theorem MDp.mul_left {n : ℕ} {A B : M3 (Kv v)} (hB : MDp n B) (hA : MDp 0 A) : MDp n (A * B) := by
  simpa using hA.mul hB

theorem MDp.mul_right {n : ℕ} {A B : M3 (Kv v)} (hA : MDp n A) (hB : MDp 0 B) :
    MDp n (A * B) := (hA.mul hB : MDp (n + 0) _)

theorem MDp.nsmul {n : ℕ} {A : M3 (Kv v)} (hA : MDp n A) (k : ℕ) : MDp n (k • A) := by
  rw [← Nat.cast_smul_eq_nsmul (Kv v)]
  exact fun i j => (hA i j).mul_left (natCast_mem _ _)

theorem mdp_one : MDp 0 (1 : M3 (Kv v)) := fun i j => Dp.zero_iff.2 (one_mem_Ov i j)

theorem mdp_of_sub {g : G3 v} {n : ℕ} (h : MDp n (mat g - 1)) : MDp 0 (mat g) := by
  simpa using (h.mono (Nat.zero_le n)).add mdp_one

theorem mdp_inv {g : G3 v} (h : MDp 0 (mat g)) : MDp 0 (mat g⁻¹) := by
  have h' : ∀ i j, mat g i j ∈ Ov v := fun i j => Dp.zero_iff.1 (h i j)
  let A : M3 (Ov v) := Matrix.of fun i j => ⟨mat g i j, h' i j⟩
  have e : mat g⁻¹ = (Ov v).subtype.mapMatrix A.adjugate := by
    rw [RingHom.map_adjugate]; rfl
  intro i j
  rw [e]; exact Dp.zero_iff.2 (A.adjugate i j).2

variable (v) in
/-- `K_v(n)` in `SL₃(ℚ_v)`. -/
def Cg (n : ℕ) : Subgroup (G3 v) where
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

theorem mem_Cg {n : ℕ} {g : G3 v} : g ∈ Cg v n ↔ MDp n (mat g - 1) := Iff.rfl

theorem mem_Cg_iff {n : ℕ} {g : G3 v} : g ∈ Cg v n ↔ SLCong n g :=
  forall_congr' fun _ => forall_congr' fun _ => Dp.vdeep

theorem Cg_anti {m n : ℕ} (h : m ≤ n) : Cg v n ≤ Cg v m := fun _ hg => MDp.mono h hg

theorem mem_Cg0 {g : G3 v} : g ∈ Cg v 0 ↔ ∀ i j, mat g i j ∈ Ov v :=
  ⟨fun h i j => Dp.zero_iff.1 (mdp_of_sub h i j), fun h =>
    MDp.sub (fun i j => Dp.zero_iff.2 (h i j)) mdp_one⟩

theorem conj_mem_Cg {n : ℕ} {k g : G3 v} (hk : k ∈ Cg v 0) (hg : g ∈ Cg v n) :
    k * g * k⁻¹ ∈ Cg v n := by
  rw [mem_Cg, mat_mul, mat_mul]
  have : mat k * mat g * mat k⁻¹ - 1 = mat k * (mat g - 1) * mat k⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, mat_mul_inv]
  rw [this]
  exact (MDp.mul_left hg (mdp_of_sub hk)).mul_right (mdp_of_sub (inv_mem hk))

theorem conj_mem_Cg' {n : ℕ} {k g : G3 v} (hk : k ∈ Cg v 0) (hg : g ∈ Cg v n) :
    k⁻¹ * g * k ∈ Cg v n := by simpa using conj_mem_Cg (inv_mem hk) hg

theorem inv_mul_mem_Cg {n : ℕ} {g h : G3 v} (hg : g ∈ Cg v 0) (H : MDp n (mat h - mat g)) :
    g⁻¹ * h ∈ Cg v n := by
  rw [mem_Cg, mat_mul, ← mat_inv_mul g, ← mul_sub]
  exact H.mul_left (mdp_of_sub (inv_mem hg))

/-! ### Index and the pro-`p` property -/

/-- A cover of `K_v` by cosets of `K_v(n)`. -/
theorem exists_cover_Cg (n : ℕ) :
    ∃ T : Finset (G3 v), T.card ≤ (v.prime ^ n) ^ 9 ∧ (∀ c ∈ T, c ∈ Cg v 0) ∧
      ∀ g ∈ Cg v 0, ∃ c ∈ T, c⁻¹ * g ∈ Cg v n := by
  classical
  let f : G3 v → M3 (ZMod (v.prime ^ n)) := fun g => (mat g).map (red v n)
  let r : M3 (ZMod (v.prime ^ n)) → G3 v := fun A =>
    if h : ∃ g ∈ Cg v 0, f g = A then h.choose else 1
  have hr : ∀ A, r A ∈ Cg v 0 := fun A => by
    simp only [r]; split_ifs with h
    exacts [h.choose_spec.1, one_mem _]
  refine ⟨Finset.univ.image r, Finset.card_image_le.trans ?_, fun c hc => ?_, fun g hg => ?_⟩
  · rw [← pow_mul]; change Fintype.card (Fin 3 → Fin 3 → ZMod (v.prime ^ n)) ≤ _
    simp [ZMod.card, ← pow_mul, mul_assoc]
  · obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 hc; exact hr A
  · have h : ∃ g' ∈ Cg v 0, f g' = f g := ⟨g, hg, rfl⟩
    have e : r (f g) = h.choose := dif_pos h
    refine ⟨r (f g), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [e]
    obtain ⟨h1, h2⟩ := h.choose_spec
    exact inv_mul_mem_Cg h1 fun i j =>
      (red_eq_iff (mem_Cg0.1 hg i j) (mem_Cg0.1 h1 i j)).1 (congrFun (congrFun h2 i) j).symm

theorem pow_sub_one_aux {k : ℕ} (hk : 1 ≤ k) {A : M3 (Kv v)} (hA : MDp k A) (m : ℕ) :
    MDp (k + 1) ((1 + A) ^ m - 1 - m • A) := by
  induction m with
  | zero => intro i j; simpa using Dp.zero (v := v) (k + 1)
  | succ m ih =>
    have hB : MDp k ((1 + A) ^ m - 1) := by
      simpa using (ih.mono (Nat.le_succ k)).add (hA.nsmul m)
    have : (1 + A) ^ (m + 1) - 1 - (m + 1) • A =
        ((1 + A) ^ m - 1 - m • A) + ((1 + A) ^ m - 1) * A := by
      rw [pow_succ, succ_nsmul]; noncomm_ring
    rw [this]; exact ih.add ((hB.mul hA).mono (by omega))

theorem dp_prime : Dp v 1 (v.prime : Kv v) := by simpa using Dp.self (v := v) 1

theorem pow_prime_mem_Cg {k : ℕ} (hk : 1 ≤ k) {g : G3 v} (hg : g ∈ Cg v k) :
    g ^ v.prime ∈ Cg v (k + 1) := by
  have h := pow_sub_one_aux hk hg v.prime
  rw [add_sub_cancel] at h
  have h2 : MDp (k + 1) (v.prime • (mat g - 1)) := fun i j => by
    rw [Matrix.smul_apply, nsmul_eq_mul, add_comm]
    exact dp_prime.mul (hg i j)
  rw [mem_Cg, mat_pow]; simpa using h.add h2

theorem pow_pow_mem_Cg {k : ℕ} (hk : 1 ≤ k) {g : G3 v} (hg : g ∈ Cg v k) (j : ℕ) :
    g ^ v.prime ^ j ∈ Cg v (k + j) := by
  induction j with
  | zero => simpa using hg
  | succ j ih => rw [pow_succ, pow_mul]; exact pow_prime_mem_Cg (k := k + j) (by omega) ih

/-! ## Transvections and the unipotent group -/

theorem tv_mem_Cg {n : ℕ} {i j : Fin 3} (h : i ≠ j) {c : Kv v} (hc : Dp v n c) :
    tv h c ∈ Cg v n := fun a b => by
  rw [mat_tv, add_sub_cancel_left, single_apply]
  split_ifs
  exacts [hc, Dp.zero n]

theorem dp_of_tv_mem_Cg {n : ℕ} {i j : Fin 3} {h : i ≠ j} {c : Kv v} (hc : tv h c ∈ Cg v n) :
    Dp v n c := by
  simpa [mat_tv] using hc i j

/-- Both coordinates lie in `p^n ℤ_v`. -/
def Dp2 (n : ℕ) (x : Kv v × Kv v) : Prop := Dp v n x.1 ∧ Dp v n x.2

theorem un_mem_Cg {n : ℕ} {x : Kv v × Kv v} : un x ∈ Cg v n ↔ Dp2 n x := by
  constructor
  · intro h; exact ⟨by simpa using h 0 1, by simpa using h 0 2⟩
  · intro h; rw [un_eq_tv]; exact mul_mem (tv_mem_Cg _ h.1) (tv_mem_Cg _ h.2)

theorem un_sub (x y : Kv v × Kv v) : un (x - y) = un x * (un y)⁻¹ := by
  rw [un_inv, ← un_add, sub_eq_add_neg]

theorem un_neg_add (x y : Kv v × Kv v) : (un x)⁻¹ * un y = un (y - x) := by
  rw [un_inv, ← un_add, neg_add_eq_sub]

theorem un_nsmul (x : Kv v × Kv v) (n : ℕ) : un (n • x) = un x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, un_add, ih, pow_succ]

theorem un_commute (x y : Kv v × Kv v) : Commute (un x) (un y) := by
  change un x * un y = un y * un x
  rw [← un_add, ← un_add, add_comm]

/-! ## Diagonal elements -/

theorem isDiag_det {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) : d 0 * d 1 * d 2 = 1 := by
  have := det_mat g
  rwa [show mat g = diagonal d from h, det_diagonal, Fin.prod_univ_three] at this

theorem isDiag_eq {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) : g = dg d (isDiag_det h) :=
  sl_ext h

theorem isDiag_apply {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) (i : Fin 3) :
    mat g i i = d i := by rw [show mat g = diagonal d from h, diagonal_apply_eq]

theorem isDiag_ne {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) (i : Fin 3) : d i ≠ 0 := by
  have := isDiag_det h
  intro h0
  fin_cases i <;> simp_all

theorem isDiag_mul {g g' : G3 v} {d d' : Fin 3 → Kv v} (h : IsDiag g d) (h' : IsDiag g' d') :
    IsDiag (g * g') (d * d') := by
  change mat g * mat g' = _
  rw [show mat g = diagonal d from h, show mat g' = diagonal d' from h', diagonal_mul_diagonal]; rfl

theorem isDiag_inv {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) :
    IsDiag g⁻¹ fun i => (d i)⁻¹ := mat_inv_eq (by
  rw [show mat g = diagonal d from h, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (isDiag_ne h i)))

theorem isDiag_pow {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) (n : ℕ) :
    IsDiag (g ^ n) (d ^ n) := by
  change mat (g ^ n) = _
  rw [mat_pow, show mat g = diagonal d from h, diagonal_pow]

theorem isDiag_commute {g g' : G3 v} {d d' : Fin 3 → Kv v} (h : IsDiag g d)
    (h' : IsDiag g' d') : Commute g g' :=
  sl_ext ((isDiag_mul h h').trans (by rw [mul_comm]; exact (isDiag_mul h' h).symm))

theorem isDiag_mem_Cg {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) {n : ℕ} :
    g ∈ Cg v n ↔ ∀ i, Dp v n (d i - 1) := by
  refine ⟨fun H i => by simpa [isDiag_apply h] using H i i, fun H i j => ?_⟩
  rw [show mat g = diagonal d from h, ← diagonal_one, diagonal_sub, diagonal_apply]
  split_ifs
  exacts [H i, Dp.zero n]

/-- Scaling of both coordinates. -/
def sc (c x : Kv v × Kv v) : Kv v × Kv v := (c.1 * x.1, c.2 * x.2)

/-- The ratios `(d₀/d₁, d₀/d₂)`. -/
def rt (d : Fin 3 → Kv v) : Kv v × Kv v := (d 0 / d 1, d 0 / d 2)

theorem isDiag_mul_un {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) (x : Kv v × Kv v) :
    g * un x = un (sc (rt d) x) * g := by
  have h1 := isDiag_ne h 1
  have h2 := isDiag_ne h 2
  rw [isDiag_eq h]
  exact dg_mul_un _ _ (by simp only [sc, rt]; field_simp) (by simp only [sc, rt]; field_simp)

theorem isDiag_conj_apply {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) (k : G3 v)
    (i j : Fin 3) : (mat (g * k * g⁻¹) - 1) i j = d i / d j * (mat k - 1) i j := by
  have : mat (g * k * g⁻¹) - 1 = mat g * (mat k - 1) * mat g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, mat_mul_inv]; rfl
  rw [this, show mat g = diagonal d from h, show mat g⁻¹ = diagonal _ from isDiag_inv h,
    mul_diagonal, diagonal_mul]
  ring

/-! ## The cocharacter -/

/-- The entries of `bb^e`. -/
def bbd (v : Place) (e : ℕ) : Fin 3 → Kv v := ![pp v (2 * e), (pp v e)⁻¹, (pp v e)⁻¹]

theorem bbd_det (e : ℕ) : bbd v e 0 * bbd v e 1 * bbd v e 2 = 1 := by
  have := pp_ne (v := v) e
  simp only [bbd, cons_val_zero, cons_val_one, cons_val, two_mul, pp_add]
  field_simp

variable (v) in
/-- `bb^e = diag(p^{2e}, p^{-e}, p^{-e})`. -/
def bb (e : ℕ) : G3 v := dg (bbd v e) (bbd_det e)

theorem isDiag_bb (e : ℕ) : IsDiag (bb v e) (bbd v e) := rfl

theorem bb_mul_un (e : ℕ) (x : Kv v × Kv v) :
    bb v e * un x = un (pp v (3 * e) • x) * bb v e := by
  have := pp_ne (v := v) e
  have e3 : pp v (3 * e) = pp v (2 * e) * pp v e := by rw [← pp_add]; congr 1; ring
  refine dg_mul_un _ _ ?_ ?_ <;> simp only [bbd, e3, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, cons_val_zero, cons_val_one, cons_val] <;> field_simp

theorem bb_inv_mul_un (e : ℕ) (x : Kv v × Kv v) :
    (bb v e)⁻¹ * un x = un ((pp v (3 * e))⁻¹ • x) * (bb v e)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, bb_mul_un, smul_smul, mul_inv_cancel₀ (pp_ne _),
    one_smul, mul_inv_cancel_right]

theorem dp_bb_ratio (e : ℕ) (i j : Fin 3) : pp v (3 * e) * (bbd v e i / bbd v e j) ∈ Ov v := by
  have hp := prime_ne_zero v
  have h3 : pp v (3 * e) * (pp v (2 * e) / (pp v e)⁻¹) = pp v (6 * e) := by
    simp only [pp]; field_simp; ring
  have h3' : pp v (3 * e) * ((pp v e)⁻¹ / pp v (2 * e)) = 1 := by
    simp only [pp]; field_simp; ring
  have h0 : ∀ a : Kv v, a ≠ 0 → pp v (3 * e) * (a / a) ∈ Ov v := fun a ha => by
    rw [div_self ha, mul_one]; exact pp_mem _
  have A := h0 _ (pp_ne (v := v) (2 * e))
  have B := h0 _ (inv_ne_zero (pp_ne (v := v) e))
  have C : pp v (3 * e) * (pp v (2 * e) / (pp v e)⁻¹) ∈ Ov v := h3 ▸ pp_mem _
  have D : pp v (3 * e) * ((pp v e)⁻¹ / pp v (2 * e)) ∈ Ov v := h3' ▸ one_mem _
  fin_cases i <;> fin_cases j
  exacts [A, C, C, D, B, B, D, B, B]

theorem conj_bb_mem_Cg {a e : ℕ} {g : G3 v} (hg : g ∈ Cg v (a + 3 * e)) :
    bb v e * g * (bb v e)⁻¹ ∈ Cg v a := fun i j => by
  rw [isDiag_conj_apply (isDiag_bb e)]
  obtain ⟨y, hy, he⟩ := Dp.iff.1 (hg i j)
  rw [he]
  exact Dp.iff.2 ⟨_, mul_mem (dp_bb_ratio e i j) hy, by ring⟩

theorem conj_bb_inv_mem_Cg {a e : ℕ} {g : G3 v} (hg : g ∈ Cg v (a + 3 * e)) :
    (bb v e)⁻¹ * g * bb v e ∈ Cg v a := fun i j => by
  have := isDiag_conj_apply (isDiag_inv (isDiag_bb (v := v) e)) g i j
  rw [inv_inv] at this
  rw [this, inv_div_inv]
  obtain ⟨y, hy, he⟩ := Dp.iff.1 (hg i j)
  rw [he]
  exact Dp.iff.2 ⟨_, mul_mem (dp_bb_ratio e j i) hy, by ring⟩

/-! ## Subgroups containing `K_v` -/

theorem inv_mem_of_not_mem {x : Kv v} (hx : x ∉ Ov v) : x⁻¹ ∈ Ov v :=
  ((Ov v).mem_or_inv_mem x).resolve_left hx

theorem ne_zero_of_not_mem {x : Kv v} (hx : x ∉ Ov v) : x ≠ 0 := by
  rintro rfl; exact hx (zero_mem _)

theorem exists_pow_inv_mul_mem {a : Kv v} (ha : a ∉ Ov v) (c : Kv v) :
    ∃ m : ℕ, a⁻¹ ^ m * c ∈ Ov v := by
  have h1 : 1 < ‖a‖ := not_le.1 fun h => ha ((norm_le_one_iff_mem v a).1 h)
  have h2 : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1
  have ht : Filter.Tendsto (fun m : ℕ => a⁻¹ ^ m * c) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2).mul_const c
  exact (ht.eventually ((isOpen_Ov v).mem_nhds (zero_mem _))).exists

theorem tv_mem_Cg0 {i j : Fin 3} (h : i ≠ j) {c : Kv v} (hc : c ∈ Ov v) : tv h c ∈ Cg v 0 :=
  tv_mem_Cg h (Dp.zero_iff.2 hc)

theorem wl_one_mem_Cg0 {i j : Fin 3} (h : i ≠ j) : wl h (1 : Kv v) ∈ Cg v 0 :=
  mul_mem (mul_mem (tv_mem_Cg0 _ (one_mem _)) (tv_mem_Cg0 _ (by simp)))
    (tv_mem_Cg0 _ (one_mem _))

/-! ## Levi elements -/

section Levi

variable {F : Type*} [Field F]

/-- The Levi transvection `[[1,0,0],[0,1,d],[0,c,1]]`, when `c d = 0`. -/
def levi (c d : F) (h : c * d = 0) : SL3 F :=
  ⟨!![1, 0, 0; 0, 1, d; 0, c, 1], by simp [det_fin_three, mul_comm d c, h]⟩

theorem levi_mul_un {c d : F} (h : c * d = 0) (x : F × F) :
    levi c d h * un x = un (x.1 - c * x.2, x.2 - d * x.1) * levi c d h := by
  apply sl_ext
  change !![1, 0, 0; 0, 1, d; 0, c, 1] * mat (un x) = mat (un _) * !![1, 0, 0; 0, 1, d; 0, c, 1]
  rw [mat_un, mat_un, Matrix.mul_fin_three, Matrix.mul_fin_three]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  · linear_combination x.1 * h
  · linear_combination x.2 * h

theorem comm_un_levi {c d : F} (h : c * d = 0) (x : F × F) :
    un x * levi c d h * (un x)⁻¹ * (levi c d h)⁻¹ = un (c * x.2, d * x.1) := by
  rw [mul_assoc (un x), un_inv, levi_mul_un, ← mul_assoc, ← un_add, mul_inv_cancel_right]
  congr 1; ext <;> simp

end Levi

theorem levi_mem_Cg0 {c d : Kv v} (hc : c ∈ Ov v) (hd : d ∈ Ov v) {h : c * d = 0} :
    levi c d h ∈ Cg v 0 := mem_Cg0.2 fun i j => by
  fin_cases i <;> fin_cases j <;> simp [levi, hc, hd]

section Over

variable {H : Subgroup (G3 v)} (hK : Cg v 0 ≤ H)
include hK

theorem tv_mem_of_comm {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {c d : Kv v}
    (hc : tv hij c ∈ H) (hd : tv hjk d ∈ H) : tv hik (c * d) ∈ H := by
  rw [← tv_comm' hij hjk hik]
  exact mul_mem (mul_mem (mul_mem hc hd) (inv_mem hc)) (inv_mem hd)

theorem mem_of_conj_eq {x g y : G3 v} (hx : x ∈ H) (hg : g ∈ H) (e : x * g = y * x) : y ∈ H := by
  rw [← mul_inv_eq_iff_eq_mul.2 e]; exact mul_mem (mul_mem hx hg) (inv_mem hx)

/-- A subgroup containing `K_v` and every transvection in one position is everything. -/
theorem eq_top_of_all_tv {i j : Fin 3} (h : i ≠ j) (H1 : ∀ c, tv h c ∈ H) : H = ⊤ := by
  obtain ⟨hik, hkj⟩ := third_ne i j h
  set k := third i j
  have one : ∀ {a b : Fin 3} (hab : a ≠ b), tv hab (1 : Kv v) ∈ H := fun hab =>
    hK (tv_mem_Cg0 hab (one_mem _))
  have H2 : ∀ c, tv hik c ∈ H := fun c => by simpa using tv_mem_of_comm hK h hkj.symm hik (H1 c) (one _)
  have H3 : ∀ c, tv hkj c ∈ H := fun c => by simpa using tv_mem_of_comm hK hik.symm h hkj (one _) (H1 c)
  have H4 : ∀ c, tv hik.symm c ∈ H := fun c => by simpa using tv_mem_of_comm hK hkj h.symm hik.symm (H3 c) (one _)
  have H5 : ∀ c, tv hkj.symm c ∈ H := fun c => by simpa using tv_mem_of_comm hK h.symm hik hkj.symm (one _) (H2 c)
  have H6 : ∀ c, tv h.symm c ∈ H := fun c => by simpa using tv_mem_of_comm hK hkj.symm hik.symm h.symm (one _) (H4 c)
  refine eq_top_of_tv_mem fun a b hab c => ?_
  rcases eq_or_third i j a h with rfl | rfl | rfl <;> rcases eq_or_third _ _ b h with rfl | rfl | rfl
  all_goals first | exact absurd rfl hab | exact H1 c | exact H2 c | exact H3 c | exact H4 c | exact H5 c | exact H6 c

/-- A subgroup containing `K_v` and a non-integral transvection is everything. -/
theorem eq_top_of_big_tv {i j : Fin 3} (h : i ≠ j) {a : Kv v} (ha : a ∉ Ov v)
    (hm : tv h a ∈ H) : H = ⊤ := by
  obtain ⟨hik, hkj⟩ := third_ne i j h
  have ha0 := ne_zero_of_not_mem ha
  have hw : wl h a ∈ H :=
    mul_mem (mul_mem hm (hK (tv_mem_Cg0 _ (neg_mem (inv_mem_of_not_mem ha))))) hm
  have hw' : wl h (-1 : Kv v) ∈ H := mul_mem (mul_mem (hK (tv_mem_Cg0 _ (by simp)))
    (hK (tv_mem_Cg0 _ (by simp)))) (hK (tv_mem_Cg0 _ (by simp)))
  set D := SpecialLinearGroup.diag2n h a ha0
  have hD : D ∈ H := by simp only [D]; rw [diag2n_eq_wl]; exact mul_mem hw hw'
  have hdiag : IsDiag D fun r => if r = i then a else if r = j then a⁻¹ else 1 :=
    SpecialLinearGroup.diag2n_coe h a ha0
  have step : ∀ c, tv hik c ∈ H → tv hik (a * c) ∈ H := fun c hc =>
    mem_of_conj_eq hK hD hc (by
      rw [isDiag_eq hdiag]
      exact dg_mul_tv _ _ _ (by simp [hik.symm, hkj]))
  have iter : ∀ (m : ℕ) c, tv hik c ∈ H → tv hik (a ^ m * c) ∈ H := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro c hc; rw [pow_succ', mul_assoc]; exact step _ (ih c hc)
  refine eq_top_of_all_tv hK hik fun c => ?_
  obtain ⟨m, hm⟩ := exists_pow_inv_mul_mem ha c
  have := iter m _ (hK (tv_mem_Cg0 hik hm))
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, one_mul] at this

/-- A proper subgroup containing `K_v` meets the unipotent group in its integral points. -/
theorem un_mem_iff_of_ne_top (hH : H ≠ ⊤) (x : Kv v × Kv v) : un x ∈ H ↔ Dp2 0 x := by
  refine ⟨fun hx => ?_, fun hx => hK (un_mem_Cg.2 hx)⟩
  have cm : ∀ {y : G3 v}, y ∈ Cg v 0 → un x * y * (un x)⁻¹ * y⁻¹ ∈ H := fun hy =>
    mul_mem (mul_mem (mul_mem hx (hK hy)) (inv_mem hx)) (inv_mem (hK hy))
  rw [Dp2, Dp.zero_iff, Dp.zero_iff]
  constructor <;> by_contra hc
  · have := cm (levi_mem_Cg0 (c := 0) (d := 1) (zero_mem _) (one_mem _) (h := zero_mul _))
    rw [comm_un_levi, zero_mul, one_mul, un_right] at this
    exact hH (eq_top_of_big_tv hK _ hc this)
  · have := cm (levi_mem_Cg0 (c := 1) (d := 0) (one_mem _) (zero_mem _) (h := mul_zero _))

    rw [comm_un_levi, zero_mul, one_mul, un_left] at this
    exact hH (eq_top_of_big_tv hK _ hc this)

end Over

end

end CubicKernel.Layers
