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

public import FunctionFieldKernel.Trees.Gauge

/-!
# Reduction modulo the uniformizer and the lines in the residue plane

The `q + 1` neighbours of the standard lattice are represented by explicit matrices
`nb l`, one for each line `l` of the plane over the residue field.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Trees

noncomputable section

variable {K : Type} [Field K] [DVal K]

/-! ### Residues -/

open Classical in
/-- An integral element in the valuation ring (junk value `0` otherwise). -/
def toInt (x : K) : Ints K := if h : val x ≤ 1 then ⟨x, h⟩ else 0

theorem coe_toInt {x : K} (hx : Bd 0 x) : (toInt x : K) = x := by
  rw [toInt, dite_eq_left (bd_zero_iff.1 hx)]

theorem toInt_coe (z : Ints K) : toInt (z : K) = z := Subtype.ext (coe_toInt (bd_zero_iff.2 z.2))

/-- The residue of an integral element (junk value `0` otherwise). -/
def res (x : K) : Res K := IsLocalRing.residue _ (toInt x)

theorem res_coe (z : Ints K) : res (z : K) = IsLocalRing.residue _ z := by rw [res, toInt_coe]

theorem res_add {x y : K} (hx : Bd 0 x) (hy : Bd 0 y) : res (x + y) = res x + res y := by
  have : toInt (x + y) = toInt x + toInt y := Subtype.ext (by
    change (toInt (x + y) : K) = (toInt x : K) + toInt y
    rw [coe_toInt (hx.add hy), coe_toInt hx, coe_toInt hy])
  rw [res, this, map_add]; rfl

theorem res_sub {x y : K} (hx : Bd 0 x) (hy : Bd 0 y) : res (x - y) = res x - res y := by
  have : toInt (x - y) = toInt x - toInt y := Subtype.ext (by
    change (toInt (x - y) : K) = (toInt x : K) - toInt y
    rw [coe_toInt (hx.sub hy), coe_toInt hx, coe_toInt hy])
  rw [res, this, map_sub]; rfl

theorem res_mul {x y : K} (hx : Bd 0 x) (hy : Bd 0 y) : res (x * y) = res x * res y := by
  have : toInt (x * y) = toInt x * toInt y := Subtype.ext (by
    change (toInt (x * y) : K) = (toInt x : K) * toInt y
    rw [coe_toInt (show Bd 0 (x * y) from hx.mul hy), coe_toInt hx, coe_toInt hy])
  rw [res, this, map_mul]; rfl

theorem res_neg {x : K} (hx : Bd 0 x) : res (-x) = -res x := by
  have : toInt (-x) = -toInt x := Subtype.ext (by
    change (toInt (-x) : K) = -(toInt x : K)
    rw [coe_toInt hx.neg, coe_toInt hx])
  rw [res, this, map_neg]; rfl

theorem res_zero : res (0 : K) = 0 := (res_coe (0 : Ints K)).trans (map_zero _)

theorem res_one : res (1 : K) = 1 := (res_coe (1 : Ints K)).trans (map_one _)

theorem res_eq_zero {x : K} (hx : Bd 0 x) : res x = 0 ↔ Bd (-1) x := by
  rw [res, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, coe_toInt hx,
    bd_neg_one_iff]

/-- A lift of a residue to the valuation ring. -/
def lift (s : Res K) : K := (Function.surjInv IsLocalRing.residue_surjective s : Ints K)

theorem bd_lift (s : Res K) : Bd 0 (lift s) :=
  bd_zero_iff.2 (Function.surjInv IsLocalRing.residue_surjective s : Ints K).2

theorem res_lift (s : Res K) : res (lift s) = s := by
  rw [lift, res_coe]; exact Function.surjInv_eq _ _

/-- Matrices over the residue field. -/
abbrev R2 (K : Type) [Field K] [DVal K] := Matrix (Fin 2) (Fin 2) (Res K)

/-- Reduction of an integral matrix. -/
def red (A : M2 K) : R2 K := Matrix.of fun i j => res (A i j)

@[simp] theorem red_apply (A : M2 K) (i j : Fin 2) : red A i j = res (A i j) := rfl

theorem red_mul {A B : M2 K} (hA : MBd 0 A) (hB : MBd 0 B) : red (A * B) = red A * red B := by
  ext i j
  rw [red_apply, mul_apply2, mul_apply2, res_add ((hA i 0).mul (hB 0 j)) ((hA i 1).mul (hB 1 j)),
    res_mul (hA i 0) (hB 0 j), res_mul (hA i 1) (hB 1 j)]
  rfl

theorem red_eq_zero {A : M2 K} (hA : MBd 0 A) : red A = 0 ↔ MBd (-1) A := by
  rw [← Matrix.ext_iff]
  exact forall₂_congr fun i j => res_eq_zero (hA i j)

theorem red_det {A : M2 K} (hA : MBd 0 A) : (red A).det = res A.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two,
    res_sub ((hA 0 0).mul (hA 1 1)) ((hA 0 1).mul (hA 1 0)),
    res_mul (hA 0 0) (hA 1 1), res_mul (hA 0 1) (hA 1 0)]
  rfl

/-! ### Lines -/

/-- The projective line over `Res K`. -/
abbrev Line (K : Type) [Field K] [DVal K] := Option (Res K)

/-- The matrix `N_l` modulo `ϖ`: its image is the line `l`. -/
def nbR : Line K → R2 K
  | some s => !![0, s; 0, 1]
  | none => !![1, 0; 0, 0]

/-- `B` kills the line `l`. -/
def Kills (B : R2 K) : Line K → Prop
  | some s => B 0 0 * s + B 0 1 = 0 ∧ B 1 0 * s + B 1 1 = 0
  | none => B 0 0 = 0 ∧ B 1 0 = 0

/-- The image of `B` lies in the line `l`. -/
def Into (B : R2 K) : Line K → Prop
  | some s => B 0 0 - s * B 1 0 = 0 ∧ B 0 1 - s * B 1 1 = 0
  | none => B 1 0 = 0 ∧ B 1 1 = 0

theorem r2_eq_zero {B : R2 K} : B = 0 ↔ B 0 0 = 0 ∧ B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = 0 := by
  rw [← Matrix.ext_iff, forall_fin2]; rfl

theorem mul_nbR_eq_zero (B : R2 K) (l : Line K) : B * nbR l = 0 ↔ Kills B l := by
  rw [r2_eq_zero]
  cases l <;> simp [mul_apply2, nbR, Kills]

theorem adj_nbR_mul_eq_zero (B : R2 K) (l : Line K) : adj (nbR l) * B = 0 ↔ Into B l := by
  rw [r2_eq_zero]
  cases l <;> simp [mul_apply2, nbR, adj, Into, sub_eq_add_neg]

theorem kills_unique {B : R2 K} (hB : B ≠ 0) {l m : Line K} (hl : Kills B l) (hm : Kills B m) :
    l = m := by
  rw [Ne, r2_eq_zero] at hB
  cases l with
  | none =>
    cases m with
    | none => rfl
    | some t =>
      obtain ⟨h1, h2⟩ := hl; obtain ⟨h3, h4⟩ := hm
      simp only [h1, h2, zero_mul, zero_add] at h3 h4
      exact absurd ⟨h1, h3, h2, h4⟩ hB
  | some s =>
    cases m with
    | none =>
      obtain ⟨h1, h2⟩ := hm; obtain ⟨h3, h4⟩ := hl
      simp only [h1, h2, zero_mul, zero_add] at h3 h4
      exact absurd ⟨h1, h3, h2, h4⟩ hB
    | some t =>
      obtain ⟨h1, h2⟩ := hl; obtain ⟨h3, h4⟩ := hm
      by_contra hne
      have hst : s - t ≠ 0 := sub_ne_zero.2 fun h => hne (by rw [h])
      have a0 : B 0 0 = 0 := (mul_eq_zero.1 (show B 0 0 * (s - t) = 0 by
        linear_combination h1 - h3)).resolve_right hst
      have a1 : B 1 0 = 0 := (mul_eq_zero.1 (show B 1 0 * (s - t) = 0 by
        linear_combination h2 - h4)).resolve_right hst
      simp only [a0, a1, zero_mul, zero_add] at h1 h2
      exact hB ⟨a0, h1, a1, h2⟩

theorem exists_kills {B : R2 K} (hd : B.det = 0) : ∃ l, Kills B l := by
  rw [Matrix.det_fin_two] at hd
  by_cases h0 : B 0 0 = 0
  · by_cases h1 : B 1 0 = 0
    · exact ⟨none, h0, h1⟩
    · refine ⟨some (-B 1 1 / B 1 0), ?_, by field_simp; ring⟩
      rw [h0] at hd ⊢
      have : B 0 1 = 0 := (mul_eq_zero.1 (show B 0 1 * B 1 0 = 0 by
        linear_combination -hd)).resolve_right h1
      simp [this]
  · refine ⟨some (-B 0 1 / B 0 0), by field_simp; ring, ?_⟩
    field_simp
    linear_combination hd

theorem into_iff_kills (B : R2 K) (l : Line K) : Into B l ↔ Kills (adj B) l := by
  cases l with
  | none => simp [Into, Kills, adj, and_comm]
  | some s =>
    simp only [Into, Kills, adj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination -h2, by linear_combination h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h2, by linear_combination -h1⟩

theorem adj_ne_zero {B : R2 K} (hB : B ≠ 0) : adj B ≠ 0 := by
  rw [Ne, r2_eq_zero] at *
  simp only [adj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, neg_eq_zero]
  tauto

theorem into_unique {B : R2 K} (hB : B ≠ 0) {l m : Line K} (hl : Into B l) (hm : Into B m) :
    l = m :=
  kills_unique (adj_ne_zero hB) ((into_iff_kills B l).1 hl) ((into_iff_kills B m).1 hm)

theorem exists_into {B : R2 K} (hd : B.det = 0) : ∃ l, Into B l := by
  obtain ⟨l, hl⟩ := exists_kills (B := adj B) (by rwa [det_adj])
  exact ⟨l, (into_iff_kills B l).2 hl⟩

/-! ### Standard neighbours -/

/-- The standard matrix of determinant `ϖ` attached to the line `l`. -/
def nbM : Line K → M2 K
  | some s => !![unif K, lift s; 0, 1]
  | none => !![1, 0; 0, unif K]

theorem det_nbM (l : Line K) : (nbM l).det = unif K := by
  cases l <;> simp [nbM, Matrix.det_fin_two]

/-- `nbM l` as an element of `GL₂`. -/
def nb (l : Line K) : G2 K := gl (nbM l) (by rw [det_nbM]; exact unif_ne)

@[simp] theorem mat_nb (l : Line K) : mat (nb l) = nbM l := rfl

theorem dex_nb (l : Line K) : dex (nb l) = -1 := by rw [dex, mat_nb, det_nbM, ex_unif]

theorem mbd_nbM (l : Line K) : MBd 0 (nbM l) := by
  unfold MBd; rw [forall_fin2]
  cases l
  · exact ⟨bd_one, bd_zero _, bd_zero _, bd_unif.mono (by omega)⟩
  · exact ⟨bd_unif.mono (by omega), bd_lift _, bd_zero _, bd_one⟩

theorem res_unif : res (unif K) = 0 := (res_eq_zero (bd_unif.mono (by omega))).2 bd_unif

theorem red_nbM (l : Line K) : red (nbM l) = nbR l := by
  ext i j
  cases l <;> fin_cases i <;> fin_cases j <;> simp [nbM, nbR, res_unif, res_lift, res_zero, res_one]

theorem red_adj {A : M2 K} (hA : MBd 0 A) : red (adj A) = adj (red A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj, res_neg, hA 0 1, hA 1 0]

theorem nbR_ne_zero (l : Line K) : nbR l ≠ 0 := by
  rw [Ne, r2_eq_zero]; cases l <;> simp [nbR]

/-! ### Primitive representatives -/

/-- `g` is integral and nonzero modulo `ϖ`. -/
def Prim (g : G2 K) : Prop := top (mat g) = 0

theorem Prim.mbd {g : G2 K} (h : Prim g) : MBd 0 (mat g) := h ▸ mbd_top (det_ne g)

theorem Prim.red_ne {g : G2 K} (h : Prim g) : red (mat g) ≠ 0 := by
  rw [Ne, red_eq_zero h.mbd, mbd_iff (det_ne g), h]; omega

theorem prim_of {g : G2 K} (h1 : MBd 0 (mat g)) (h2 : red (mat g) ≠ 0) : Prim g :=
  top_eq (det_ne g) h1 (by rwa [Ne, red_eq_zero h1] at h2)

theorem Prim.len_eq {g : G2 K} (h : Prim g) : (len g : ℤ) = -dex g := by
  rw [KernelCore.Trees.len_eq, h]; ring

theorem Prim.red_det {g : G2 K} (h : Prim g) (hl : 0 < len g) : (red (mat g)).det = 0 := by
  rw [KernelCore.Trees.red_det h.mbd, res_eq_zero h.mbd.det, bd_iff (det_ne g)]
  have := h.len_eq; unfold dex at this; omega

theorem prim_nb (l : Line K) : Prim (nb l) :=
  prim_of (mbd_nbM l) (by rw [mat_nb, red_nbM]; exact nbR_ne_zero l)

theorem len_nb (l : Line K) : len (nb l) = 1 := by
  have := (prim_nb l).len_eq; rw [dex_nb] at this; omega

/-- If `g` is integral with unit determinant then `len g = 0`. -/
theorem len_eq_zero_of {g : G2 K} (h1 : MBd 0 (mat g)) (h2 : dex g = 0) : len g = 0 := by
  have := (mbd_iff (det_ne g)).1 h1
  have := len_eq g; omega

/-- Scaling `g` by a power of `ϖ`. -/
def scale (k : ℤ) (g : G2 K) : G2 K :=
  gl (unif K ^ k • mat g) (by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ unif_ne)) (det_ne g))

theorem top_scale (k : ℤ) (g : G2 K) : top (mat (scale k g)) = -k + top (mat g) := by
  rw [scale, mat_gl, top_smul (zpow_ne_zero _ unif_ne) (det_ne g), ex_zpow, ex_unif]; ring

theorem dex_scale (k : ℤ) (g : G2 K) : dex (scale k g) = -2 * k + dex g := by
  have hc : unif K ^ k ≠ 0 := zpow_ne_zero _ unif_ne
  rw [dex, scale, mat_gl, Matrix.det_smul, Fintype.card_fin, ex_mul (pow_ne_zero _ hc) (det_ne g),
    ex_pow, ex_zpow, ex_unif, dex]
  push_cast; ring

theorem len_inv_mul_scale (k : ℤ) (g : G2 K) : len (g⁻¹ * scale k g) = 0 := by
  have hc : unif K ^ k ≠ 0 := zpow_ne_zero _ unif_ne
  have hm : mat (g⁻¹ * scale k g) = unif K ^ k • (1 : M2 K) := by
    rw [mat_mul, scale, mat_gl, Matrix.mul_smul, ← mat_mul, inv_mul_cancel, mat_one]
  have h1 : top (1 : M2 K) = 0 := by
    have := dex_le (1 : G2 K)
    have := (mbd_iff (det_ne (1 : G2 K))).1 mbd_one
    rw [dex_one] at *; simp only [mat_one] at *; omega
  have h2 := len_eq (g⁻¹ * scale k g)
  rw [dex_mul, dex_inv, dex_scale, hm, top_smul hc (by simp), h1, ex_zpow, ex_unif] at h2
  omega

theorem prim_scale (g : G2 K) : Prim (scale (top (mat g)) g) := by
  rw [Prim, top_scale]; ring

/-- `N_l⁻¹ g` is integral exactly when the image of `g` modulo `ϖ` lies in `l`. -/
theorem inv_nb_mul_iff {g : G2 K} (hg : MBd 0 (mat g)) (l : Line K) :
    MBd 0 (mat ((nb l)⁻¹ * g)) ↔ Into (red (mat g)) l := by
  have ha : MBd 0 (adj (nbM l)) := mbd_adj.2 (mbd_nbM l)
  rw [mat_mul, mat_inv, mat_nb, det_nbM, Matrix.smul_mul, ← adj_nbR_mul_eq_zero, ← red_nbM,
    ← red_adj (mbd_nbM l), ← red_mul ha hg, red_eq_zero (ha.mul hg)]
  have := mbd_smul (inv_ne_zero (unif_ne (K := K))) (k := -1) (A := adj (nbM l) * mat g)
  rwa [ex_inv, ex_unif] at this

theorem mul_nb_small_iff {g : G2 K} (hg : MBd 0 (mat g)) (l : Line K) :
    MBd (-1) (mat (g * nb l)) ↔ Kills (red (mat g)) l := by
  rw [mat_mul, mat_nb, ← red_eq_zero ((hg.mul (mbd_nbM l) : MBd 0 _)), red_mul hg (mbd_nbM l),
    red_nbM, mul_nbR_eq_zero]

/-- Every primitive `g` of length one lies in the class of some `nb l`. -/
theorem exists_nb_of_len_one {g : G2 K} (hg : Prim g) (h1 : len g = 1) :
    ∃ l, len ((nb l)⁻¹ * g) = 0 := by
  obtain ⟨l, hl⟩ := exists_into (hg.red_det (by omega))
  refine ⟨l, len_eq_zero_of ((inv_nb_mul_iff hg.mbd l).2 hl) ?_⟩
  have := hg.len_eq
  rw [dex_mul, dex_inv, dex_nb]; omega

theorem nb_injective {l m : Line K} (h : len ((nb l)⁻¹ * nb m) = 0) : l = m := by
  have key : ∀ l, len ((nb l)⁻¹ * nb m) = 0 → Into (red (nbM m)) l := by
    intro l hl
    refine (inv_nb_mul_iff (g := nb m) (mbd_nbM m) l).1 ?_
    have h1 := len_eq ((nb l)⁻¹ * nb m)
    rw [hl, dex_mul, dex_inv, dex_nb, dex_nb] at h1
    exact (mbd_iff (det_ne _)).2 (by omega)
  exact into_unique (prim_nb m).red_ne (key l h) (key m (by rw [inv_mul_cancel, len_one]))

theorem len_mul_nb {g : G2 K} (hg : Prim g) (l : Line K) :
    (Kills (red (mat g)) l → len (g * nb l) + 1 = len g) ∧
      (¬ Kills (red (mat g)) l → len (g * nb l) = len g + 1) := by
  have h1 := hg.len_eq
  have h2 := len_eq (g * nb l)
  rw [dex_mul, dex_nb] at h2
  have hi : MBd 0 (mat (g * nb l)) := hg.mbd.mul (mbd_nbM l)
  have h3 := len_mul_le (g * nb l) (nb l)⁻¹
  rw [mul_inv_cancel_right, len_inv, len_nb] at h3
  rw [← mul_nb_small_iff hg.mbd, mbd_iff (det_ne _)]
  rw [mbd_iff (det_ne _)] at hi
  constructor <;> intro <;> omega

end

end KernelCore.Trees
