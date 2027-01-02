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

public import ThinPart.GapTheory.QMx

@[expose] public section

set_option linter.all false

/-!
# The supply of labels in a split quaternion algebra
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset Matrix GapTheory.QF
open GapTheory.QF.Algebra (Q sc coord)
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

theorem det_cols_ne (z : Fin 4 → Q K a b)
    (h : ∀ t : Fin 4 → K, ∑ j, t j • z j = 0 → t = 0) :
    (Matrix.of fun j => coord (z j)).det ≠ 0 := by
  rw [← det_transpose, Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨t, ht, e⟩
  refine ht (h t (coord_inj (funext fun i => ?_)))
  have e' : ∑ j, coord (z j) i * t j = 0 := congrFun e i
  rw [QF.Algebra.coord_zero]
  refine Eq.trans ?_ e'
  simp only [Fin.sum_univ_four, QF.Algebra.coord_add, QF.Algebra.coord_smul]
  ring

theorem Mx.oq_congr {E : Mx a b} {p q r s p' q' r' s' : K}
    (h : OQ (E.el p q r s)) (h1 : p = p' := by ring) (h2 : q = q' := by ring)
    (h3 : r = r' := by ring) (h4 : s = s' := by ring) : OQ (E.el p' q' r' s') := by
  subst_vars; exact h

theorem Mx.el_eq {E : Mx a b} {p q r s p' q' r' s' : K}
    (h : p = p' ∧ q = q' ∧ r = r' ∧ s = s') : E.el p q r s = E.el p' q' r' s' := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

/-- Data for the split supply. -/
structure SD (a b : K) where
  E : Mx a b
  ha : a ≠ 0
  hb : b ≠ 0
  ia : IsIntegral ℤ a
  ib : IsIntegral ℤ b
  good : OQ (E.el (mu a b) 0 0 0)
  c : K
  c0 : c ≠ 0
  c00 : OQ (E.el c 0 0 0)
  c01 : OQ (E.el 0 c 0 0)
  c10 : OQ (E.el 0 0 c 0)
  c11 : OQ (E.el 0 0 0 c)

theorem nonempty_sd (ha : a ≠ 0) (hb : b ≠ 0) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b)
    (h : QF.Algebra.Splits a b) : Nonempty (SD a b) := by
  obtain ⟨E, hE⟩ := exists_mx ha hb ia ib h
  let u : Fin 4 → Q K a b := ![E.el 1 0 0 0, E.el 0 1 0 0, E.el 0 0 1 0, E.el 0 0 0 1]
  obtain ⟨n, hn, hd⟩ := exists_denF fun p : Fin 4 × Fin 4 => coord (u p.1) p.2
  have hu : ∀ i, OQ ((n : K) • u i) := fun i j => by
    rw [QF.Algebra.coord_smul]; exact hd (i, j)
  refine ⟨⟨E, ha, hb, ia, ib, hE, n, Nat.cast_ne_zero.2 hn.ne', ?_, ?_, ?_, ?_⟩⟩
  · simpa [u, Mx.el_smul] using hu 0
  · simpa [u, Mx.el_smul] using hu 1
  · simpa [u, Mx.el_smul] using hu 2
  · simpa [u, Mx.el_smul] using hu 3

theorem ar_red {u c g C t κ q : ℝ} (hu : 0 ≤ u) (hg : g = u * c + 1) (ht : 0 < t)
    (hC : 0 ≤ C) (hκ : g * C = κ * t) (hq : q ≤ c * C) : u * q / t ≤ κ := by
  rw [div_le_iff₀ ht, ← hκ]
  calc u * q ≤ u * (c * C) := mul_le_mul_of_nonneg_left hq hu
    _ = (g - 1) * C := by rw [hg]; ring
    _ ≤ g * C := mul_le_mul_of_nonneg_right (by linarith) hC

theorem ar_eta {P Q n X Y E R : ℝ} (hP : 0 ≤ P) (hn : n ≤ Q * X) (hY : 0 ≤ Y) (hX : 0 ≤ X)
    (hM : P * Q ≤ E * Y) (hR : R = E * Y * X) : P * n ≤ R := by
  rw [hR]
  calc P * n ≤ P * (Q * X) := mul_le_mul_of_nonneg_left hn hP
    _ = P * Q * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM hX

namespace SD

variable (D : SD a b)
include D

theorem mu0 : mu a b ≠ 0 := mu_ne D.ha D.hb
theorem mui : IsIntegral ℤ (mu a b) := mu_int D.ia D.ib

theorem int_of {q : K} (h : OQ (D.E.el 0 q 0 0)) : IsIntegral ℤ (D.c * q) := by
  have := (h.mul D.ia D.ib D.c10).trd
  rw [Mx.el_mul, Mx.trd_el] at this
  simpa [mul_comm] using this

/-- The ideal of admissible off-diagonal entries. -/
def I : Ideal (𝓞 K) where
  carrier := {r | OQ (D.E.el 0 ((r : K) / D.c) 0 0)}
  add_mem' {r s} hr hs := by
    have := OQ.add hr hs
    rw [Mx.el_add] at this
    simpa [add_div] using this
  zero_mem' := by
    have := D.c01.smul (isIntegral_zero : IsIntegral ℤ (0 : K))
    rw [Mx.el_smul] at this
    simpa using this
  smul_mem' t r hr := by
    have := OQ.smul (c := (t : K)) t.2 hr
    rw [Mx.el_smul] at this
    simpa [mul_div_assoc] using this

theorem inI_iff {r : K} : InI D.I r ↔ OQ (D.E.el 0 (r / D.c) 0 0) := by
  refine ⟨fun ⟨r, hr, e⟩ => e ▸ hr, fun h => ?_⟩
  have := D.int_of h
  rw [mul_div_cancel₀ _ D.c0] at this
  exact ⟨⟨r, this⟩, h, rfl⟩

theorem inI_sq : InI D.I (D.c * D.c) := by
  rw [inI_iff, mul_div_cancel_left₀ _ D.c0]; exact D.c01

theorem I_ne : D.I ≠ ⊥ := fun e => by
  obtain ⟨r, hr, h⟩ := D.inI_sq
  rw [e, Ideal.mem_bot] at hr
  subst hr
  exact mul_ne_zero D.c0 D.c0 (by simpa using h.symm)

/-- The label. -/
def lab (ν r : K) : Q K a b := D.E.el (mu a b) (r / D.c) 0 (mu a b * ν)

theorem nrd_lab (ν r : K) : nrd (D.lab ν r) = mu a b ^ 2 * ν := by
  rw [lab, Mx.nrd_el]; ring

theorem oq_lab {ν r : K} (hν : IsIntegral ℤ ν) (hr : InI D.I r) : OQ (D.lab ν r) := by
  have h1 := (oq_one.smul D.mui).sub D.good
  rw [← D.E.el_one, Mx.el_smul, Mx.el_sub] at h1
  have h2 := (D.good.add (D.inI_iff.1 hr)).add (h1.smul hν)
  rw [Mx.el_smul, Mx.el_add, Mx.el_add] at h2
  exact Mx.oq_congr h2

theorem sep_lab {ν r r' : K} (hν : ν ≠ 0) {g : Q K a b} (hg : OQ g)
    (e : D.lab ν r' = g * D.lab ν r) : InI D.I ((r' - r) / ν) := by
  have hμ := D.mu0
  have hc := D.c0
  have hn : nrd (D.lab ν r) ≠ 0 := by rw [nrd_lab]; exact mul_ne_zero (pow_ne_zero _ hμ) hν
  have e2 : D.lab ν r' = D.E.el 1 ((r' - r) / (D.c * (mu a b * ν))) 0 1 * D.lab ν r := by
    rw [lab, lab, Mx.el_mul]
    exact Mx.el_eq ⟨by ring, by field_simp; ring, by ring, by ring⟩
  have e3 : g = D.E.el 1 ((r' - r) / (D.c * (mu a b * ν))) 0 1 := by
    have := congrArg (· * QF.Algebra.qinv (D.lab ν r)) (e.symm.trans e2)
    simpa only [mul_assoc, QF.Algebra.mul_qinv hn, mul_one] using this
  have h1 : OQ (D.E.el 1 0 0 1) := by rw [Mx.el_one]; exact oq_one
  rw [e3] at hg
  have h := (hg.sub h1).smul D.mui
  rw [Mx.el_sub, Mx.el_smul] at h
  exact D.inI_iff.2 (Mx.oq_congr h (h2 := by field_simp; ring))

/-! ### Reduction -/

/-- The lattice of columns. -/
def L2 (ν r : K) : Matrix (Fin 2) (Fin 2) K := !![mu a b * ν, -(r / D.c); 0, mu a b]

theorem L2_mulVec (ν r : K) (z : Fin 2 → K) :
    D.L2 ν r *ᵥ z = ![mu a b * ν * z 0 - r / D.c * z 1, mu a b * z 1] := by
  ext i; fin_cases i <;> simp [L2, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem L2_det (ν r : K) : (D.L2 ν r).det = mu a b ^ 2 * ν := by
  rw [L2, det_fin_two_of]; ring

/-- The two columns attached to a vector. -/
def col (k : Fin 2) (z : Fin 2 → K) : Q K a b :=
  if k = 0 then D.E.el (D.c * z 0) 0 (D.c * z 1) 0 else D.E.el 0 (D.c * z 0) 0 (D.c * z 1)

theorem oq_col (k : Fin 2) {z : Fin 2 → K} (hz : IntV z) : OQ (D.col k z) := by
  unfold col
  split_ifs
  · have := ((D.c00.smul (hz 0)).add (D.c10.smul (hz 1)))
    rw [Mx.el_smul, Mx.el_smul, Mx.el_add] at this
    exact Mx.oq_congr this
  · have := ((D.c01.smul (hz 0)).add (D.c11.smul (hz 1)))
    rw [Mx.el_smul, Mx.el_smul, Mx.el_add] at this
    exact Mx.oq_congr this

theorem star_lab_col (ν r : K) (k : Fin 2) (z : Fin 2 → K) :
    star (D.lab ν r) * D.col k z = D.col k (D.L2 ν r *ᵥ z) := by
  rw [lab, Mx.el_star, L2_mulVec]
  unfold col
  split_ifs <;> rw [Mx.el_mul] <;> exact Mx.el_eq ⟨by try simp; try ring, by try simp; try ring, by try simp; try ring, by try simp; try ring⟩

/-- A bound for the size of columns. -/
def cb : ℝ := hs D.c * (qs (D.E.el 1 0 0 0) + qs (D.E.el 0 1 0 0) + qs (D.E.el 0 0 1 0) +
  qs (D.E.el 0 0 0 1))

theorem cb_nonneg : 0 ≤ D.cb := by
  have := hs_nonneg D.c; have := qs_nonneg (D.E.el 1 0 0 0); have := qs_nonneg (D.E.el 0 1 0 0)
  have := qs_nonneg (D.E.el 0 0 1 0); have := qs_nonneg (D.E.el 0 0 0 1)
  unfold cb; positivity

theorem qs_two_le {p q : K} {C : ℝ} (hp : hs p ≤ C) (hq : hs q ≤ C) (x y : Q K a b)
    (hxy : hs D.c * (qs x + qs y) ≤ D.cb) :
    qs ((D.c * p) • x + (D.c * q) • y) ≤ D.cb * C := by
  have h0 := hs_nonneg D.c
  have hC : 0 ≤ C := (hs_nonneg _).trans hp
  have h1 : hs (D.c * p) ≤ hs D.c * C := (hs_mul_le _ _).trans (by gcongr)
  have h2 : hs (D.c * q) ≤ hs D.c * C := (hs_mul_le _ _).trans (by gcongr)
  refine (qs_add_le _ _).trans ((add_le_add ((qs_smul_le _ _).trans
    (mul_le_mul_of_nonneg_right h1 (qs_nonneg _))) ((qs_smul_le _ _).trans
    (mul_le_mul_of_nonneg_right h2 (qs_nonneg _)))).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hxy hC)
  ring

theorem qs_col_le (k : Fin 2) {z : Fin 2 → K} {C : ℝ} (hz : sz z ≤ C) : qs (D.col k z) ≤ D.cb * C := by
  have h0 := (hs_le_sz z 0).trans hz
  have h1 := (hs_le_sz z 1).trans hz
  have := hs_nonneg D.c; have := qs_nonneg (D.E.el 1 0 0 0); have := qs_nonneg (D.E.el 0 1 0 0)
  have := qs_nonneg (D.E.el 0 0 1 0); have := qs_nonneg (D.E.el 0 0 0 1)
  unfold col
  split_ifs
  · refine le_trans (le_of_eq (congrArg qs ?_)) (D.qs_two_le h0 h1 (D.E.el 1 0 0 0)
      (D.E.el 0 0 1 0) (mul_le_mul_of_nonneg_left (by linarith) (hs_nonneg _)))
    rw [Mx.el_smul, Mx.el_smul, Mx.el_add]; exact Mx.el_eq ⟨by ring, by ring, by ring, by ring⟩
  · refine le_trans (le_of_eq (congrArg qs ?_)) (D.qs_two_le h0 h1 (D.E.el 0 1 0 0)
      (D.E.el 0 0 0 1) (mul_le_mul_of_nonneg_left (by linarith) (hs_nonneg _)))
    rw [Mx.el_smul, Mx.el_smul, Mx.el_add]; exact Mx.el_eq ⟨by ring, by ring, by ring, by ring⟩

theorem col_ind {Z : Matrix (Fin 2) (Fin 2) K} (hZ : Z.det ≠ 0) :
    (Matrix.of fun j => coord ((![D.col 0 (Zᵀ 0), D.col 0 (Zᵀ 1), D.col 1 (Zᵀ 0),
      D.col 1 (Zᵀ 1)] : Fin 4 → Q K a b) j)).det ≠ 0 := by
  refine det_cols_ne _ fun t ht => ?_
  have key : ∀ t0 t1 : K, Z 0 0 * t0 + Z 0 1 * t1 = 0 → Z 1 0 * t0 + Z 1 1 * t1 = 0 →
      t0 = 0 ∧ t1 = 0 := fun t0 t1 e0 e1 => by
    have : Z *ᵥ ![t0, t1] = 0 := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> assumption
    have := eq_zero_of_mulVec_eq_zero hZ this
    exact ⟨congrFun this 0, congrFun this 1⟩
  have z0 : (0 : Q K a b) = D.E.el 0 0 0 0 := by
    have := D.E.el_smul 0 1 0 0 0
    rw [zero_smul] at this; rw [this]; exact Mx.el_eq ⟨by try simp; try ring, by try simp; try ring, by try simp; try ring, by try simp; try ring⟩
  simp [Fin.sum_univ_four, col, Mx.el_smul, Mx.el_add] at ht
  rw [z0] at ht
  obtain ⟨e1, e2, e3, e4⟩ := D.E.el_inj ht
  have hc := D.c0
  obtain ⟨f0, f1⟩ := key (t 0) (t 1)
    (mul_left_cancel₀ hc (by linear_combination e1)) (mul_left_cancel₀ hc (by linear_combination e3))
  obtain ⟨f2, f3⟩ := key (t 2) (t 3)
    (mul_left_cancel₀ hc (by linear_combination e2)) (mul_left_cancel₀ hc (by linear_combination e4))
  ext i; fin_cases i <;> assumption

/-- The constant relating the size of columns to the gauge. -/
def gb (l : K) : ℝ := 4 * msz (gm a b 1) * (2 * hs (l ^ 3)⁻¹) * D.cb + 1

theorem gb_pos (l : K) : 0 < D.gb l := by
  have := msz_nonneg (gm a b 1); have := hs_nonneg (l ^ 3)⁻¹; have := D.cb_nonneg
  unfold gb; positivity

theorem red_lab {l ν r : K} (hl : l ≠ 0) {T : ℕ} (hT : 0 < T)
    (hν : Shell l T (mu a b ^ 2 * ν)) {Z : Matrix (Fin 2) (Fin 2) K} (hZi : IntM Z)
    (hZ : Z.det ≠ 0) (hZs : ∀ j, sz ((D.L2 ν r * Z)ᵀ j) ≤ kap K / D.gb l * (T : ℝ) ^ 2) :
    Red (qlat l (D.lab ν r)) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have g0 := D.gb_pos l
  have k0 := kap_pos (K := K)
  have key : ∀ k j, sz (gv (l * nrd (D.lab ν r)) (star (D.lab ν r) * D.col k (Zᵀ j))) ≤ kap K := by
    intro k j
    rw [star_lab_col, nrd_lab]
    have h1 := D.qs_col_le k (z := D.L2 ν r *ᵥ Zᵀ j) (hZs j)
    have m0 := msz_nonneg (gm a b 1)
    have := hs_nonneg (l ^ 3)⁻¹
    exact (hν.sz_gv_le hl hT _).trans (ar_red (g := D.gb l) (by positivity) rfl (by positivity)
      (by positivity) (by rw [← mul_assoc, mul_div_cancel₀ _ g0.ne']) h1)
  have hi : ∀ j, IntV (Zᵀ j) := fun j i => hZi i j
  refine red_of ![D.col 0 (Zᵀ 0), D.col 0 (Zᵀ 1), D.col 1 (Zᵀ 0), D.col 1 (Zᵀ 1)] ?_
    (D.col_ind hZ) ?_
  · intro j
    fin_cases j
    exacts [D.oq_col 0 (hi 0), D.oq_col 0 (hi 1), D.oq_col 1 (hi 0), D.oq_col 1 (hi 1)]
  · intro j
    fin_cases j
    exacts [key 0 0, key 0 1, key 1 0, key 1 1]

/-- A threshold for the shortest vector. -/
theorem exists_eta {l : K} (hl : l ≠ 0) : ∃ η : ℝ, 0 < η ∧ ∀ (T : ℕ) (ν r : K), 0 < T →
    Shell l T (mu a b ^ 2 * ν) → (∀ z, IntV z → z ≠ 0 → η ≤ sz (D.L2 ν r *ᵥ z)) →
    Red (qlat l (D.lab ν r)) := by
  have g0 := D.gb_pos l
  have k0 := kap_pos (K := K)
  have c0 := cnt_pos (K := K) (κ := Fin 2) one_pos
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = kap K / D.gb l := ⟨_, rfl⟩
  have γ0 : 0 < γ := by rw [hγ]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((2 : ℝ) ^ finrank ℚ K) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q', hQ⟩ : ∃ Q' : ℝ, Q' = 2 ^ finrank ℚ K * nrm l ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = γ ^ finrank ℚ K * cnt K (Fin 2) 1 := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have Q0 : 0 ≤ Q' := by rw [hQ]; positivity
  have Y0 : 0 < Y := by rw [hY]; positivity
  obtain ⟨M, hM'⟩ : ∃ M : ℝ, M = P * Q' / Y := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM']; positivity
  have hM : P * Q' ≤ (M + 1) ^ finrank ℚ K * Y := by
    rw [← div_le_iff₀ Y0, ← hM']
    exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith) finrank_pos.ne')
  refine ⟨M + 1, by positivity, fun T ν r hT hν hmin => ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hn : nrm (mu a b ^ 2 * ν) ≤ Q' * scX K T := (hν.nrm_le' hl).trans (le_of_eq (by rw [hQ]; ring))
  obtain ⟨Z, h1, h2, h3⟩ := exists_short_basis (L := D.L2 ν r) (C := γ * (T : ℝ) ^ 2)
    (by rw [L2_det]; exact hν.ne hT) (by positivity) (by positivity) hmin (by
      rw [L2_det, Fintype.card_fin, ← hP]
      exact ar_eta P0 hn Y0.le (scX_nonneg T) hM (by rw [hY, scX, mul_pow]; ring))
  rw [hγ] at h3
  exact D.red_lab hl hT hν h1 h2 h3

/-! ### Few bad residues -/

theorem exists_bad_le {l : K} (hl : l ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ (B : ℝ) (T₀ : ℕ), 0 ≤ B ∧ ∀ (T : ℕ) (ν : K), T₀ ≤ T → 0 < T → IsIntegral ℤ ν →
      Shell (l / mu a b) T ν → ∀ R : Finset K, (∀ r ∈ R, InI D.I r) →
      (∀ r ∈ R, ∀ r' ∈ R, InI D.I ((r - r') / ν) → r = r') →
      (∀ r ∈ R, ∃ z, IntV z ∧ z ≠ 0 ∧ sz (D.L2 ν r *ᵥ z) < η) → (R.card : ℝ) ≤ B := by
  have hμ := D.mu0
  have hc := D.c0
  obtain ⟨C1, C10, hC1⟩ := exists_card_le_of_den (one_ne_zero (α := K)) (hs (mu a b)⁻¹ * η)
  obtain ⟨C2, C20, hC2⟩ := exists_card_le_of_den hc η
  set ι := D.c * D.c
  have ι0 : ι ≠ 0 := mul_ne_zero hc hc
  have nι := nrm_pos ι0
  set S1 := (hs (mu a b)⁻¹ * η) ^ finrank ℚ K
  have := hs_nonneg (mu a b)⁻¹
  have S10 : 0 ≤ S1 := by positivity
  have hl' : l / mu a b ≠ 0 := div_ne_zero hl hμ
  have nμ := nrm_pos hμ
  have hci : IsIntegral ℤ D.c := IsIntegral.of_pow two_pos (by rw [sq]; exact D.inI_sq.int)
  obtain ⟨T₀, hT₀⟩ := exists_nrm_ge hl' ((η ^ finrank ℚ K + 1) / nrm (mu a b))
  refine ⟨C1 * (C2 * (S1 * nrm ι)), T₀, by positivity, fun T ν hT0 hT hνi hν R hR hsep hbad => ?_⟩
  have hν0 : ν ≠ 0 := hν.ne hT
  choose! z hz hz0 hzs using hbad
  let A : K → K := fun r => mu a b * ν * z r 0 - r / D.c * z r 1
  have hA : ∀ r ∈ R, hs (A r) ≤ η := fun r hr => by
    have := (hs_le_sz _ 0).trans (hzs r hr).le
    rwa [L2_mulVec] at this
  have hs1 : ∀ r ∈ R, hs (z r 1) ≤ hs (mu a b)⁻¹ * η := fun r hr => by
    have := (hs_le_sz _ 1).trans (hzs r hr).le
    rw [L2_mulVec] at this
    rw [← inv_mul_cancel_left₀ hμ (z r 1)]
    exact (hs_mul_le _ _).trans (mul_le_mul_of_nonneg_left this (hs_nonneg _))
  have hbig : η ^ finrank ℚ K < nrm (mu a b * ν) := by
    have := (div_le_iff₀ nμ).1 (hT₀ T ν hT0 hT hν)
    rw [nrm_mul]; linarith
  have hne : ∀ r ∈ R, z r 1 ≠ 0 := fun r hr e => by
    have hp : z r 0 ≠ 0 := fun e0 => hz0 r hr (by ext i; fin_cases i <;> assumption)
    have h1 : nrm (A r) ≤ η ^ finrank ℚ K :=
      (nrm_le_hs _).trans (pow_le_pow_left₀ (hs_nonneg _) (hA r hr) _)
    simp only [A, e, mul_zero, sub_zero] at h1
    rw [nrm_mul] at h1
    exact hbig.not_ge ((le_mul_of_one_le_right (nrm_nonneg _) (one_le_nrm (hz r hr 0) hp)).trans h1)
  have hAi : ∀ r ∈ R, IsIntegral ℤ (D.c * A r) := fun r hr => by
    rw [show D.c * A r = D.c * (mu a b * ν * z r 0) - r * z r 1 by simp only [A]; field_simp]
    exact (hci.mul ((D.mui.mul hνi).mul (hz r hr 0))).sub
      ((hR r hr).int.mul (hz r hr 1))
  refine card_le_fibers R (fun r => z r 1) (D := C2 * (S1 * nrm ι)) (by positivity)
    (hC1 _ fun s hs => ?_) fun s hs => ?_
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 hs
    exact ⟨by rw [one_mul]; exact hz r hr 1, hs1 r hr⟩
  refine card_le_fibers _ A (by positivity) (hC2 _ fun w hw => ?_) fun w hw => ?_
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 hw
    exact ⟨hAi r (mem_filter.1 hr).1, hA r (mem_filter.1 hr).1⟩
  obtain ⟨r₀, hr₀, hw0⟩ := mem_image.1 hw
  have mem : ∀ r ∈ (R.filter fun r => z r 1 = s).filter fun r => A r = w,
      r ∈ R ∧ z r 1 = s ∧ A r = w := fun r hr => by
    obtain ⟨hr, e2⟩ := mem_filter.1 hr
    exact ⟨(mem_filter.1 hr).1, (mem_filter.1 hr).2, e2⟩
  obtain ⟨m0, es0, eA0⟩ := mem r₀ (mem_filter.2 ⟨hr₀, hw0⟩)
  have hs0 : s ≠ 0 := es0 ▸ hne r₀ m0
  have hsi : IsIntegral ℤ s := es0 ▸ hz r₀ m0 1
  have rel : ∀ r ∈ (R.filter fun r => z r 1 = s).filter fun r => A r = w,
      (r - r₀) * s = D.c * (mu a b * ν * (z r 0 - z r₀ 0)) := fun r hr => by
    obtain ⟨-, es, eA⟩ := mem r hr
    have := eA.trans eA0.symm
    simp only [A, es, es0] at this
    field_simp at this
    linear_combination -this
  have := card_le_of_res (κ := Unit) (hsi.mul D.inI_sq.int) (mul_ne_zero hs0 ι0)
    ((R.filter fun r => z r 1 = s).filter fun r => A r = w) (fun r _ => z r 0)
    (fun r hr _ => hz r (mem r hr).1 0) fun r hr r' hr' hd => by
      refine hsep r (mem r hr).1 r' (mem r' hr').1 ?_
      have h1 := rel r hr
      have h2 := rel r' hr'
      have e : (r - r') / ν = mu a b * D.c * ((s * ι)⁻¹ * (z r 0 - z r' 0)) * ι := by
        rw [show (r - r') / ν = ((r - r₀) * s - (r' - r₀) * s) / (s * ν) by field_simp; ring,
          h1, h2]
        field_simp
        ring
      rw [e]
      exact D.inI_sq.mul ((D.mui.mul hci).mul (hd ()))
  rw [Fintype.card_unit, pow_one, nrm_mul] at this
  refine this.trans (mul_le_mul_of_nonneg_right ((nrm_le_hs s).trans
    (pow_le_pow_left₀ (hs_nonneg _) (es0 ▸ hs1 r₀ m0) _)) nι.le)

include D in
theorem supply {l : K} (hl : l ≠ 0) : Supply a b l (supE l (mu a b) 1 2) := by
  obtain ⟨η, hη, hred⟩ := D.exists_eta hl
  obtain ⟨B, T₀, hB, hbad⟩ := D.exists_bad_le hl hη
  have hl' : l / mu a b ≠ 0 := div_ne_zero hl D.mu0
  obtain ⟨T₁, hT₁⟩ := exists_nrm_ge hl' (2 * B)
  refine supply_of' hl D.mu0 (ν₀ := 0) (m := 1) isIntegral_zero isIntegral_one one_ne_zero
    (E := 2) (B := 0) two_pos le_rfl (max T₀ T₁) fun T hT hT0 F hF =>
      ⟨F, subset_rfl, by simp, fun ν hνF => ?_⟩
  obtain ⟨hνi, hν, -⟩ := hF ν hνF
  have hν0 := hν.ne hT0
  obtain ⟨R, hRc, hR, hsep⟩ := exists_res D.I_ne hνi hν0
  let good : K → Prop := fun r => ∀ z, IntV z ∧ z ≠ 0 → η ≤ sz (D.L2 ν r *ᵥ z)
  have hb := hbad T ν (le_of_max_le_left hT) hT0 hνi hν (R.filter fun r => ¬ good r)
    (fun r hr => hR r (mem_filter.1 hr).1)
    (fun r hr r' hr' => hsep r (mem_filter.1 hr).1 r' (mem_filter.1 hr').1) fun r hr => by
      have := (mem_filter.1 hr).2
      simp only [good, not_forall, not_le] at this
      obtain ⟨z, ⟨h1, h2⟩, h3⟩ := this
      exact ⟨z, h1, h2, h3⟩
  have hinj : Function.Injective (D.lab ν) := fun r r' e =>
    (div_left_inj' D.c0).1 (D.E.el_inj e).2.1
  refine ⟨(R.filter good).image (D.lab ν), ?_, fun x hx => ?_, fun x hx y hy g hg _ e => ?_⟩
  · rw [card_image_of_injective _ hinj]
    have hsum : ((R.filter good).card : ℝ) + (R.filter fun r => ¬ good r).card = R.card := by
      exact_mod_cast card_filter_add_card_filter_not good
    have h3 := hT₁ T ν (le_of_max_le_right hT) hT0 hν
    linarith
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 hx
    obtain ⟨hr, hgood⟩ := mem_filter.1 hr
    exact ⟨⟨D.oq_lab hνi (hR r hr), by rw [nrd_lab]; exact hν.scale D.mu0,
      hred T ν r hT0 (hν.scale D.mu0) fun z h1 h2 => hgood z ⟨h1, h2⟩⟩, D.nrd_lab ν r⟩
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 hx
    obtain ⟨r', hr', rfl⟩ := mem_image.1 hy
    rw [hsep r' (mem_filter.1 hr').1 r (mem_filter.1 hr).1 (D.sep_lab hν0 hg e)]

include D in
theorem exists_supply {l : K} (hl : l ≠ 0) : ∃ E, Supply a b l E := ⟨_, D.supply hl⟩

end SD

/-- **The supply in the split case**, with an explicit loss. -/
theorem supply_split' (ha : a ≠ 0) (hb : b ≠ 0) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b)
    (h : QF.Algebra.Splits a b) {l : K} (hl : l ≠ 0) : Supply a b l (supE l (mu a b) 1 2) :=
  (nonempty_sd ha hb ia ib h).elim fun D => D.supply hl

/-- **The supply in the split case.** -/
theorem supply_split (ha : a ≠ 0) (hb : b ≠ 0) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b)
    (h : QF.Algebra.Splits a b) {l : K} (hl : l ≠ 0) : ∃ E, Supply a b l E :=
  (nonempty_sd ha hb ia ib h).elim fun D => D.exists_supply hl

end

end GapTheory
