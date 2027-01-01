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
public import DegreeSixKernel.CountCover.Sg.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Reduction of majorants of the standard forms into dyadic cells -/

set_option linter.all false

namespace CountCover.Sg

open Matrix

noncomputable section
/-- `W` is a majorant of the form `A`. -/
def Maj (A : Mat3 ℤ) (W : SL) : Prop := ∃ ε, Sg ε ∧ zm A = pb (mat W) (diagonal ε)

theorem Maj.mul {A : Mat3 ℤ} {W : SL} (h : Maj A W) (E : GZ) :
    Maj (pb (mat E) A) (W * zr E) := by
  obtain ⟨ε, hε, e⟩ := h
  exact ⟨ε, hε, by rw [zm_pb, e, pb_pb]; rfl⟩

theorem cs3 {a b c x y z u v w : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    (a * x * u + b * y * v + c * z * w) ^ 2 ≤ (x * x + y * y + z * z) * (u * u + v * v + w * w) := by
  have f : ∀ {a x u : ℝ}, |a| ≤ 1 → |a * x * u| ≤ |x| * |u| := fun {a x u} h => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) h) (abs_nonneg _)
  have h1 := abs_sum3 (f (x := x) (u := u) ha) (f (x := y) (u := v) hb) (f (x := z) (u := w) hc)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  refine h2.trans ?_
  simp only [← sq, ← sq_abs x, ← sq_abs y, ← sq_abs z, ← sq_abs u, ← sq_abs v, ← sq_abs w]
  nlinarith [sq_nonneg (|x| * |v| - |y| * |u|), sq_nonneg (|x| * |w| - |z| * |u|),
    sq_nonneg (|y| * |w| - |z| * |v|)]

theorem Maj.cs {A : Mat3 ℤ} {W : SL} (h : Maj A W) (i j : Fin 3) :
    (A i j : ℝ) ^ 2 ≤ gm W i i * gm W j j := by
  obtain ⟨ε, hε, e⟩ := h
  have := congrFun (congrFun e i) j
  rw [zm_apply, pb_diag] at this
  rw [this, gm_apply, gm_apply]
  exact cs3 (hε.abs 0) (hε.abs 1) (hε.abs 2)

theorem Maj.le {A : Mat3 ℤ} {W : SL} (h : Maj A W) {c : ℝ} (hc : 0 ≤ c)
    (hW : ∀ j, gm W j j ≤ c) : Bnd c (zm A) := fun i j => by
  rw [zm_apply]
  exact abs_le_of_sq_le_sq ((h.cs i j).trans (by
    rw [sq]; exact mul_le_mul (hW i) (hW j) (gm_diag_nonneg _ _) hc)) hc

/-! ### The definite case -/

theorem bnd_of_maj_one {W : SL} (h : Maj 1 W) : Bnd 1 (mat W) := by
  obtain ⟨ε, hε, e⟩ := h
  rw [zm_one, pb] at e
  have e1 : mat W * ((mat W)ᵀ * diagonal ε) = 1 := mul_eq_one_comm.1 e.symm
  have e2 : diagonal ε * diagonal ε = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    rcases hε i with f | f <;> simp [f]
  have e3 : mat W * (mat W)ᵀ = diagonal ε := by
    rw [← Matrix.mul_one (mat W * (mat W)ᵀ), ← e2, ← Matrix.mul_assoc,
      Matrix.mul_assoc (mat W), e1, Matrix.one_mul]
  have g : gm (tr W) = diagonal ε := by rw [gm, mat_tr, transpose_transpose, e3]
  intro i j
  have := sq_le_gm (tr W) j i
  rw [g, diagonal_apply_eq] at this
  exact abs_le_of_sq_le_sq (this.trans (by rw [one_pow]; exact (le_abs_self _).trans (hε.abs i)))
    zero_le_one

/-! ### Estimates for reduced Gram matrices -/

theorem gram_est {g0 d g11 g22 x y n : ℝ} (p0 : 0 < g0) (p1 : 0 < d)
    (hx : 4 * x ^ 2 ≤ g0 ^ 2) (hy : 4 * y ^ 2 ≤ g0 ^ 2) (hn : 4 * n ^ 2 ≤ d ^ 2)
    (hd : d = g0 * g11 - x ^ 2) (hdet : g0 * (d * (g0 * g22 - y ^ 2) - n ^ 2) = g0 ^ 2) :
    d ≤ g0 * g11 ∧ g0 * g11 ≤ d + g0 ^ 2 / 4 ∧ g0 ≤ d * (g0 * g22) ∧
      d * (g0 * g22) ≤ g0 + d ^ 2 / 4 + d * g0 ^ 2 / 4 := by
  have e : d * (g0 * g22 - y ^ 2) - n ^ 2 = g0 :=
    mul_left_cancel₀ p0.ne' (by rw [hdet]; ring)
  have h1 := mul_le_mul_of_nonneg_left hy p1.le
  have h2 := mul_nonneg p1.le (sq_nonneg y)
  refine ⟨by nlinarith [sq_nonneg x], by linarith, by nlinarith [sq_nonneg n], by nlinarith⟩

theorem red_le_two {G : Mat3 ℝ} (h : Red G) : G 0 0 ≤ 2 ∧ dl G ≤ 2 := by
  obtain ⟨p0, p1, -, -, -, m1, m2⟩ := h
  set g0 := G 0 0; set d := dl G
  have a : d ^ 2 ≤ 4 / 3 * g0 := by linarith
  have b : g0 ^ 2 ≤ 4 / 3 * d := by linarith
  constructor
  · by_contra hc; push Not at hc
    have : (3 / 4 * g0 ^ 2) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) m1 2
    have : 8 ≤ g0 ^ 3 := by nlinarith
    nlinarith
  · by_contra hc; push Not at hc
    have : (3 / 4 * d ^ 2) ^ 2 ≤ g0 ^ 2 := pow_le_pow_left₀ (by positivity) m2 2
    have : 8 ≤ d ^ 3 := by nlinarith
    nlinarith

theorem thick_est {g0 d g11 g22 : ℝ} (h0 : 1 / 64 ≤ g0) (h0' : g0 ≤ 2) (hd' : d ≤ 2)
    (m1 : 3 / 4 * g0 ^ 2 ≤ d) (m2 : 3 / 4 * d ^ 2 ≤ g0) (a2 : g0 * g11 ≤ d + g0 ^ 2 / 4)
    (a4 : d * (g0 * g22) ≤ g0 + d ^ 2 / 4 + d * g0 ^ 2 / 4) : g11 ≤ 1000 ∧ g22 ≤ 100000 := by
  have p0 : 0 < g0 := by linarith
  have hd : 1 / 8192 ≤ d := by nlinarith
  have p1 : 0 < d := by linarith
  constructor
  · refine le_of_mul_le_mul_left (a := g0) ?_ p0
    nlinarith
  · have : d * (g0 * g22) ≤ 3 * g0 := by
      have : d * g0 ^ 2 ≤ 4 * g0 := by
        have := mul_le_mul hd' h0' p0.le (by norm_num)
        nlinarith
      nlinarith
    have : d * g22 ≤ 3 := le_of_mul_le_mul_left (a := g0) (by linarith) p0
    by_contra hc; push Not at hc
    nlinarith

theorem thin_est0 {g0 d g11 : ℝ} (p0 : 0 < g0) (h0 : g0 < 1 / 64) (p1 : 0 < d)
    (m2 : 3 / 4 * d ^ 2 ≤ g0) (a2 : g0 * g11 ≤ d + g0 ^ 2 / 4) : g0 * g11 < 1 := by
  have : d < 1 / 2 := by nlinarith
  nlinarith

theorem thin_est {g0 d g11 g22 : ℝ} (p0 : 0 < g0) (h0 : g0 < 1 / 64) (p1 : 0 < d)
    (m2 : 3 / 4 * d ^ 2 ≤ g0)
    (a1 : d ≤ g0 * g11) (a2 : g0 * g11 ≤ d + g0 ^ 2 / 4) (a3 : g0 ≤ d * (g0 * g22))
    (a4 : d * (g0 * g22) ≤ g0 + d ^ 2 / 4 + d * g0 ^ 2 / 4) (b1 : 1 ≤ g11)
    (b2 : 1 ≤ g0 * g22) : g11 ≤ 4 ∧ g0 * g22 ≤ 4 := by
  have c1 : g0 ≤ 2 * d := by
    have := mul_le_mul_of_nonneg_left b1 p0.le
    nlinarith
  have c0 : d * g0 ^ 2 ≤ d := by
    have : g0 ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have c2 : d ≤ 3 * g0 := by
    have := mul_le_mul_of_nonneg_left b2 p1.le
    linarith
  constructor
  · refine le_of_mul_le_mul_left (a := g0) ?_ p0
    nlinarith
  · refine le_of_mul_le_mul_left (a := d) ?_ p1
    linarith

theorem red_est {W : SL} (h : Red (gm W)) :
    dl (gm W) ≤ gm W 0 0 * gm W 1 1 ∧ gm W 0 0 * gm W 1 1 ≤ dl (gm W) + gm W 0 0 ^ 2 / 4 ∧
      gm W 0 0 ≤ dl (gm W) * (gm W 0 0 * gm W 2 2) ∧
      dl (gm W) * (gm W 0 0 * gm W 2 2) ≤
        gm W 0 0 + dl (gm W) ^ 2 / 4 + dl (gm W) * gm W 0 0 ^ 2 / 4 :=
  gram_est h.pos h.dpos (sq_le_of_half h.r01) (sq_le_of_half h.r02) (sq_le_of_half h.r12) rfl
    (det_gm_eq W)

theorem fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i; exacts [h0, h1, h2]

/-! ### Normalizing a form with isotropic first vector -/

/-- `diag(1, e, e)`. -/
def fl (e : ℤ) : GZ := if h : 1 * e * e = 1 then dg ![1, e, e] h else 1

theorem mat_fl {e : ℤ} (he : e = 1 ∨ e = -1) : mat (fl e) = diagonal ![1, e, e] := by
  rw [fl, dif_pos (by rcases he with rfl | rfl <;> rfl)]; rfl

theorem gm_fl (W : SL) {e : ℤ} (he : e = 1 ∨ e = -1) (j : Fin 3) :
    gm (W * zr (fl e)) j j = gm W j j := by
  have : mat (zr (fl e)) = diagonal ![1, (e : ℝ), e] := by
    rw [zr_eq, mat_fl he]; ext i j; simp only [zm_apply, diagonal_apply]
    split_ifs <;> fin_cases i <;> simp
  rw [gm_mul_diag this]
  rcases he with rfl | rfl <;> fin_cases j <;> simp

theorem int_zero {z : ℤ} (h : (z : ℝ) ^ 2 < 1) : z = 0 := by
  have : z ^ 2 < 1 := by exact_mod_cast h
  by_contra hz
  have := Int.one_le_abs hz
  rw [← sq_abs] at *
  nlinarith

theorem shape {A : Mat3 ℤ} (hs : Aᵀ = A) (hd : A.det = 1) (h0 : A 0 0 = 0) (h1 : A 0 1 = 0) :
    (A 0 2 = 1 ∨ A 0 2 = -1) ∧ A 1 1 = -1 := by
  rw [det_fin_three, symm_apply hs 0 1, symm_apply hs 0 2, h0, h1] at hd
  have : (A 0 2 * A 0 2) * (-A 1 1) = 1 := by linear_combination hd
  have k := Int.eq_one_or_neg_one_of_mul_eq_one this
  have k2 : A 0 2 * A 0 2 = 1 := by
    rcases k with k | k
    · exact k
    · nlinarith [mul_self_nonneg (A 0 2)]
  rw [k2] at this
  exact ⟨Int.eq_one_or_neg_one_of_mul_eq_one k2, by linarith⟩

/-- The form `[[0,0,e],[0,-1,f],[e,f,g]]`. -/
def tf (e f g : ℤ) : Mat3 ℤ := !![0, 0, e; 0, -1, f; e, f, g]

theorem eq_tf {A : Mat3 ℤ} (hs : Aᵀ = A) (h0 : A 0 0 = 0) (h1 : A 0 1 = 0) (h2 : A 1 1 = -1) :
    A = tf (A 0 2) (A 1 2) (A 2 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tf, h0, h1, h2, symm_apply hs 0 1, symm_apply hs 0 2,
    symm_apply hs 1 2]

theorem pb_fl_tf {e : ℤ} (he : e = 1 ∨ e = -1) (f g : ℤ) : pb (mat (fl e)) (tf e f g) = tf 1 f g := by
  rw [mat_fl he]; ext i j; rw [pb_apply]
  rcases he with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp [tf, Fin.sum_univ_three, diagonal_apply]

theorem pb_ut_tf (f g t c : ℤ) (h : 2 * c = t ^ 2 - 2 * f * t - g) :
    pb (mat (ut (t - f) t c)) (tf 1 f g) = J := by
  ext i j; rw [pb_apply]
  fin_cases i <;> fin_cases j <;> simp [tf, J, mat_ut, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem exists_par (f g : ℤ) : ∃ t c : ℤ, (t = 0 ∨ t = 1) ∧ 2 * c = t ^ 2 - 2 * f * t - g := by
  rcases Int.even_or_odd g with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨0, -m, Or.inl rfl, by rw [hm]; ring⟩
  · exact ⟨1, -f - m, Or.inr rfl, by rw [hm]; ring⟩

/-! ### Conjugating shears -/

theorem dk_conj (k : ℕ) (a b c : ℝ) :
    ut a b c * dk k = dk k * ut (a / 2 ^ k) (b / 2 ^ k) (c / (2 ^ k) ^ 2) := by
  apply sl_ext
  rw [mat_mul, mat_mul, mat_dk, mat_ut, mat_ut]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [sc] <;> field_simp

theorem bnd_ut {a b c R : ℝ} (hR : 1 ≤ R) (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R) :
    Bnd R (mat (ut a b c)) := by
  have h0 : 0 ≤ R := by linarith
  intro i j; rw [mat_ut]
  fin_cases i <;> fin_cases j <;> simp [hR, h0, ha, hb, hc]

theorem abs_div_le {a T S : ℝ} (hT : 0 < T) (h : |a| ≤ S * T) : |a / T| ≤ S := by
  rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]; exact h

theorem bnd_conj {V : SL} {k : ℕ} {a b c R S : ℝ} (hV : Bnd R (mat (V * dk k))) (hS : 1 ≤ S)
    (ha : |a| ≤ S * 2 ^ k) (hb : |b| ≤ S * 2 ^ k) (hc : |c| ≤ S * (2 ^ k) ^ 2) :
    Bnd (3 * (R * S)) (mat (V * ut a b c * dk k)) := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have e : V * ut a b c * dk k = V * dk k * ut (a / 2 ^ k) (b / 2 ^ k) (c / (2 ^ k) ^ 2) := by
    rw [mul_assoc V, dk_conj, ← mul_assoc V]
  rw [e]
  exact bnd_mul (M := mat (V * dk k)) hV
    (bnd_ut hS (abs_div_le p ha) (abs_div_le p hb) (abs_div_le (pow_pos p 2) hc))

theorem exists_k {g0 : ℝ} (p0 : 0 < g0) (h0 : g0 ≤ 1) :
    ∃ k : ℕ, 1 / 4 ≤ g0 * (2 ^ k) ^ 2 ∧ g0 * (2 ^ k) ^ 2 ≤ 1 := by
  obtain ⟨k, k1, k2⟩ := exists_nat_pow_near (x := 1 / g0) (y := 4)
    ((one_le_div p0).2 h0) (by norm_num)
  have e : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨k, ?_, ?_⟩
  · rw [e]; rw [div_lt_iff₀ p0, pow_succ] at k2; linarith
  · rw [e]; rw [le_div_iff₀ p0] at k1; linarith

theorem shear_est {g0 T f g t c : ℝ} (pT : 1 ≤ T) (k1 : 1 / 4 ≤ g0 * T ^ 2)
    (hf : f ^ 2 * g0 ≤ 16) (hg : |g| * g0 ≤ 4) (ht : t = 0 ∨ t = 1)
    (hc : 2 * c = t ^ 2 - 2 * f * t - g) :
    |t - f| ≤ 20 * T ∧ |t| ≤ 20 * T ∧ |c| ≤ 20 * T ^ 2 := by
  have pT0 : 0 < T := by linarith
  have F : |f| ≤ 8 * T := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left k1 (sq_nonneg f)
    have := mul_le_mul_of_nonneg_right hf (sq_nonneg T)
    nlinarith
  have G : |g| ≤ 16 * T ^ 2 := by
    have := mul_le_mul_of_nonneg_left k1 (abs_nonneg g)
    have := mul_le_mul_of_nonneg_right hg (sq_nonneg T)
    nlinarith
  rw [abs_le] at F G
  have T2 : T ≤ T ^ 2 := by nlinarith
  simp only [abs_le]
  rcases ht with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem bnd_dk_of_gm {V : SL} {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h0 : gm V 0 0 * (2 ^ k) ^ 2 ≤ c ^ 2) (h1 : gm V 1 1 ≤ c ^ 2)
    (h2 : gm V 2 2 ≤ c ^ 2 * (2 ^ k) ^ 2) : Bnd c (mat (V * dk k)) := by
  refine bnd_of_gm hc (fin3 ?_ ?_ ?_) <;> rw [gm_mul_diag (mat_dk k)]
  · simpa [sc] using h0
  · simpa [sc] using h1
  · simp only [sc, cons_val_two, tail_cons, head_cons, inv_pow]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact h2

/-- The thin case. -/
theorem thin {A : Mat3 ℤ} {V : SL} (hM : Maj A V) (hs : Aᵀ = A) (hd : A.det = 1)
    (hR : Red (gm V)) (h0 : gm V 0 0 < 1 / 64) :
    ∃ (H : GZ) (k : ℕ), pb (mat H) A = J ∧ Bnd 300 (mat (V * zr H * dk k)) := by
  obtain ⟨a1, a2, a3, a4⟩ := red_est hR
  have p0 := hR.pos
  have z0 : A 0 0 = 0 := int_zero ((hM.cs 0 0).trans_lt (by nlinarith))
  have z1 : A 0 1 = 0 := int_zero ((hM.cs 0 1).trans_lt (thin_est0 p0 h0 hR.dpos hR.m2 a2))
  obtain ⟨he, z2⟩ := shape hs hd z0 z1
  have b1 : 1 ≤ gm V 1 1 := by
    have := hM.cs 1 1; rw [z2] at this; have := gm_diag_nonneg V 1; push_cast at *; nlinarith
  have b2 : 1 ≤ gm V 0 0 * gm V 2 2 := by
    have := hM.cs 0 2; rcases he with e | e <;> rw [e] at this <;> simpa using this
  obtain ⟨c1, c2⟩ := thin_est p0 h0 hR.dpos hR.m2 a1 a2 a3 a4 b1 b2
  obtain ⟨k, k1, k2⟩ := exists_k p0 (by linarith)
  have T1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hf : (A 1 2 : ℝ) ^ 2 * gm V 0 0 ≤ 16 := by
    have := mul_le_mul_of_nonneg_right (hM.cs 1 2) p0.le
    have := mul_le_mul c1 c2 (by linarith) (by norm_num)
    nlinarith
  have hg : |(A 2 2 : ℝ)| * gm V 0 0 ≤ 4 := by
    have : |(A 2 2 : ℝ)| ≤ gm V 2 2 := abs_le_of_sq_le_sq (by rw [sq (gm V 2 2)]; exact hM.cs 2 2)
      (gm_diag_nonneg _ _)
    nlinarith
  obtain ⟨t, c, ht, hc⟩ := exists_par (A 1 2) (A 2 2)
  obtain ⟨s1, s2, s3⟩ := shear_est (t := t) (c := c) T1 k1 hf hg
    (by rcases ht with rfl | rfl <;> simp) (by exact_mod_cast hc)
  refine ⟨fl (A 0 2) * ut (t - A 1 2) t c, k, ?_, ?_⟩
  · rw [pb_mul, (congrArg (pb (mat (fl (A 0 2)))) (eq_tf hs z0 z1 z2)).trans (pb_fl_tf he _ _),
      pb_ut_tf _ _ _ _ hc]
  · rw [map_mul, ← mul_assoc, zr_ut]
    push_cast
    refine bnd_mono (bnd_conj (R := 4) (bnd_dk_of_gm (by norm_num) ?_ ?_ ?_) (by norm_num)
      s1 s2 s3) (by norm_num) <;> rw [gm_fl V he]
    · linarith
    · linarith
    · refine le_of_mul_le_mul_left (a := gm V 0 0) ?_ p0
      nlinarith

/-! ### The thick case -/

theorem finite_bnd (c : ℝ) : {A : Mat3 ℤ | Bnd c (zm A)}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 3 => {v : Vec3 ℤ | ∀ i, v i ∈ Set.Icc (-⌈c⌉) ⌈c⌉})
    fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _).subset fun A hA i _ j => ?_
  have := abs_le.1 ((hA i j).trans (Int.le_ceil c))
  have h1 : ((-⌈c⌉ : ℤ) : ℝ) ≤ A i j := by push_cast; exact this.1
  exact ⟨by exact_mod_cast h1, Int.cast_le.1 this.2⟩

/-- A fixed change of basis to `J`. -/
def toJ (A : Mat3 ℤ) : GZ := Classical.epsilon fun H : GZ => pb (mat H) A = J

theorem exists_thick (c : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat3 ℤ, Bnd c (zm A) →
    (∃ H : GZ, pb (mat H) A = J) → pb (mat (toJ A)) A = J ∧ Bnd C (mat (zr (toJ A))) := by
  choose f hf using fun A : Mat3 ℤ => exists_bnd (mat (zr (toJ A)))
  obtain ⟨C, hC⟩ := ((finite_bnd c).image f).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun A hA h =>
    ⟨Classical.epsilon_spec h, bnd_mono (hf A) ((hC ⟨A, hA, rfl⟩).trans (le_max_left _ _))⟩⟩

theorem det_J : (J : Mat3 ℤ).det = 1 := by simp [J, det_fin_three]
theorem tr_J : (J : Mat3 ℤ)ᵀ = J := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Cells -/

/-- A reduction of the majorant `W` of `std b` into cell `k`. -/
structure Rdc (C : ℝ) (b : Bool) (W : SL) where
  k : ℕ
  δ : GZ
  iso : pb (mat δ) (std b) = std b
  ind : k = 0 ∨ b = true
  bnd : ∀ i : ℕ, i < 2 ^ k → Bnd C (mat (W * zr (δ * un3 (i : ℤ)) * dk k))

theorem rdc_zero {C : ℝ} {b : Bool} {W : SL} (δ : GZ) (h : pb (mat δ) (std b) = std b)
    (hb : Bnd C (mat (W * zr δ))) : Nonempty (Rdc C b W) :=
  ⟨⟨0, δ, h, Or.inl rfl, fun i hi => by
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    simpa [un3_zero, dk_zero] using hb⟩⟩

theorem rdc_thin {C R : ℝ} {W : SL} {k : ℕ} (δ : GZ) (h : pb (mat δ) J = J)
    (hb : Bnd R (mat (W * zr δ * dk k))) (hC : 3 * (R * 2) ≤ C) : Nonempty (Rdc C true W) :=
  ⟨⟨k, δ, h, Or.inr rfl, fun i hi => by
    have hi' : (i : ℝ) ≤ 2 ^ k := by exact_mod_cast hi.le
    have n0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [map_mul, ← mul_assoc, zr_un3, un3]
    push_cast
    refine bnd_mono (bnd_conj hb one_le_two ?_ ?_ ?_) hC <;> rw [abs_of_nonneg (by positivity)]
    · linarith
    · linarith
    · have := pow_le_pow_left₀ n0 hi' 2; linarith⟩⟩

/-- **Reduction into dyadic cells.** -/
theorem exists_rdc : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (W : SL), Maj (std b) W →
    Nonempty (Rdc C b W) := by
  obtain ⟨C, hC, hT⟩ := exists_thick 100000
  refine ⟨2000 + 1200 * C, by positivity, fun b W hM => ?_⟩
  cases b
  · exact rdc_zero 1 (pb_one _) (by rw [map_one, mul_one]; exact bnd_mono (bnd_of_maj_one hM) (by linarith))
  obtain ⟨E, hR⟩ := exists_red W
  have hM' := hM.mul E
  rw [std_true] at hM'
  by_cases h0 : gm (W * zr E) 0 0 < 1 / 64
  · obtain ⟨H, k, hH, hb⟩ := thin hM' (pb_tr tr_J _) (by rw [det_pb, det_J]) hR h0
    exact rdc_thin (E * H) (by rw [pb_mul, hH]) (by rwa [map_mul, ← mul_assoc]) (by linarith)
  · obtain ⟨-, a2, -, a4⟩ := red_est hR
    obtain ⟨t0, t1⟩ := red_le_two hR
    obtain ⟨u1, u2⟩ := thick_est (not_lt.1 h0) t0 t1 hR.m1 hR.m2 a2 a4
    have g : ∀ j, gm (W * zr E) j j ≤ 100000 := fin3 (by linarith) (by linarith) u2
    obtain ⟨hH, hb⟩ := hT _ (hM'.le (by norm_num) g) ⟨E⁻¹, pb_inv_cancel E _⟩
    refine rdc_zero (E * toJ (pb (mat E) J)) (by rw [pb_mul, std_true, hH]) ?_
    rw [map_mul, ← mul_assoc, mat_mul]
    exact bnd_mono (bnd_mul (bnd_of_gm (c := 400) (by norm_num) fun j => (g j).trans
      (by norm_num)) hb) (by linarith)

end

end CountCover.Sg
end
