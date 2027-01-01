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
public import DegreeSixKernel.LatticeDecay.Hq.Mau
public import DegreeSixKernel.LatticeDecay.Sh.Low
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Sharp lower bound `≫ X⁻¹⁶` for the averaged kernel in `SL₃(ℍ)` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace LatticeDecay.Hq

open Matrix TauCeti Quaternion Filter Topology LatticeDecay.Sh MeasureTheory Finset
open scoped Quaternion

noncomputable section
/-! ### Lower unipotent elements -/

/-- The lower unipotent element `[[1,0,0],[a,1,0],[c,b,1]]`. -/
def lo (a b c : ℍ) : SLH := tv h10 a * (tv h02.symm c * tv h12.symm b)

theorem lo_mul0 (a b c : ℍ) (g : SLH) (j : Fin 3) : mt (lo a b c * g) 0 j = mt g 0 j := by
  change hv (lo a b c) (fun i ↦ mt g i j) 0 = _
  simp [lo, hv_tv]

theorem lo_mul1 (a b c : ℍ) (g : SLH) (j : Fin 3) :
    mt (lo a b c * g) 1 j = mt g 1 j + a * mt g 0 j := by
  change hv (lo a b c) (fun i ↦ mt g i j) 1 = _
  simp [lo, hv_tv]

theorem lo_mul2 (a b c : ℍ) (g : SLH) (j : Fin 3) :
    mt (lo a b c * g) 2 j = mt g 2 j + b * mt g 1 j + c * mt g 0 j := by
  change hv (lo a b c) (fun i ↦ mt g i j) 2 = _
  simp [lo, hv_tv]

/-! ### A small neighbourhood -/

/-- A compact neighbourhood of `1`. -/
def nbhd : Set SLH := {g | sz g ≤ 1 / 8 ∧ sz g⁻¹ ≤ 1 / 8}

theorem sz_one : sz 1 = 0 := nrm_one (G := SLH)

theorem nbhd_mem : nbhd ∈ 𝓝 (1 : SLH) := by
  have h1 : ∀ᶠ g : SLH in 𝓝 1, sz g ≤ 1 / 8 := ball_mem_nhds (G := SLH) (by norm_num)
  have h2 : ∀ᶠ g : SLH in 𝓝 1, sz g⁻¹ < 1 / 8 :=
    (isOpen_lt (cont_sz.comp continuous_inv) continuous_const).mem_nhds
      (show sz (1 : SLH)⁻¹ < 1 / 8 by rw [inv_one, sz_one]; norm_num)
  exact (h1.and h2).mono fun g h ↦ ⟨h.1, h.2.le⟩

theorem isCompact_nbhd : IsCompact nbhd :=
  (isCompact_sz _).of_isClosed_subset ((isClosed_le cont_sz continuous_const).inter
    (isClosed_le (cont_sz.comp continuous_inv) continuous_const)) fun _ h ↦ h.1

theorem off_le {g : SLH} {r : ℝ} (h : sz g ≤ r) {i j : Fin 3} (hij : i ≠ j) :
    ‖mt g i j‖ ≤ r := by simpa [Matrix.one_apply_ne hij] using (ent_le_sz g i j).trans h

theorem diag_ge {g : SLH} (h : sz g ≤ 1 / 8) (k : Fin 3) : 7 / 8 ≤ ‖mt g k k‖ := by
  have := (ent_le_sz g k k).trans h
  rw [Matrix.one_apply_eq] at this
  have h2 := norm_sub_norm_le (1 : ℍ) (mt g k k)
  rw [norm_one, norm_sub_rev] at h2
  linarith

theorem diag_ne {g : SLH} (h : sz g ≤ 1 / 8) (k : Fin 3) : mt g k k ≠ 0 :=
  norm_pos_iff.1 (by linarith [diag_ge h k])

theorem ent_le2 {g : SLH} (h : sz g ≤ 1 / 8) (i j : Fin 3) : ‖mt g i j‖ ≤ 2 :=
  (ent_le h i j).trans (by norm_num)

theorem norm_mul_le' {a b : ℍ} {c d : ℝ} (h : ‖a‖ ≤ c) (h' : ‖b‖ ≤ d) : ‖a * b‖ ≤ c * d := by
  rw [norm_mul]; exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)

theorem norm_inv_le {g : SLH} (h : sz g ≤ 1 / 8) (k : Fin 3) : ‖(mt g k k)⁻¹‖ ≤ 2 := by
  rw [norm_inv, inv_le_comm₀ (by linarith [diag_ge h k]) two_pos]
  linarith [diag_ge h k]

/-! ### Clearing coefficients -/

/-- The coefficient clearing entry `(1, 0)`. -/
def ca (g : SLH) : ℍ := -(mt g 1 0) * (mt g 0 0)⁻¹

/-- The coefficient clearing entry `(2, 1)`. -/
def cb (g : SLH) : ℍ := (mt g⁻¹ 2 2)⁻¹ * mt g⁻¹ 2 1

/-- The coefficient clearing entry `(2, 0)` for a given `b`. -/
def cc (g : SLH) (b : ℍ) : ℍ := -(mt g 2 0 + b * mt g 1 0) * (mt g 0 0)⁻¹

theorem ca_spec {g : SLH} (hg : g ∈ nbhd) : mt g 1 0 + ca g * mt g 0 0 = 0 := by
  rw [ca, inv_mul_cancel_right₀ (diag_ne hg.1 0), add_neg_cancel]

theorem cc_spec {g : SLH} (hg : g ∈ nbhd) (b : ℍ) :
    mt g 2 0 + b * mt g 1 0 + cc g b * mt g 0 0 = 0 := by
  rw [cc, inv_mul_cancel_right₀ (diag_ne hg.1 0), add_neg_cancel]

theorem cb_spec {g : SLH} (hg : g ∈ nbhd) {j : Fin 3} (hj : j ≠ 2) :
    mt g 2 j + cb g * mt g 1 j + (mt g⁻¹ 2 2)⁻¹ * mt g⁻¹ 2 0 * mt g 0 j = 0 := by
  have e : ∑ l, mt g⁻¹ 2 l * mt g l j = 0 := by
    rw [← Matrix.mul_apply, mt_inv_mul, Matrix.one_apply_ne hj.symm]
  rw [Fin.sum_univ_three] at e
  have e2 := congrArg ((mt g⁻¹ 2 2)⁻¹ * ·) e
  simp only [mul_add, mul_zero, ← mul_assoc, inv_mul_cancel₀ (diag_ne hg.2 2), one_mul] at e2
  rw [cb, ← e2]; abel

theorem cc_cb {g : SLH} (hg : g ∈ nbhd) : cc g (cb g) = (mt g⁻¹ 2 2)⁻¹ * mt g⁻¹ 2 0 := by
  rw [cc, ← eq_neg_of_add_eq_zero_right (cb_spec hg (j := 0) (by decide)),
    mul_inv_cancel_right₀ (diag_ne hg.1 0)]

theorem ca_le {g : SLH} (hg : g ∈ nbhd) : ‖ca g‖ ≤ 1 / 2 :=
  (norm_mul_le' (c := 1/8) (by rw [norm_neg]; exact off_le hg.1 (by decide)) (norm_inv_le hg.1 0)).trans
    (by norm_num)

theorem cb_le {g : SLH} (hg : g ∈ nbhd) : ‖cb g‖ ≤ 1 / 2 :=
  (norm_mul_le' (norm_inv_le hg.2 2) (off_le hg.2 (by decide))).trans (by norm_num)

theorem cc_sub (g : SLH) (b b' : ℍ) : cc g b - cc g b' = (b' - b) * mt g 1 0 * (mt g 0 0)⁻¹ := by
  rw [cc, cc, ← sub_mul]; congr 1; simp only [sub_mul, neg_add]; abel

theorem cc_le {g : SLH} (hg : g ∈ nbhd) {b : ℍ} (hb : ‖b‖ ≤ 1) : ‖cc g b‖ ≤ 1 / 2 := by
  have h1 : ‖mt g 2 0 + b * mt g 1 0‖ ≤ 1 / 4 :=
    (norm_add_le _ _).trans ((add_le_add (off_le hg.1 (by decide))
      (norm_mul_le' hb (off_le hg.1 (by decide)))).trans (by norm_num))
  exact (norm_mul_le' (c := 1/4) (by rwa [norm_neg]) (norm_inv_le hg.1 0)).trans (by norm_num)

/-! ### Grids -/

/-- Round a real number down to a multiple of `1/N`. -/
def rnd (N : ℕ) (x : ℝ) : ℤ := ⌊N * x⌋

/-- The grid of quaternions of norm at most `1`. -/
def qgrid (N : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N

theorem card_qgrid (N : ℕ) : (qgrid N).card = (2 * N + 1) ^ 4 := by
  simp only [qgrid, card_product, Int.card_Icc]
  rw [show ((N : ℤ) + 1 - -N).toNat = 2 * N + 1 by omega]; ring

/-- The quaternion at a grid point. -/
def qpt (N : ℕ) (z : ℤ × ℤ × ℤ × ℤ) : ℍ := ⟨z.1 / N, z.2.1 / N, z.2.2.1 / N, z.2.2.2 / N⟩

/-- The grid point below a quaternion. -/
def qrnd (N : ℕ) (q : ℍ) : ℤ × ℤ × ℤ × ℤ := (rnd N q.re, rnd N q.imI, rnd N q.imJ, rnd N q.imK)

theorem comp_le (q : ℍ) : |q.re| ≤ ‖q‖ ∧ |q.imI| ≤ ‖q‖ ∧ |q.imJ| ≤ ‖q‖ ∧ |q.imK| ≤ ‖q‖ := by
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q‖ ^ 2 := by
    rw [← normSq_def', normSq_eq_norm_mul_self, sq]
  have hn := norm_nonneg q
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine abs_le_of_sq_le_sq ?_ hn <;>
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

theorem norm_le_comp {q : ℍ} {e : ℝ} (h0 : |q.re| ≤ e) (h1 : |q.imI| ≤ e) (h2 : |q.imJ| ≤ e)
    (h3 : |q.imK| ≤ e) : ‖q‖ ≤ 2 * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans h0
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q‖ ^ 2 := by
    rw [← normSq_def', normSq_eq_norm_mul_self, sq]
  have s : ∀ x : ℝ, |x| ≤ e → x ^ 2 ≤ e ^ 2 := fun x hx ↦ sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [s _ h0, s _ h1, s _ h2, s _ h3]

theorem rnd_mem {N : ℕ} {x : ℝ} (hx : |x| ≤ 1) : rnd N x ∈ Icc (-(N : ℤ)) N := by
  obtain ⟨a, b⟩ := abs_le.1 hx
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [mem_Icc, rnd]
  constructor
  · rw [Int.le_floor]; push_cast; nlinarith
  · rw [Int.floor_le_iff]; push_cast; nlinarith

theorem rnd_err {N : ℕ} (hN : 0 < N) (x : ℝ) : |(rnd N x : ℝ) / N - x| ≤ 1 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have f1 := Int.floor_le (N * x)
  have f2 := Int.lt_floor_add_one (N * x)
  rw [rnd, show (⌊N * x⌋ : ℝ) / N - x = (⌊N * x⌋ - N * x) / N by field_simp, abs_div,
    abs_of_pos hN0]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem qrnd_mem (N : ℕ) {q : ℍ} (hq : ‖q‖ ≤ 1) : qrnd N q ∈ qgrid N := by
  obtain ⟨h0, h1, h2, h3⟩ := comp_le q
  simp only [qgrid, qrnd, mem_product]
  exact ⟨rnd_mem (h0.trans hq), rnd_mem (h1.trans hq), rnd_mem (h2.trans hq),
    rnd_mem (h3.trans hq)⟩

theorem qrnd_err {N : ℕ} (hN : 0 < N) (q : ℍ) : ‖qpt N (qrnd N q) - q‖ ≤ 2 / N := by
  rw [show (2 : ℝ) / N = 2 * (1 / N) by ring]
  exact norm_le_comp (rnd_err hN q.re) (rnd_err hN q.imI) (rnd_err hN q.imJ) (rnd_err hN q.imK)

/-! ### The small set -/

/-- Bounded elements with small entries below the diagonal. -/
def smallS (X : ℝ) : Set SLH :=
  {e | sz e ≤ 20 ∧ ‖mt e 1 0‖ ≤ X⁻¹ ∧ ‖mt e 2 1‖ ≤ X⁻¹ ∧ ‖mt e 2 0‖ ≤ (X ^ 2)⁻¹}

theorem cont_ent1 (i j : Fin 3) : Continuous fun g : SLH ↦ ‖mt g i j‖ :=
  (cont_mt.matrix_elem i j).norm

theorem isClosed_smallS (X : ℝ) : IsClosed (smallS X) :=
  (isClosed_le cont_sz continuous_const).inter ((isClosed_le (cont_ent1 1 0) continuous_const).inter
    ((isClosed_le (cont_ent1 2 1) continuous_const).inter
      (isClosed_le (cont_ent1 2 0) continuous_const)))

theorem isCompact_smallS (X : ℝ) : IsCompact (smallS X) :=
  (isCompact_sz _).of_isClosed_subset (isClosed_smallS X) fun _ h ↦ h.1

theorem sz_lo_le {g : SLH} (hg : g ∈ nbhd) {a b c : ℍ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) : sz (lo a b c * g) ≤ 20 := by
  refine (sz_le_of (r := 10) (by norm_num) fun i j ↦ ?_).trans (by norm_num)
  have e := ent_le2 hg.1
  have : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases this with rfl | rfl | rfl
  · rw [lo_mul0]; linarith [e 0 j]
  · rw [lo_mul1]
    exact (norm_add_le _ _).trans ((add_le_add (e 1 j) (norm_mul_le' ha (e 0 j))).trans
      (by norm_num))
  · rw [lo_mul2]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (e 2 j) (norm_mul_le' hb (e 1 j)))) (norm_mul_le' hc (e 0 j))).trans
      (by norm_num))

/-- Grid points for the three coefficients. -/
abbrev GP := (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)

def grid (N M : ℕ) : Finset GP := qgrid N ×ˢ qgrid N ×ˢ qgrid M

def glo (N M : ℕ) (z : GP) : SLH := lo (qpt N z.1) (qpt N z.2.1) (qpt M z.2.2)

theorem err_aux2 (x y z w y' z' w' : ℍ) (h : x + y * w + y' * w' = 0) :
    x + z * w + z' * w' = (z - y) * w + (z' - y') * w' := by
  rw [sub_mul, sub_mul, ← sub_zero (x + z * w + z' * w'), ← h]; abel

theorem err_aux (x y z w : ℍ) (h : x + y * w = 0) : x + z * w = (z - y) * w := by
  rw [sub_mul, ← sub_zero (x + z * w), ← h]; abel

theorem close {u v : ℍ} {e : ℝ} (h : ‖u - v‖ ≤ e) (h' : e ≤ 1 / 2) (h'' : ‖v‖ ≤ 1 / 2) :
    ‖u‖ ≤ 1 := by linarith [(norm_sub_norm_le u v).trans h]

theorem lo_mem {X : ℝ} (hX : 1 ≤ X) {g : SLH} (hg : g ∈ nbhd) {a b c : ℍ}
    (ea : ‖a - ca g‖ ≤ X⁻¹ / 8) (eb : ‖b - cb g‖ ≤ X⁻¹ / 8)
    (ec : ‖c - cc g b‖ ≤ (X ^ 2)⁻¹ / 8) : lo a b c * g ∈ smallS X := by
  have hX0 : 0 < X := by linarith
  have hXi : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX
  have hX2 : (X ^ 2)⁻¹ ≤ X⁻¹ := inv_anti₀ hX0 (by nlinarith)
  have p1 : 0 < X⁻¹ := inv_pos.2 hX0
  have p2 : 0 < (X ^ 2)⁻¹ := by positivity
  have na : ‖a‖ ≤ 1 := close ea (by linarith) (ca_le hg)
  have nb : ‖b‖ ≤ 1 := close eb (by linarith) (cb_le hg)
  have nc : ‖c‖ ≤ 1 := close ec (by linarith) (cc_le hg nb)
  have e := ent_le2 hg.1
  refine ⟨sz_lo_le hg na nb nc, ?_, ?_, ?_⟩
  · rw [lo_mul1, err_aux _ _ _ _ (ca_spec hg)]
    exact (norm_mul_le' ea (e 0 0)).trans (by linarith)
  · have eb' : ‖cb g - b‖ ≤ X⁻¹ / 8 := by rwa [norm_sub_rev]
    have h1 : ‖cc g b - cc g (cb g)‖ ≤ X⁻¹ / 8 * (1 / 8) * 2 := by
      rw [cc_sub]
      exact norm_mul_le' (norm_mul_le' eb' (off_le hg.1 (i := 1) (j := 0) (by decide)))
        (norm_inv_le hg.1 0)
    have h2 : ‖c - cc g (cb g)‖ ≤ X⁻¹ / 4 := by
      rw [← sub_add_sub_cancel c (cc g b)]
      exact (norm_add_le _ _).trans ((add_le_add ec h1).trans (by linarith))
    rw [cc_cb hg] at h2
    rw [lo_mul2, err_aux2 _ _ b _ _ c _ (cb_spec hg (j := 1) (by decide))]
    exact (norm_add_le _ _).trans ((add_le_add (norm_mul_le' eb (e 1 1))
      (norm_mul_le' h2 (e 0 1))).trans (by linarith))
  · rw [lo_mul2, err_aux _ _ _ _ (cc_spec hg b)]
    exact (norm_mul_le' ec (e 0 0)).trans (by linarith)

theorem grid_err {N : ℕ} {Y : ℝ} (hY : 0 < Y) (hN : 16 * Y ≤ N) : 2 / (N : ℝ) ≤ Y⁻¹ / 8 := by
  have hN0 : (0 : ℝ) < N := by linarith
  rw [div_le_iff₀ hN0, show Y⁻¹ / 8 * N = N / (8 * Y) by field_simp, le_div_iff₀ (by positivity)]
  linarith

theorem exists_grid {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {X : ℝ} (hX : 1 ≤ X)
    (hNX : 16 * X ≤ N) (hMX : 16 * X ^ 2 ≤ M) {g : SLH} (hg : g ∈ nbhd) :
    ∃ z ∈ grid N M, glo N M z * g ∈ smallS X := by
  have hX0 : 0 < X := by linarith
  have hXi : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX
  have eN := grid_err hX0 hNX
  have eM := grid_err (by positivity) hMX
  have ea := (qrnd_err hN (ca g)).trans eN
  have eb := (qrnd_err hN (cb g)).trans eN
  have nb := close eb (by linarith) (cb_le hg)
  refine ⟨(qrnd N (ca g), qrnd N (cb g), qrnd M (cc g (qpt N (qrnd N (cb g))))), ?_,
    lo_mem hX hg ea eb ((qrnd_err hM _).trans eM)⟩
  simp only [grid, mem_product]
  exact ⟨qrnd_mem N ((ca_le hg).trans (by norm_num)), qrnd_mem N ((cb_le hg).trans (by norm_num)),
    qrnd_mem M ((cc_le hg nb).trans (by norm_num))⟩

/-- The small set has volume `≫ X⁻¹⁶`. -/
theorem exists_vol_smallS : ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 1 ≤ X →
    c / X ^ 16 ≤ haar.real (smallS X) := by
  have hpos : 0 < haar.real nbhd := ENNReal.toReal_pos
    (haar.measure_pos_of_mem_nhds nbhd_mem).ne' isCompact_nbhd.measure_ne_top
  refine ⟨haar.real nbhd / 35 ^ 12, by positivity, fun X hX ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
  have key : ∀ Y : ℝ, 1 ≤ Y → ∃ N : ℕ, 0 < N ∧ 16 * Y ≤ N ∧
      ((qgrid N).card : ℝ) ≤ (35 * Y) ^ 4 := fun Y hY ↦ by
    have h1 : 16 * Y ≤ ⌈16 * Y⌉₊ := Nat.le_ceil _
    have h2 : (⌈16 * Y⌉₊ : ℝ) < 16 * Y + 1 := Nat.ceil_lt_add_one (by positivity)
    refine ⟨_, Nat.ceil_pos.2 (by positivity), h1, ?_⟩
    rw [card_qgrid]; push_cast; gcongr; linarith
  obtain ⟨N, hN, hN1, hN2⟩ := key X hX
  obtain ⟨M, hM, hM1, hM2⟩ := key (X ^ 2) hX2
  have hle := vol_le_of_cover (grid N M) (glo N M) (isCompact_smallS X)
    fun g hg ↦ exists_grid hN hM hX hN1 hM1 hg
  have hcard : ((grid N M).card : ℝ) ≤ 35 ^ 12 * X ^ 16 := by
    rw [grid, card_product, card_product]; push_cast
    calc _ ≤ (35 * X) ^ 4 * ((35 * X) ^ 4 * (35 * X ^ 2) ^ 4) := by gcongr
      _ = _ := by ring
  rw [div_div, div_le_iff₀ (by positivity), mul_comm]
  exact hle.trans (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)

theorem conj_smallS {X : ℝ} (hX : 1 ≤ X) {e : SLH} (he : e ∈ smallS X) :
    sz ((dX X)⁻¹ * e * dX X) ≤ 20 := by
  have hX0 : 0 < X := by linarith
  have hd := isDg_dX hX0.ne'
  obtain ⟨h0, h10', h21, h20⟩ := he
  have off : ∀ i j : Fin 3, i ≠ j → ∀ r : ℝ, ‖mt e i j‖ ≤ r → 0 ≤ dv X j / dv X i →
      dv X j / dv X i * r ≤ 20 → ‖mt ((dX X)⁻¹ * e * dX X) i j - (1 : MH) i j‖ ≤ 20 :=
    fun i j hij r hr hp hle ↦ by
      rw [hd.conj_apply, Matrix.one_apply_ne hij, sub_zero, norm_smul, Real.norm_of_nonneg hp]
      exact (mul_le_mul_of_nonneg_left hr hp).trans hle
  have dg' : ∀ i : Fin 3, ‖mt ((dX X)⁻¹ * e * dX X) i i - (1 : MH) i i‖ ≤ 20 := fun i ↦ by
    rw [hd.conj_apply, div_self (hd.ne i), one_smul]; exact (ent_le_sz e i i).trans h0
  have up : ∀ i j : Fin 3, i ≠ j → 0 ≤ dv X j / dv X i → dv X j / dv X i ≤ 1 →
      ‖mt ((dX X)⁻¹ * e * dX X) i j - (1 : MH) i j‖ ≤ 20 := fun i j hij hp h1 ↦
    off i j hij 20 ((off_le h0 hij)) hp (by linarith)
  have hXi : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX
  refine sz_le (by norm_num) fun i j ↦ ?_
  have : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> simp
  rcases this i with rfl | rfl | rfl <;> rcases this j with rfl | rfl | rfl
  · exact dg' 0
  · exact up 0 1 (by decide) (by simp [dv]; positivity) (by simpa [dv] using hXi)
  · refine up 0 2 (by decide) (by simp [dv]; positivity) ?_
    simp only [dv]; simp
    rw [div_le_one hX0]; linarith
  · exact off 1 0 (by decide) _ h10' (by simp [dv]; positivity) (by simp [dv, hX0.ne'])
  · exact dg' 1
  · exact up 1 2 (by decide) (by simp [dv]; positivity) (by simpa [dv] using hXi)
  · refine off 2 0 (by decide) _ h20 (by simp [dv]; positivity) ?_
    simp only [dv]; simp
    rw [show X * X * (X ^ 2)⁻¹ = 1 by field_simp]; norm_num
  · exact off 2 1 (by decide) _ h21 (by simp [dv]; positivity) (by simp [dv, hX0.ne'])
  · exact dg' 2

theorem sh_ball (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    flow.s₀ s ∈ ball 1 ∧ flow.s₁ s ∈ ball 1 := by
  have : ‖(s : ℍ)‖ ≤ 1 := by rwa [norm_coe, Real.norm_of_nonneg h0]
  exact ⟨(sz_tv h02 _).trans this, (sz_tv h02.symm _).trans this⟩

/-- **Lower bound** `≫ X⁻¹⁶` for the averaged kernel on `B d_X B`. -/
theorem exists_bump_X (R : ℝ) : ∃ r c : ℝ, 0 ≤ r ∧ 0 < c ∧ ∀ X : ℝ, 400 ≤ X →
    ∀ c₁ ∈ ball R, ∀ c₂ ∈ ball R,
      c / X ^ 16 ≤ kavg (shiftX X) (plat r) (c₁ * dX X * c₂) := by
  obtain ⟨c, hc, hvol⟩ := exists_vol_smallS
  obtain ⟨r, hr, hge⟩ := exists_kavg_ge (Φ := flow) R 20 sh_ball
  refine ⟨r, c, hr, hc, fun X hX c₁ h1 c₂ h2 ↦ (hvol X (by linarith)).trans ?_⟩
  have := hge (shiftX X) _ (isClosed_smallS X).measurableSet (fun e he ↦
    ⟨he.1, by rw [shiftX_d hX]; exact conj_smallS (by linarith) he⟩) c₁ h1 c₂ h2
  rwa [shiftX_d hX] at this

end

end LatticeDecay.Hq
end
