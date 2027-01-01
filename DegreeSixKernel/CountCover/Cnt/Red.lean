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
public import DegreeSixKernel.CountCover.Cnt.Cell
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Reduction of witnesses into dyadic cells
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CountCover.Cnt

open Matrix hiding J
open CountCover.Sg Finset

noncomputable section
/-- `g` is an integral isometry of `J`. -/
def Iso (g : GZ) : Prop := pb (mat g) J = J

theorem Iso.real {g : GZ} (h : Iso g) : pb (mat (zr g)) J = J := by
  rw [zr_eq, ← zm_J, ← zm_pb, h]

/-- The cubic `z³ - f.1 z² + f.2.1 z - f.2.2`. -/
def ev3 (f : ℤ × ℤ × ℤ) (z : ℝ) : ℝ := z ^ 3 - f.1 * z ^ 2 + f.2.1 * z - f.2.2

theorem ev3_inj {f g : ℤ × ℤ × ℤ} (h : ∀ z, ev3 f z = ev3 g z) : f = g := by
  have h0 := h 0; have h1 := h 1; have h2 := h (-1)
  unfold ev3 at h0 h1 h2
  obtain ⟨a, b, c⟩ := f; obtain ⟨a', b', c'⟩ := g
  simp only at h0 h1 h2
  have e1 : (a : ℝ) = a' := by linarith
  have e2 : (b : ℝ) = b' := by linarith
  have e3 : (c : ℝ) = c' := by linarith
  rw [Int.cast_injective e1, Int.cast_injective e2, Int.cast_injective e3]

/-- A witness for the cubic `f`: a symmetric integral matrix `M` such that `J M` has
characteristic polynomial `f`, with roots in the ranges of Lemma 7, `J` negative on the real
eigenline, no isotropic common zero, and every isometric image in `B` modulo `P`. -/
structure Wit (H : ℝ) {P : ℕ} (B : Finset (V6 (ZMod P))) (f : ℤ × ℤ × ℤ) where
  M : Mat3 ℤ
  l : ℝ
  a : ℝ
  b : ℝ
  symm : Mᵀ = M
  chi : ∀ z, chi (zm M) z = cub l a b z
  roots : ∀ z, ev3 f z = cub l a b z
  l1 : -(53 / 100) ≤ l
  l2 : l ≤ -(47 / 100)
  a1 : 4 / 5 * H ≤ a - l
  a2 : a - l ≤ 6 / 5 * H
  b1 : 4 / 5 * H ≤ b
  b2 : b ≤ 6 / 5 * H
  neg : ∃ v, zm M *ᵥ v = l • J *ᵥ v ∧ bf J v v < 0
  nz : ∀ g, Iso g → pb (mat g) M 0 0 ≠ 0
  bad : ∀ g, Iso g → Disc.redZ P (co (pb (mat g) M)) ∈ B

theorem maj_of_frm {M : Mat3 ℝ} {l a b : ℝ} {F : SL} (h : Frm M l a b F) : Maj J F⁻¹ :=
  ⟨![-1, 1, -1], fun i => by fin_cases i <;> simp, by rw [zm_J]; exact (pb_inv_of h.form).symm⟩

theorem pb_dk (k : ℕ) : pb (mat (dk k)) J = J := by
  rw [mat_dk]; ext i j
  simp only [pb, diagonal_transpose, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [J, sc]

theorem scales (k : ℕ) {H : ℝ} (hH : 0 < H) : Scales H ((2 ^ k) ^ 2) (kap (sc k) H) := by
  have t1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have t0 : (0 : ℝ) < 2 ^ k := by positivity
  have e : ∀ i, H * kap (sc k) H i = sc k (ix i) * sc k (jx i) := fun i => by
    rw [kap]; field_simp
  have up : ∀ i, sc k i ≤ 2 ^ k := fun i => by
    fin_cases i
    · simp [sc]
    · simpa [sc] using t1
    · simpa [sc] using (inv_le_one_of_one_le₀ t1).trans t1
  have lo : ∀ i, (2 ^ k : ℝ)⁻¹ ≤ sc k i := fun i => by
    fin_cases i
    · simpa [sc] using (inv_le_one_of_one_le₀ t1).trans t1
    · simpa [sc] using inv_le_one_of_one_le₀ t1
    · simp [sc]
  refine ⟨hH, one_le_pow₀ t1, fun i => ?_, fun i => ?_, fun i => ?_, prod_kap _ _ (sc_prod k)⟩
  · have := sc_pos k (ix i); have := sc_pos k (jx i); unfold kap; positivity
  · rw [e, sq]; exact mul_le_mul (up _) (up _) (sc_pos _ _).le t0.le
  · rw [e]
    calc (1 : ℝ) = (2 ^ k) ^ 2 * ((2 ^ k)⁻¹ * (2 ^ k)⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (lo _) (lo _) (by positivity) (sc_pos _ _).le) (by positivity)

theorem free_un3 {M : Mat3 ℤ} (hM : M 0 0 ≠ 0) {t : ℤ} (h : pb (mat (un3 t)) M = M) : t = 0 := by
  have := congrFun (congrFun h 0) 1
  simp [pb_apply, un3, mat_ut, Fin.sum_univ_three] at this
  exact this.resolve_left hM

/-- A reduced witness. -/
structure RW (C H : ℝ) {P : ℕ} (B : Finset (V6 (ZMod P))) (f : ℤ × ℤ × ℤ) where
  w : Wit H B f
  F : SL
  frm : Frm (zm w.M) w.l w.a w.b F
  R : Rdc C true F⁻¹

theorem nonempty_RW {C H : ℝ} {P : ℕ} {B : Finset (V6 (ZMod P))} {f : ℤ × ℤ × ℤ}
    (hR : ∀ (b : Bool) (W : SL), Maj (std b) W → Nonempty (Rdc C b W)) (hH : 0 < H)
    (w : Wit H B f) : Nonempty (RW C H B f) := by
  obtain ⟨v, hv, hn⟩ := w.neg
  obtain ⟨F, hF⟩ := exists_frm (M := zm w.M) (by rw [← zm_tr, w.symm])
    (by linarith [w.b1]) w.chi hv hn
  obtain ⟨R⟩ := hR true _ (maj_of_frm hF)
  exact ⟨⟨w, F, hF, R⟩⟩

namespace RW
variable {C H : ℝ} {P : ℕ} {B : Finset (V6 (ZMod P))} {f : ℤ × ℤ × ℤ} (r : RW C H B f)

def g (i : ℕ) : GZ := r.R.δ * un3 (i : ℤ)

theorem iso (i : ℕ) : Iso (r.g i) := by
  unfold Iso g; rw [pb_mul, show pb (mat r.R.δ) J = J from r.R.iso, pb_un3]

/-- The `i`-th representative of the `s`-th shift. -/
def M (s i : ℕ) : Mat3 ℤ := pb (mat (r.g i)) (r.w.M + (s : ℤ) • J)

def x (s i : ℕ) : V6 ℤ := co (r.M s i)

theorem sym_x (s i : ℕ) : sym (r.x s i) = r.M s i :=
  sym_co (pb_tr (by rw [transpose_add, transpose_smul, r.w.symm, J_tr]) _)

theorem M_eq (s i : ℕ) : r.M s i = pb (mat (r.g i)) r.w.M + (s : ℤ) • J := by
  rw [M, pb_add, pb_smul, r.iso i]

theorem chi_x (s i : ℕ) (z : ℝ) : chi (zm (sym (r.x s i))) z = ev3 f (z - s) := by
  rw [sym_x, M_eq, zm_add, zm_smul, zm_J, chi_add, zm_pb, ← zr_eq, chi_pb (r.iso i).real,
    r.w.chi, r.w.roots]; simp

theorem x00 (s i : ℕ) : r.x s i 0 ≠ 0 := by
  change r.M s i 0 0 ≠ 0
  rw [M_eq]; simpa [J] using r.w.nz _ (r.iso i)

theorem x_inj (s : ℕ) {i j : ℕ} (h : r.x s i = r.x s j) : i = j := by
  have e : r.M s i = r.M s j := by rw [← sym_x, h, sym_x]
  have : r.g j = r.g i * un3 ((j : ℤ) - i) := by
    rw [g, g, mul_assoc, ← un3_add]; congr 2; ring
  have e' : pb (mat (un3 ((j : ℤ) - i))) (r.M s i) = r.M s i := by
    conv_rhs => rw [e]
    rw [M, M, this, pb_mul]
  have := free_un3 (r.x00 s i) e'
  omega

/-- The normalized data of a representative. -/
def pt (s i : ℕ) : Pt :=
  ⟨H⁻¹ * (r.w.l + s), H⁻¹ * (r.w.a + s), H⁻¹ * r.w.b, (dk r.R.k)⁻¹ * ((zr (r.g i))⁻¹ * r.F)⟩

theorem pt_inv (s i : ℕ) : (r.pt s i).F⁻¹ = r.F⁻¹ * zr (r.g i) * dk r.R.k := by
  simp [pt, mul_assoc]

theorem frm_pt (s i : ℕ) : Frm (sym (nm (kap (sc r.R.k) H) (r.x s i))) (r.pt s i).l
    (r.pt s i).a (r.pt s i).b (r.pt s i).F := by
  rw [sym_nm, sym_x, ← mat_dk, M, zm_pb, ← zr_eq, zm_add, zm_smul, zm_J, Int.cast_natCast]
  exact (((r.frm.shift s).pull (r.iso i).real).pull (pb_dk _)).smul _

theorem ok {C' : ℝ} (hH : 100 ≤ H) (h1 : C ≤ C') (h2 : 2 * C ^ 2 ≤ C') {s i : ℕ}
    (hs : (s : ℝ) ≤ H) (hi : i < 2 ^ r.R.k) : (r.pt s i).Ok C' (kap (sc r.R.k) H) (r.x s i) := by
  have hH0 : 0 < H := by linarith
  have b1 : Bnd C (mat (r.pt s i).F⁻¹) := by rw [pt_inv]; exact r.R.bnd i hi
  have b2 := bnd_inv b1
  rw [inv_inv] at b2
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have := r.w.l1; have := r.w.l2; have := r.w.a1; have := r.w.a2; have := r.w.b1; have := r.w.b2
  refine ⟨r.frm_pt s i, ?_, bnd_mono b2 h2, bnd_mono b1 h1⟩
  simp only [pt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inv_mul_eq_div, le_div_iff₀ hH0]; linarith
  · rw [inv_mul_eq_div, div_le_iff₀ hH0]; linarith
  · rw [← mul_sub, inv_mul_eq_div, le_div_iff₀ hH0]; linarith
  · rw [← mul_sub, inv_mul_eq_div, div_le_iff₀ hH0]; linarith
  · rw [inv_mul_eq_div, le_div_iff₀ hH0]; linarith
  · rw [inv_mul_eq_div, div_le_iff₀ hH0]; linarith

theorem cond (hH : 0 < H) (s i : ℕ) : Cond B (H * (r.pt s i).l) (r.x s i) := by
  refine ⟨s, ?_, ?_⟩
  · simp only [pt]; rw [mul_inv_cancel_left₀ hH.ne', abs_le]; push_cast
    constructor <;> linarith [r.w.l1, r.w.l2]
  · rw [x, M_eq, co_add, co_smul, s0, add_sub_cancel_right]
    exact r.w.bad _ (r.iso i)

theorem ceil_eq (s : ℕ) : ⌈r.w.l + s⌉ = s := by
  rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [r.w.l1, r.w.l2]

theorem eq_of_x {f' : ℤ × ℤ × ℤ} (r' : RW C H B f') (hH : 0 < H) {s s' i i' : ℕ}
    (h : r.x s i = r'.x s' i') : f = f' ∧ s = s' := by
  have e : ∀ z, ev3 f (z - s) = ev3 f' (z - s') := fun z => by rw [← r.chi_x s i, h, r'.chi_x]
  have e1 : ∀ z, cub (r.w.l + s) (r.w.a + s) r.w.b z = cub (r'.w.l + s') (r'.w.a + s') r'.w.b z :=
    fun z => by
      have := e z; rw [r.w.roots, r'.w.roots] at this; unfold cub at *; linarith
  have hl := (cub_inj (by linarith [r.w.b1]) (by linarith [r'.w.b1]) e1).1
  obtain rfl : s = s' := by
    have := congrArg Int.ceil hl; rw [ceil_eq, ceil_eq] at this; exact_mod_cast this
  obtain rfl : f = f' := ev3_inj fun z => by simpa using e (z + s)
  exact ⟨rfl, rfl⟩

end RW

end

end CountCover.Cnt
end
