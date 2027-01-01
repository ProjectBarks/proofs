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
public import CubicKernel.BadBound.Frame
public import CubicKernel.BadBound.Cell
public import CubicKernel.Cusp.Count

@[expose] public section

/-! # Pairs of forms and their translates in the cusp -/

set_option linter.all false

namespace CubicKernel.Forms.B

open Matrix CubicKernel.Layers
open CubicKernel.Core (cub fB fC InRegion)
open CubicKernel.Core.BB hiding pb qf
open CubicKernel.Forms.Cusp (InCusp)

noncomputable section

/-! ### Pairs -/

/-- A pair of unimodular forms with pencil `f` and no common zeros. -/
structure Pr (f : ℤ → ℤ) (A B : Mat3 ℤ) : Prop where
  ua : Unimod A
  ub : Unimod B
  pen : ∀ x, pen A B x = f x
  nozero : ∀ v, qf A v = 0 → qf B v = 0 → v = 0
  nodual : ∀ v, qf A.adjugate v = 0 → qf B.adjugate v = 0 → v = 0

theorem unimod_pb {A : Mat3 ℤ} (h : Unimod A) (g : GZ) : Unimod (pb (mat g) A) :=
  ⟨pb_tr h.1 _, by rw [det_pb, h.2]⟩

theorem qf_pb (g A : Mat3 ℤ) (v : Vec3 ℤ) : qf (pb g A) v = qf A (g *ᵥ v) := qf_congr A g v

theorem eq_zero_of_mulVec (g : GZ) {v : Vec3 ℤ} (h : mat g *ᵥ v = 0) : v = 0 := by
  have := congrArg (mat g⁻¹ *ᵥ ·) h
  simp only [mulVec_mulVec, mat_inv_mul, one_mulVec, mulVec_zero] at this
  exact this

theorem Pr.pb {f : ℤ → ℤ} {A B : Mat3 ℤ} (h : Pr f A B) (g : GZ) :
    Pr f (pb (mat g) A) (pb (mat g) B) := by
  refine ⟨unimod_pb h.ua g, unimod_pb h.ub g, fun x => by rw [pen_pb, h.pen], ?_, ?_⟩
  · intro v a b; rw [qf_pb] at a b; exact eq_zero_of_mulVec g (h.nozero _ a b)
  · intro v a b; rw [adj_pb, qf_pb] at a b; exact eq_zero_of_mulVec (tr g⁻¹) (h.nodual _ a b)

theorem adj_adj {A : Mat3 ℤ} (h : A.det = 1) : A.adjugate.adjugate = A := by
  rw [adjugate_adjugate _ (by simp), h]; simp

theorem unimod_adj {A : Mat3 ℤ} (h : Unimod A) : Unimod A.adjugate :=
  ⟨by rw [adjugate_transpose, h.1], by rw [det_adjugate, h.2]; simp⟩

theorem Pr.dual {f : ℤ → ℤ} {A B : Mat3 ℤ} (h : Pr f A B) : Pr f B.adjugate A.adjugate :=
  ⟨unimod_adj h.ub, unimod_adj h.ua, fun x => by rw [pen_adj h.ua.2 h.ub.2, h.pen],
    fun v a b => h.nodual v b a, fun v a b => by
      rw [adj_adj h.ub.2] at a; rw [adj_adj h.ua.2] at b; exact h.nozero v b a⟩

theorem unimod_std (b : Bool) : Unimod (std b) := by
  cases b
  · exact ⟨transpose_one, det_one⟩
  · exact ⟨tr_J, det_J⟩

theorem adj_std (b : Bool) : (std b).adjugate = std b := by
  cases b
  · exact adjugate_one
  · change (J : Mat3 ℤ).adjugate = J
    rw [adjugate_fin_three]; ext i j; fin_cases i <;> fin_cases j <;> simp [J]

theorem zm_adj (A : Mat3 ℤ) : zm A.adjugate = (zm A).adjugate :=
  (adjugate_mmap (Int.castRingHom ℝ) A).symm

theorem zm_symm {A : Mat3 ℤ} (h : Aᵀ = A) : (zm A)ᵀ = zm A := by rw [← zm_tr, h]

theorem det_zm_one {A : Mat3 ℤ} (h : A.det = 1) : (zm A).det = 1 := by rw [det_zm, h]; simp

/-- The transpose of an isometry is an isometry. -/
theorem iso_tr {b : Bool} {g : GZ} (h : pb (mat g) (std b) = std b) :
    pb (mat (tr g)) (std b) = std b := by
  have := adj_pb g (std b)
  rw [h, adj_std] at this
  have := pb_inv_of (g := tr g⁻¹) this.symm
  rwa [tr_inv, inv_inv] at this

theorem iso_rv (b : Bool) : pb (mat rv) (std b) = std b := by
  cases b
  · rw [std_false]; ext i j; rw [pb_apply]
    fin_cases i <;> fin_cases j <;> simp [rv, J, Fin.sum_univ_three, Matrix.one_apply]
  · exact pb_rv

/-! ### One side in the cusp -/

/-- The translates attached to a reduction. -/
def Rdc.tr' {C : ℝ} {b : Bool} {W : SL} (R : Rdc C b W) (i : ℕ) : GZ := R.δ * un3 (i : ℤ)

theorem Rdc.iso' {C : ℝ} {b : Bool} {W : SL} (R : Rdc C b W) {i : ℕ} (hi : i < 2 ^ R.k) :
    pb (mat (R.tr' i)) (std b) = std b := by
  rw [Rdc.tr', pb_mul, R.iso]
  rcases R.ind with h | rfl
  · obtain rfl : i = 0 := by rw [h] at hi; exact Nat.lt_one_iff.1 hi
    rw [Nat.cast_zero, un3_zero, mat_one, pb_one]
  · exact pb_un3 _

theorem Rdc.tr'_inj {C : ℝ} {b : Bool} {W : SL} (R : Rdc C b W) :
    Function.Injective R.tr' := fun i j h => by
  have := congrArg (fun g => mat g 0 1) (mul_left_cancel h)
  simpa [un3, mat_ut] using this

theorem Rdc.prJ {C : ℝ} {b : Bool} {W : SL} (R : Rdc C b W) {f : ℤ → ℤ} {B : Mat3 ℤ}
    (h : Pr f (std b) B) (hk : R.k ≠ 0) {i : ℕ} (hi : i < 2 ^ R.k) :
    Pr f J (pb (mat (R.tr' i)) B) := by
  have h' := h.pb (R.tr' i)
  have e : std b = J := by rw [R.ind.resolve_left hk]; rfl
  rwa [R.iso' hi, e] at h'

/-- The translates of one side of a pair. -/
structure Side (Y : ℝ) (f : ℤ → ℤ) where
  k : ℕ
  M : ℕ → Mat3 ℤ
  pen : k ≠ 0 → ∀ i < 2 ^ k, ∀ x, pen J (M i) x = f x
  cusp : k ≠ 0 → ∀ i < 2 ^ k, InCusp 1 Y (2 ^ k) (M i)
  inj : ∀ i < 2 ^ k, ∀ j < 2 ^ k, M i = M j → i = j

theorem free_un3 {M : Mat3 ℤ} (hM : M 0 0 ≠ 0) {t : ℤ} (h : pb (mat (un3 t)) M = M) : t = 0 := by
  have := congrFun (congrFun h 0) 1
  simp [pb_apply, un3, mat_ut, Fin.sum_univ_three] at this
  exact this.resolve_left hM

theorem ne_zero_of_pr {f : ℤ → ℤ} {M : Mat3 ℤ} (h : Pr f J M) :
    M 0 0 ≠ 0 ∧ M 0 0 * M 1 1 - M 0 1 ^ 2 ≠ 0 := by
  constructor
  · intro e
    have := h.nozero ![1, 0, 0] (by simp [qf, J, mulVec, dotProduct, Fin.sum_univ_three])
      (by simpa [qf, mulVec, dotProduct, Fin.sum_univ_three] using e)
    simpa using congrFun this 0
  · intro e
    have a1 : (J : Mat3 ℤ).adjugate = J := adj_std true
    have := h.nodual ![0, 0, 1]
      (by rw [a1]; simp [qf, J, mulVec, dotProduct, Fin.sum_univ_three])
      (by simpa [qf, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three,
        symm_apply h.ub.1 0 1, ← sq] using e)
    simpa using congrFun this 2

theorem cusp_entry {V : SL} {k : ℕ} {C c : ℝ} {d : Vec3 ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hd : ∀ i, |d i| ≤ c) (hV : Bnd C (mat (V * dk k))) (i j : Fin 3) :
    |pb (mat V) (diagonal d) i j| * (sc k i * sc k j) ≤ 12 * c * C ^ 2 := by
  have g : ∀ i, gm V i i ≤ (2 * C / sc k i) ^ 2 := fun i => by
    have := gm_le_of_bnd hV i
    rw [gm_mul_diag (mat_dk k)] at this
    rw [div_pow, le_div_iff₀ (pow_pos (sc_pos k i) 2)]; nlinarith
  have pi := sc_pos k i; have pj := sc_pos k j
  have := pb_diag_le hc hd i j (by positivity) (by positivity) (g i) (g j)
  calc _ ≤ 3 * (c * (2 * C / sc k i) * (2 * C / sc k j)) * (sc k i * sc k j) := by gcongr
    _ = 12 * c * C ^ 2 := by field_simp; ring

theorem inCusp_of {f : ℤ → ℤ} {M : Mat3 ℤ} (h : Pr f J M) {Y T : ℝ} (hT : 0 < T)
    (b00 : |(M 0 0 : ℝ)| * (T * T) ≤ Y) (b01 : |(M 0 1 : ℝ)| * (T * 1) ≤ Y)
    (b11 : |(M 1 1 : ℝ)| * (1 * 1) ≤ Y) (b02 : |(M 0 2 : ℝ)| * (T * T⁻¹) ≤ Y)
    (b12 : |(M 1 2 : ℝ)| * (1 * T⁻¹) ≤ Y) : InCusp 1 Y T M := by
  rw [mul_inv_cancel₀ hT.ne'] at b02
  rw [one_mul, ← div_eq_mul_inv, div_le_iff₀ hT] at b12
  exact ⟨h.ub.1, h.ub.2, (ne_zero_of_pr h).1, (ne_zero_of_pr h).2, by rwa [sq], by simpa using b01,
    by simpa using b11, by simpa using b02, b12⟩

/-- The side of the pair `(std b, B)` in the majorant `W`. -/
def mkSide {C c Y : ℝ} {f : ℤ → ℤ} {b : Bool} {B : Mat3 ℤ} {W : SL} {d : Vec3 ℝ}
    (h : Pr f (std b) B) (R : Rdc C b W) (hC : 0 ≤ C) (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c)
    (hY : 12 * c * C ^ 2 ≤ Y) (hB : zm B = pb (mat W) (diagonal d)) : Side Y f where
  k := R.k
  M i := pb (mat (R.tr' i)) B
  pen hk i hi x := (R.prJ h hk hi).pen x
  cusp hk i hi := by
    have h' := R.prJ h hk hi
    have e : ∀ l m, |((pb (mat (R.tr' i)) B l m : ℤ) : ℝ)| * (sc R.k l * sc R.k m) ≤ Y :=
      fun l m => by
        rw [← zm_apply, zm_pb, hB, pb_pb]
        exact (cusp_entry hC hc hd (R.bnd i hi) l m).trans hY
    exact inCusp_of h' (by positivity) (e 0 0) (e 0 1) (e 1 1) (e 0 2) (e 1 2)
  inj i hi j hj e := by
    by_cases hk : R.k = 0
    · rw [hk] at hi hj; simp at hi hj; omega
    have h' := R.prJ h hk hi
    have : R.tr' j = R.tr' i * un3 ((j : ℤ) - i) := by
      rw [Rdc.tr', Rdc.tr', mul_assoc, ← un3_add]; congr 2; ring
    rw [this, pb_mul] at e
    have := free_un3 (ne_zero_of_pr h').1 e.symm
    omega

end

end CubicKernel.Forms.B
