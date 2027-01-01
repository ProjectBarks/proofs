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
public import CubicKernel.BadBound.Pair

@[expose] public section

/-! # The translates of one member in its cell -/

set_option linter.all false

namespace CubicKernel.Forms.B

open Matrix CubicKernel.Layers
open CubicKernel.Core (cub fB fC InRegion)
open CubicKernel.Core.BB hiding pb qf

noncomputable section

/-- The data attached to one member. -/
structure Pt (R Y X : ℝ) (Φ : Bool → Bool → GZ → Prop) (f : ℤ → ℤ) where
  a : Bool
  b : Bool
  A : Side Y f
  B : Side Y f
  z : ℕ → ℕ → GZ
  adm : ∀ i < 2 ^ A.k, ∀ j < 2 ^ B.k, Φ a b (z i j)
  cell : ∀ i < 2 ^ A.k, ∀ j < 2 ^ B.k,
    InCell R X (mat (dk B.k)) (mat (dk A.k)⁻¹) (zm (mat (z i j)))
  pen : ∀ i < 2 ^ A.k, ∀ j < 2 ^ B.k, ∀ x, pen (std a) (pb (mat (z i j)) (std b)) x = f x
  inj : ∀ i < 2 ^ A.k, ∀ j < 2 ^ B.k, ∀ i' < 2 ^ A.k, ∀ j' < 2 ^ B.k, z i j = z i' j' →
    i = i' ∧ j = j'

/-! ### Diagonal helpers -/

theorem prod_inv {s : Vec3 ℝ} (h : s 0 * s 1 * s 2 = 1) : (s 0)⁻¹ * (s 1)⁻¹ * (s 2)⁻¹ = 1 := by
  rw [← mul_inv, ← mul_inv, h, inv_one]

theorem ne_of_prod {s : Vec3 ℝ} (h : s 0 * s 1 * s 2 = 1) : ∀ i, s i ≠ 0 := by
  have : s 0 * s 1 * s 2 ≠ 0 := by rw [h]; exact one_ne_zero
  simp only [ne_eq, mul_eq_zero, not_or] at this
  exact fin3 this.1.1 this.1.2 this.2

theorem dg3_inv' {s : Vec3 ℝ} (h : s 0 * s 1 * s 2 = 1) :
    (dg3 s)⁻¹ = dg3 fun i => (s i)⁻¹ :=
  dg3_inv h fun i => mul_inv_cancel₀ (ne_of_prod h i)

theorem adj_diag' {d e : Vec3 ℝ} (h : d 0 * d 1 * d 2 = 1) (he : ∀ i, d i * e i = 1) :
    (diagonal d).adjugate = diagonal e := by
  have h1 : diagonal d * diagonal e = 1 := by rw [diagonal_mul_diagonal]; simp [he]
  have h2 : (diagonal d).adjugate * diagonal d = 1 := by
    rw [adjugate_mul, det_diag3, h, one_smul]
  rw [← Matrix.mul_one (diagonal d).adjugate, ← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]

theorem prod_of_pb {F : SL} {A : Mat3 ℝ} {d : Vec3 ℝ} (hA : A.det = 1)
    (h : pb (mat F) A = diagonal d) : d 0 * d 1 * d 2 = 1 := by
  rw [← det_diag3, ← h, det_pb, hA]

theorem pb_dual (F : SL) (A : Mat3 ℝ) : pb (mat (tr F⁻¹)) A.adjugate = (pb (mat F) A).adjugate :=
  (adj_pb F A).symm

theorem tr_tr {R : Type*} [CommRing R] (g : SL3 R) : tr (tr g) = g := rfl

theorem tr_inv_tr (g : SL) : (tr g)⁻¹ = tr g⁻¹ := (tr_inv g).symm

theorem dual_frame {G : SL} {A A' D D' : Mat3 ℝ} (hA : A.adjugate = A') (h : pb (mat G) A = D)
    (hD : D.adjugate = D') : A' = pb (mat (tr G)) D' := by
  have e : pb (mat (tr G)⁻¹) A' = D' := by rw [tr_inv_tr, ← hA, pb_dual, h, hD]
  rw [← e, pb_cancel_inv]

/-! ### The two frames -/

/-- Frames of both sides of `(std a, pb γ (std b))`. -/
theorem exists_frames {X : ℝ} {a b : Bool} {γ : GZ} {r s σ : Vec3 ℝ} (hr : Roots X r s σ)
    (hp : ∀ x : ℝ, pen (zm (std a)) (zm (pb (mat γ) (std b))) x =
      (x - r 0) * (x - r 1) * (x - r 2)) :
    ∃ (W G : SL) (ε ε' : Vec3 ℝ), Sg ε ∧ Sg ε' ∧ zr γ = G * dg3 s * W ∧
      zm (std a) = pb (mat W) (diagonal ε) ∧
      zm (pb (mat γ) (std b)) = pb (mat W) (diagonal fun i => ε i * r i) ∧
      zm (std b) = pb (mat (tr G)) (diagonal ε') ∧
      zm (pb (mat (tr γ)) (std a)) = pb (mat (tr G)) (diagonal fun i => ε' i * r i) := by
  have ua := unimod_std a; have ub := unimod_std b
  obtain ⟨F, ε, hε, h1, h2⟩ := exists_frame (zm_symm ua.1) (zm_symm (unimod_pb ub γ).1)
    (det_zm_one ua.2) hr.inj (fin3 (P := fun i => pen _ _ (r i) = 0) (by simp [hp])
      (by simp [hp]) (by simp [hp]))
  have hs := hr.prod
  have hsi := prod_inv hs
  have hne := ne_of_prod hs
  set G := zr γ * F * dg3 fun i => (s i)⁻¹ with hG
  have h3 : pb (mat G) (zm (std b)) = diagonal fun i => ε i * σ i := by
    rw [hG, pb_mul, pb_mul, zr_eq, ← zm_pb, h2, mat_dg3 hsi, pb_diag_diag]
    congr 1; ext i
    have := hne i
    rw [inv_pow, hr.sq, ← div_eq_mul_inv, div_eq_iff (by rw [← hr.sq]; positivity)]
    linear_combination (-ε i * r i) * hr.sg.sq i
  have h4 : pb (mat G) (zm (pb (mat γ⁻¹) (std a))) = diagonal fun i => ε i * (s i)⁻¹ ^ 2 := by
    rw [hG, pb_mul, pb_mul, zr_eq, ← zm_pb, pb_cancel_inv, h1, mat_dg3 hsi, pb_diag_diag]
  have h5 : (zm (std b)).adjugate = zm (std b) := by rw [← zm_adj, adj_std]
  have h6 : (zm (pb (mat γ⁻¹) (std a))).adjugate = zm (pb (mat (tr γ)) (std a)) := by
    rw [← zm_adj, adj_pb, inv_inv, adj_std]; rfl
  have hε' := hε.mul hr.sg
  refine ⟨F⁻¹, G, ε, fun i => ε i * σ i, hε, hε', ?_, (pb_inv_of h1).symm, (pb_inv_of h2).symm,
    ?_, ?_⟩
  · rw [hG, ← dg3_inv' hs, inv_mul_cancel_right, mul_inv_cancel_right]
  · exact dual_frame h5 h3 (adj_diag hε' (prod_of_pb (det_zm_one ub.2) h3))
  · refine dual_frame h6 h4 (adj_diag' (prod_of_pb (det_zm_one (unimod_pb ua _).2) h4) fun i => ?_)
    have := hne i
    rw [inv_pow]
    field_simp
    rw [hr.sq]; linear_combination (σ i * r i) * hε.sq i

/-! ### The cell -/

theorem tr_dk (k : ℕ) : tr (dk k) = dk k := tr_dg3 (sc_prod k)

theorem bnd_rv : Bnd 1 (mat (rv : SL)) := fun i j => by
  change |(J : Mat3 ℝ) i j| ≤ 1
  fin_cases i <;> fin_cases j <;> simp [J]

theorem left_eq (G D : SL) (l : ℕ) : (dk l)⁻¹ * (rv * tr D) * G = rv * tr (tr G * D * dk l) := by
  have : (dk l)⁻¹ * rv = rv * dk l := by
    conv_rhs => rw [← rv_dk l]
    rw [← mul_assoc, ← mul_assoc, rv_mul_rv, one_mul]
  rw [tr_mul, tr_mul, tr_tr, tr_dk, ← mul_assoc, this]; simp only [mul_assoc]

theorem inCell_of {X C : ℝ} {G W D D' : SL} {s q : Vec3 ℝ} {k l : ℕ}
    (hs : s 0 * s 1 * s 2 = 1) (hq : q 0 * q 1 * q 2 = 1) (hq4 : ∀ i, |q i| ≤ 4)
    (hqs : ∀ i, dr X i * q i = s i) (h1 : Bnd C (mat (tr G * D' * dk l)))
    (h2 : Bnd C (mat (W * D * dk k))) :
    InCell (3 * (4 * C) + 3 * (1 * C)) X (mat (dk l)) (mat (dk k)⁻¹)
      (mat (rv * tr D' * (G * dg3 s * W) * D)) := by
  have hd : dr X 0 * dr X 1 * dr X 2 = 1 := by
    rw [← hqs, ← hqs, ← hqs] at hs
    linear_combination hs - (dr X 0 * dr X 1 * dr X 2) * hq
  have hS : dg3 s = dg3 (dr X) * dg3 q := by rw [dg3_mul hd hq]; congr 1; ext i; exact (hqs i).symm
  have p1 : 0 ≤ 3 * (4 * C) := by
    have := (abs_nonneg _).trans (h1 0 0); positivity
  have p2 : 0 ≤ 3 * (1 * C) := by
    have := (abs_nonneg _).trans (h1 0 0); positivity
  refine ⟨mat ((dk l)⁻¹ * (rv * tr D') * G), mat (dg3 q * (W * D * dk k)), det_mat _, det_mat _,
    ?_, ?_, ?_⟩
  · rw [left_eq]; exact bnd_mono (bnd_mul bnd_rv (bnd_tr h1)) (by linarith)
  · rw [mat_mul, mat_dg3 hq]
    exact bnd_mono (bnd_mul (bnd_diag (by norm_num) hq4) h2) (by linarith)
  · have e : rv * tr D' * (G * dg3 s * W) * D =
        dk l * ((dk l)⁻¹ * (rv * tr D') * G) * dg3 (dr X) * (dg3 q * (W * D * dk k)) *
          (dk k)⁻¹ := by
      rw [hS]; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    rw [e, dref_eq, ← mat_dg3 hd]; rfl

/-! ### Construction -/

/-- The dual second form. -/
def dB (a : Bool) (γ : GZ) : Mat3 ℤ := pb (mat (tr γ)) (std a)

theorem pr_dual {f : ℤ → ℤ} {a b : Bool} {γ : GZ} (h : Pr f (std a) (pb (mat γ) (std b))) :
    Pr f (std b) (dB a γ) := by
  have := (h.pb γ⁻¹).dual
  rw [pb_inv_cancel, adj_std, adj_pb, adj_std, inv_inv] at this
  exact this

theorem exists_pt {X C : ℝ} (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hR : ∀ (b : Bool) (W : SL), Maj (std b) W → Nonempty (Rdc C b W))
    {Φ : Bool → Bool → GZ → Prop} {f : ℤ → ℤ} {a b : Bool} {γ : GZ}
    (h : Pr f (std a) (pb (mat γ) (std b)))
    (hΦ : ∀ g γ' : GZ, pb (mat g) (std a) = std a →
      pb (mat γ') (std b) = pb (mat g) (pb (mat γ) (std b)) → Φ a b γ')
    {r s σ : Vec3 ℝ} (hr : Roots X r s σ)
    (hp : ∀ x : ℝ, pen (zm (std a)) (zm (pb (mat γ) (std b))) x =
      (x - r 0) * (x - r 1) * (x - r 2)) :
    Nonempty (Pt (3 * (4 * C) + 3 * (1 * C)) (48 * C ^ 2 * X + X) X Φ f) := by
  obtain ⟨W, G, ε, ε', hε, hε', hγ, e1, e2, e3, e4⟩ := exists_frames hr hp
  obtain ⟨R⟩ := hR a W ⟨ε, hε, e1⟩
  obtain ⟨R'⟩ := hR b (tr G) ⟨ε', hε', e3⟩
  obtain ⟨q, hq, hq4, hqs⟩ := hr.ratio
  have hc : 0 ≤ 4 * X := by positivity
  have hY : 12 * (4 * X) * C ^ 2 ≤ 48 * C ^ 2 * X + X := by linarith
  let A := mkSide h R hC hc (fun i => (hε.abs_mul i _).le.trans (hr.le i)) hY e2
  let B := mkSide (pr_dual h) R' hC hc (fun i => (hε'.abs_mul i _).le.trans (hr.le i)) hY e4
  have hz : ∀ i, ∀ j < 2 ^ R'.k, pb (mat (rv * tr (R'.tr' j) * γ * R.tr' i)) (std b) =
      pb (mat (R.tr' i)) (pb (mat γ) (std b)) := fun i j hj => by
    rw [pb_mul, pb_mul, pb_mul, iso_rv, iso_tr (R'.iso' hj)]
  have hpr : ∀ i < 2 ^ R.k, ∀ j < 2 ^ R'.k,
      Pr f (std a) (pb (mat (rv * tr (R'.tr' j) * γ * R.tr' i)) (std b)) := fun i hi j hj => by
    have := h.pb (R.tr' i); rwa [R.iso' hi, ← hz i j hj] at this
  refine ⟨⟨a, b, A, B, fun i j => rv * tr (R'.tr' j) * γ * R.tr' i,
    fun i hi j hj => hΦ _ _ (R.iso' hi) (hz i j hj), fun i hi j hj => ?_,
    fun i hi j hj => (hpr i hi j hj).pen, fun i hi j hj i' hi' j' hj' e => ?_⟩⟩
  · rw [← zr_eq, map_mul, map_mul, map_mul, zr_rv, zr_tr, hγ]
    exact inCell_of hr.prod hq hq4 hqs (R'.bnd j hj) (R.bnd i hi)
  · obtain rfl : i = i' := A.inj i hi i' hi' (by
      change pb _ _ = pb _ _
      rw [← hz i j hj, ← hz i' j' hj', e])
    exact ⟨rfl, R'.tr'_inj (congrArg tr (mul_left_cancel (mul_right_cancel (mul_right_cancel e))))⟩

end

end CubicKernel.Forms.B
