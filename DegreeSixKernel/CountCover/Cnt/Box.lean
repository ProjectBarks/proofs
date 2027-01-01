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
public import DegreeSixKernel.CountCover.Cnt.Coord
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The count in the box of one cell

This is the heart of the proof of Proposition 18: for fixed scales `κ` of the six
coordinates, the number of admissible points is bounded through `Cubes.card_le_of_cubes`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CountCover.Cnt

open Matrix hiding J
open CountCover.Sg Finset

noncomputable section
/-- The normalized spectrum and frame of a point. -/
structure Pt where
  l : ℝ
  a : ℝ
  b : ℝ
  F : SL

/-- The data attached to the point `x` are correct and the frame is bounded by `C`. -/
structure Pt.Ok (C : ℝ) (κ : V6 ℝ) (x : V6 ℤ) (p : Pt) : Prop where
  frm : Frm (sym (nm κ x)) p.l p.a p.b p.F
  spec : Spec p.l p.a p.b
  bnd : Bnd C (mat p.F)
  bnd' : Bnd C (mat p.F⁻¹)

/-- The scales of one cell. -/
structure Scales (H θ : ℝ) (κ : V6 ℝ) : Prop where
  hH : 0 < H
  hθ : 1 ≤ θ
  pos : ∀ k, 0 < κ k
  le : ∀ k, H * κ k ≤ θ
  ge : ∀ k, 1 ≤ θ * (H * κ k)
  prod : ∏ k, κ k = 1 / H ^ 6

variable {C H θ : ℝ} {κ : V6 ℝ} {x y : V6 ℤ} {p q : Pt}

theorem Pt.Ok.bnd_nm (h : p.Ok C κ x) : Bnd (27 * C ^ 2) (sym (nm κ x)) := by
  rw [h.frm.eq]; exact bnd_mono (bnd_pb h.bnd' (bnd_mdl h.spec)) (le_of_eq (by ring))

theorem Pt.Ok.mem (h : p.Ok C κ x) (hκ : ∀ k, 0 < κ k) :
    x ∈ Slab.rbox (blo κ (27 * C ^ 2)) (blen κ (27 * C ^ 2)) := mem_box hκ h.bnd_nm

/-- The eigenvector. -/
def Pt.ev (p : Pt) : Vec3 ℝ := c0 (mat p.F)

/-- The gradient of the real eigenvalue. -/
def gr (H : ℝ) (κ : V6 ℝ) (p : Pt) : V6 ℝ := fun k => -(H * κ k * pr (rk p.ev) k)

theorem bnd_rk {c : ℝ} {u v : Vec3 ℝ} (hu : ∀ i, |u i| ≤ c) (hv : ∀ i, |v i| ≤ c) :
    Bnd (c ^ 2) (vecMulVec u v) := fun i j => by
  rw [sq]; exact abs_mul_le' (hu i) (hv j)

theorem gr_le (hs : Scales H θ κ) (h : p.Ok C κ x) (k : Fin 6) : |gr H κ p k| ≤ 2 * C ^ 2 * θ := by
  have h0 : 0 < H * κ k := mul_pos hs.hH (hs.pos k)
  rw [gr, abs_neg, mul_comm (2 * C ^ 2)]
  exact abs_mul_le' (by rw [abs_of_pos h0]; exact hs.le k) (pr_le (bnd_rk (c := C)
    (u := p.ev) (v := p.ev) (fun i => h.bnd i 0) (fun i => h.bnd i 0)) k)

theorem linZ_gr (p : Pt) (x y : V6 ℤ) :
    Disc.linZ (gr H κ p) (y - x) = -(H * bf (sym (nm κ y) - sym (nm κ x)) p.ev p.ev) := by
  rw [sym_sub, bf_sym, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [gr, nm, rk, Pi.sub_apply]; push_cast; ring

theorem bnd_diff {L d : ℝ} (hs : Scales H θ κ) (hd : θ * L ≤ d * H)
    (h : ∀ i, |(y i : ℝ) - x i| ≤ L) : Bnd d (sym (nm κ y) - sym (nm κ x)) := by
  rw [sym_sub]; refine bnd_sym fun k => ?_
  rw [nm, nm, ← mul_sub, abs_mul, abs_of_pos (hs.pos k)]
  have hL : 0 ≤ L := (abs_nonneg _).trans (h k)
  refine le_of_mul_le_mul_right ?_ hs.hH
  calc κ k * |(y k : ℝ) - x k| * H ≤ κ k * L * H := by
        have := hs.pos k; have := hs.hH; gcongr; exact h k
    _ = H * κ k * L := by ring
    _ ≤ θ * L := by gcongr; exact hs.le k
    _ ≤ _ := hd

/-- Perturbation between nearby points. -/
theorem near {d : ℝ} (hs : Scales H θ κ) (h : p.Ok C κ x) (h' : q.Ok C κ y)
    (hd : 9 * (C ^ 2 * d) ≤ 1 / 1000) (hV : Bnd d (sym (nm κ y) - sym (nm κ x))) :
    |H * q.l - (H * p.l + Disc.linZ (gr H κ p) (y - x))| ≤ H * (100 * (9 * (C ^ 2 * d)) ^ 2) ∧
      Bnd (9 * (C ^ 2 * (50 * (9 * (C ^ 2 * d))))) (rk q.ev - rk p.ev) := by
  obtain ⟨k1, k2⟩ := pert h.frm h'.frm h.spec h'.spec hd (bnd_pb h.bnd hV)
  refine ⟨?_, rk_out h.bnd k2⟩
  rw [linZ_gr, show H * q.l - (H * p.l + -(H * bf _ p.ev p.ev)) =
    H * (q.l - (p.l - bf (sym (nm κ y) - sym (nm κ x)) (c0 (mat p.F)) (c0 (mat p.F)))) by
      rw [Pt.ev]; ring, abs_mul, abs_of_pos hs.hH]
  exact mul_le_mul_of_nonneg_left k1 hs.hH.le

theorem pr_rk (v : Vec3 ℝ) (k : Fin 6) : pr (rk v) k = wt k * (v (ix k) * v (jx k)) := by
  simp only [pr, rk_apply]; ring

theorem one_le_wt (k : Fin 6) : (1 : ℝ) ≤ wt k := by fin_cases k <;> norm_num [wt]

theorem bnd_rk_sub {u v : Vec3 ℝ} {c : ℝ}
    (h : ∀ k, |u (ix k) * u (jx k) - v (ix k) * v (jx k)| ≤ c) : Bnd c (rk u - rk v) := by
  have s : ∀ w : Vec3 ℝ, (rk w)ᵀ = rk w := fun w => by ext i j; exact mul_comm _ _
  rw [← sym_co (M := rk u - rk v) (by rw [transpose_sub, s, s])]
  exact bnd_sym h

/-- Nearby gradients give nearby eigenvectors. -/
theorem close_of_gr {ν ρ : ℝ} {z : V6 ℤ} (hs : Scales H θ κ) (hν : 1 ≤ ν)
    (h1 : ∀ i, |ν * gr H κ p i - z i| ≤ ρ) (h2 : ∀ i, |ν * gr H κ q i - z i| ≤ ρ) :
    Bnd (2 * ρ * θ) (rk p.ev - rk q.ev) := by
  refine bnd_rk_sub fun k => ?_
  have h0 : 0 < H * κ k := mul_pos hs.hH (hs.pos k)
  have g : |gr H κ p k - gr H κ q k| ≤ 2 * ρ := by
    have : |ν * (gr H κ p k - gr H κ q k)| ≤ 2 * ρ := by
      rw [abs_le]; constructor <;> linarith [abs_le.1 (h1 k), abs_le.1 (h2 k)]
    rw [abs_mul, abs_of_pos (by linarith : 0 < ν)] at this
    nlinarith [abs_nonneg (gr H κ p k - gr H κ q k)]
  rw [show gr H κ p k - gr H κ q k = -(H * κ k * wt k *
    (p.ev (ix k) * p.ev (jx k) - q.ev (ix k) * q.ev (jx k))) by rw [gr, gr, pr_rk, pr_rk]; ring,
    abs_neg, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by linarith [one_le_wt k])] at g
  set e := |p.ev (ix k) * p.ev (jx k) - q.ev (ix k) * q.ev (jx k)|
  have e0 : 0 ≤ e := abs_nonneg _
  have g2 : H * κ k * e ≤ 2 * ρ := le_trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h0.le (one_le_wt k)) e0) g
  have θ0 : 0 ≤ θ := by linarith [hs.hθ]
  calc e ≤ θ * (H * κ k) * e := le_mul_of_one_le_left e0 (hs.ge k)
    _ = θ * (H * κ k * e) := by ring
    _ ≤ θ * (2 * ρ) := by gcongr
    _ = _ := by ring

theorem bnd_trans {c d : ℝ} {A B E : Mat3 ℝ} (h1 : Bnd c (A - B)) (h2 : Bnd d (B - E)) :
    Bnd (c + d) (A - E) := fun i j => by
  have := (abs_add_le _ _).trans (add_le_add (h1 i j) (h2 i j))
  simpa using this

/-! ### The slab forms -/

/-- The entry `(a, 0)` of `pb F (sym (nm κ x))` as a linear form in `x`. -/
def sf (κ : V6 ℝ) (F : SL) (a : Fin 3) : V6 ℝ :=
  fun k => pr (vecMulVec (cl (mat F) a) (cl (mat F) 0)) k * κ k

theorem lf_sf (F : SL) (a : Fin 3) (x : V6 ℤ) :
    Slab.lf (sf κ F a) x = pb (mat F) (sym (nm κ x)) a 0 := by
  rw [pb_sym]; exact sum_congr rfl fun k _ => by rw [sf, nm, mul_assoc]

/-- The symmetric matrix unit. -/
def eu (a : Fin 3) : Mat3 ℝ := of fun i j => if (i = a ∧ j = 0) ∨ (i = 0 ∧ j = a) then 1 else 0

theorem eu_tr (a : Fin 3) : (eu a)ᵀ = eu a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> rfl

/-- A right inverse of the slab forms. -/
def sv (κ : V6 ℝ) (F : SL) (a : Fin 3) : V6 ℝ := fun k => co (pb (mat F⁻¹) (eu a)) k / κ k

theorem sf_sv (hκ : ∀ k, 0 < κ k) (F : SL) (a b : Fin 3) :
    ∑ k, sf κ F a k * sv κ F b k = eu b a 0 := by
  rw [← pb_cancel_inv F (eu b), ← sym_co (pb_tr (eu_tr b) (mat F⁻¹)), pb_sym]
  refine sum_congr rfl fun k _ => ?_
  rw [sf, sv]; have := (hκ k).ne'; field_simp

theorem sf_le (h : p.Ok C κ x) (hC : 1 ≤ C) (hs : Scales H θ κ) (hκ1 : ∀ k, κ k ≤ 1)
    (a : Fin 3) (k : Fin 6) : |sf κ p.F a k| * blen κ (27 * C ^ 2) k ≤ 120 * C ^ 4 := by
  have h1 := pr_le (bnd_rk (c := C) (u := cl (mat p.F) a) (v := cl (mat p.F) 0)
    (fun i => h.bnd i a) (fun i => h.bnd i 0)) k
  have h2 := blen_le (B := 27 * C ^ 2) hs.pos (by positivity) k
  have h3 : κ k * blen κ (27 * C ^ 2) k ≤ 60 * C ^ 2 := by nlinarith [hκ1 k]
  rw [sf, abs_mul, abs_of_pos (hs.pos k), mul_assoc]
  calc _ ≤ 2 * C ^ 2 * (60 * C ^ 2) := by
        have := hs.pos k; gcongr
    _ = _ := by ring

theorem sv_le (h : p.Ok C κ x) (hC : 1 ≤ C) (hs : Scales H θ κ)
    (a : Fin 3) (k : Fin 6) : |sv κ p.F a k| ≤ 120 * C ^ 4 * blen κ (27 * C ^ 2) k := by
  have he : Bnd 1 (eu a) := fun i j => by simp only [eu, of_apply]; split_ifs <;> simp
  have h1 : |co (pb (mat p.F⁻¹) (eu a)) k| ≤ 9 * (C ^ 2 * 1) := bnd_pb h.bnd' he _ _
  have h2 := le_blen (B := 27 * C ^ 2) hs.pos k
  rw [sv, abs_div, abs_of_pos (hs.pos k), div_le_iff₀ (hs.pos k)]
  have c2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have c4 : 1 ≤ 120 * C ^ 4 := by nlinarith
  nlinarith

end

end CountCover.Cnt
end
