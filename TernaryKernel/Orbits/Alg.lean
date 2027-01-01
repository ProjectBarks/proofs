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

public import TernaryKernel.Witness.Orders
public import TernaryKernel.Witness.Inv

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # The quaternion algebra `D = (-δ, -b₁b₂)` and the matrices attached to its elements -/

section Alg

variable {R : Type} [CommRing R] {δ b₁ b₂ : ℕ}

variable (R δ b₁ b₂) in
/-- `D = K + K j`, `j² = -b₁b₂`. -/
abbrev DQ : Type := QuaternionAlgebra R (-(δ : R)) 0 (-((b₁ : R) * b₂))

variable (R δ b₁ b₂) in
/-- The form `⟨1, b₁, b₂⟩`. -/
def frm : Form (QA R δ) := ⟨cjQ, cjQ_cjQ, b₁, b₂, map_natCast _ _, map_natCast _ _⟩

@[simp] theorem frm_τ : (frm R δ b₁ b₂).τ = cjQ := rfl
@[simp] theorem frm_b₁ : (frm R δ b₁ b₂).b₁ = b₁ := rfl
@[simp] theorem frm_b₂ : (frm R δ b₁ b₂).b₂ = b₂ := rfl

theorem inSU_iff {A : M3 (QA R δ)} : (frm R δ b₁ b₂).InSU A ↔
    A.det = 1 ∧ Aᵀ * gram b₁ b₂ * A.map cjQ = gram b₁ b₂ := by
  rw [Form.InSU, Form.Iso, Form.J_eq]; rfl

/-- The element of `SU` with matrix `A`. -/
def toSU (A : M3 (QA R δ)) (h : (frm R δ b₁ b₂).InSU A) : SUq R δ b₁ b₂ :=
  mkSU A h.1 (inSU_iff.1 h).2

@[simp] theorem mat_toSU (A : M3 (QA R δ)) (h : (frm R δ b₁ b₂).InSU A) : mat (toSU A h) = A := rfl

theorem inSU_mat (g : SUq R δ b₁ b₂) : (frm R δ b₁ b₂).InSU (mat g) :=
  inSU_iff.2 ⟨det_mat g, iso_mat g⟩

theorem isH_mat {g : SUq R δ b₁ b₂} (h : InH (mat g)) : (frm R δ b₁ b₂).IsH (mat g) :=
  ⟨inSU_mat g, h⟩

theorem half_eq : (halfTurn : M3 R) = half := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [halfTurn, half]

/-- Scalars in `K`. -/
def sc (r : R) : QA R δ := ⟨r, 0⟩

@[simp] theorem sc_re (r : R) : (sc r : QA R δ).re = r := rfl
@[simp] theorem sc_im (r : R) : (sc r : QA R δ).im = 0 := rfl
@[simp] theorem cj_sc (r : R) : cjQ (sc r : QA R δ) = sc r := by ext <;> simp
theorem sc_mul_sc (r s : R) : (sc r * sc s : QA R δ) = sc (r * s) := by ext <;> simp
@[simp] theorem sc_one : (sc 1 : QA R δ) = 1 := rfl
@[simp] theorem sc_zero : (sc 0 : QA R δ) = 0 := rfl
@[simp] theorem sc_sub (r s : R) : (sc (r - s) : QA R δ) = sc r - sc s := by ext <;> simp
theorem sc_natCast (n : ℕ) : (sc (n : R) : QA R δ) = n := by ext <;> simp
@[simp] theorem sc_mul (r s : R) : (sc (r * s) : QA R δ) = sc r * sc s := (sc_mul_sc r s).symm
@[simp] theorem sc_pow (r : R) (n : ℕ) : (sc (r ^ n) : QA R δ) = sc r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sc_mul, ih, pow_succ]

/-- The norm `K → R`. -/
def nq (x : QA R δ) : R := x.re ^ 2 + δ * x.im ^ 2

theorem mul_cj (x : QA R δ) : x * cjQ x = sc (nq x) := by
  ext <;> simp [nq] <;> ring

theorem nm_eq (x : QA R δ) : (frm R δ b₁ b₂).nm x = sc (nq x) := mul_cj x

@[simp] theorem nq_mul (x y : QA R δ) : nq (x * y) = nq x * nq y := by simp [nq]; ring
@[simp] theorem nq_cj (x : QA R δ) : nq (cjQ x) = nq x := by simp [nq]
@[simp] theorem nq_sc (r : R) : nq (sc r : QA R δ) = r ^ 2 := by simp [nq]

/-- The `K`-part. -/
def kx (z : DQ R δ b₁ b₂) : QA R δ := ⟨z.re, z.imI⟩
/-- The coefficient of `j`. -/
def ky (z : DQ R δ b₁ b₂) : QA R δ := ⟨z.imJ, z.imK⟩
/-- `x + y j`. -/
def mkD (x y : QA R δ) : DQ R δ b₁ b₂ := ⟨x.re, x.im, y.re, y.im⟩

@[simp] theorem kx_mkD (x y : QA R δ) : kx (mkD x y : DQ R δ b₁ b₂) = x := rfl
@[simp] theorem ky_mkD (x y : QA R δ) : ky (mkD x y : DQ R δ b₁ b₂) = y := rfl
@[simp] theorem mkD_eta (z : DQ R δ b₁ b₂) : mkD (kx z) (ky z) = z := rfl

theorem dq_ext {z w : DQ R δ b₁ b₂} (h1 : kx z = kx w) (h2 : ky z = ky w) : z = w := by
  rw [← mkD_eta z, ← mkD_eta w, h1, h2]

@[simp] theorem kx_mul (z w : DQ R δ b₁ b₂) :
    kx (z * w) = kx z * kx w - (b₁ * b₂) * (ky z * cjQ (ky w)) := by
  ext <;> simp [kx, ky] <;> ring
@[simp] theorem ky_mul (z w : DQ R δ b₁ b₂) :
    ky (z * w) = kx z * ky w + ky z * cjQ (kx w) := by
  ext <;> simp [kx, ky] <;> ring
@[simp] theorem kx_star (z : DQ R δ b₁ b₂) : kx (star z) = cjQ (kx z) := by
  ext <;> simp [kx]
@[simp] theorem ky_star (z : DQ R δ b₁ b₂) : ky (star z) = -ky z := by
  ext <;> simp [ky]
@[simp] theorem kx_add (z w : DQ R δ b₁ b₂) : kx (z + w) = kx z + kx w := rfl
@[simp] theorem ky_add (z w : DQ R δ b₁ b₂) : ky (z + w) = ky z + ky w := rfl
@[simp] theorem kx_sub (z w : DQ R δ b₁ b₂) : kx (z - w) = kx z - kx w := rfl
@[simp] theorem ky_sub (z w : DQ R δ b₁ b₂) : ky (z - w) = ky z - ky w := rfl
@[simp] theorem kx_smul (r : R) (z : DQ R δ b₁ b₂) : kx (r • z) = sc r * kx z := by
  ext <;> simp [kx]
@[simp] theorem ky_smul (r : R) (z : DQ R δ b₁ b₂) : ky (r • z) = sc r * ky z := by
  ext <;> simp [ky]
@[simp] theorem kx_one : kx (1 : DQ R δ b₁ b₂) = 1 := rfl
@[simp] theorem ky_one : ky (1 : DQ R δ b₁ b₂) = 0 := rfl
@[simp] theorem kx_zero : kx (0 : DQ R δ b₁ b₂) = 0 := rfl
@[simp] theorem ky_zero : ky (0 : DQ R δ b₁ b₂) = 0 := rfl

/-- The reduced norm. -/
def nd (z : DQ R δ b₁ b₂) : R := nq (kx z) + b₁ * b₂ * nq (ky z)

@[simp] theorem nd_mul (z w : DQ R δ b₁ b₂) : nd (z * w) = nd z * nd w := by
  simp [nd, nq, kx, ky]; ring
@[simp] theorem nd_star (z : DQ R δ b₁ b₂) : nd (star z) = nd z := by simp [nd, nq, kx, ky]
@[simp] theorem nd_one : nd (1 : DQ R δ b₁ b₂) = 1 := by
  simp [nd, nq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
@[simp] theorem nd_smul (r : R) (z : DQ R δ b₁ b₂) : nd (r • z) = r ^ 2 * nd z := by
  simp [nd]; ring

theorem mul_starD (z : DQ R δ b₁ b₂) : z * star z = mkD (sc (nd z)) 0 := by
  apply dq_ext
  · rw [kx_mul, kx_star, ky_star, kx_mkD, mul_cj, map_neg, mul_neg, mul_cj, nd]
    ext <;> simp <;> ring
  · simp; ring

theorem star_mulD (z : DQ R δ b₁ b₂) : star z * z = mkD (sc (nd z)) 0 := by
  simpa using mul_starD (star z)

theorem mkD_sc_mul (r : R) (z : DQ R δ b₁ b₂) : (mkD (sc r) 0 : DQ R δ b₁ b₂) * z = r • z :=
  dq_ext (by simp) (by simp)

theorem mul_mkD_sc (r : R) (z : DQ R δ b₁ b₂) : z * (mkD (sc r) 0 : DQ R δ b₁ b₂) = r • z :=
  dq_ext (by simp [mul_comm]) (by simp [mul_comm])

/-- Base change. -/
def mapD {S : Type} [CommRing S] (f : R →+* S) : DQ R δ b₁ b₂ →+* DQ S δ b₁ b₂ where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

section Map
variable {S : Type} [CommRing S] (f : R →+* S)
@[simp] theorem kx_mapD (z : DQ R δ b₁ b₂) : kx (mapD f z) = mapQ f (kx z) := rfl
@[simp] theorem ky_mapD (z : DQ R δ b₁ b₂) : ky (mapD f z) = mapQ f (ky z) := rfl
@[simp] theorem mapD_star (z : DQ R δ b₁ b₂) : mapD f (star z) = star (mapD f z) := by
  ext <;> simp [mapD]
@[simp] theorem mapD_smul (r : R) (z : DQ R δ b₁ b₂) : mapD f (r • z) = f r • mapD f z := by
  ext <;> simp [mapD]
@[simp] theorem mapQ_sc (r : R) : mapQ f (sc r : QA R δ) = sc (f r) := by ext <;> simp
@[simp] theorem nq_mapQ (x : QA R δ) : nq (mapQ f x) = f (nq x) := by simp [nq]
@[simp] theorem nd_mapD (z : DQ R δ b₁ b₂) : nd (mapD f z) = f (nd z) := by simp [nd]
end Map

/-! ## Vectors and matrices -/

/-- First coordinate of `σ io(z)`. -/
def va (σ : R) (z : DQ R δ b₁ b₂) : QA R δ := sc σ * kx z
/-- Second coordinate of `σ io(z)`. -/
def vb (σ : R) (z : DQ R δ b₁ b₂) : QA R δ := sc (σ * b₁) * ky z

theorem n2_v (σ : R) (z : DQ R δ b₁ b₂) :
    (frm R δ b₁ b₂).n2 (va σ z) (vb σ z) = sc (σ ^ 2 * b₁ * nd z) := by
  simp only [Form.n2, nm_eq, va, vb, nq_mul, nq_sc, frm_b₁, frm_b₂, ← sc_natCast, sc_mul_sc, nd]
  ext <;> simp only [sc_re, sc_im, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] <;> ring

/-- The element of `H` acting by right multiplication with `u`. -/
def act (u : DQ R δ b₁ b₂) : M3 (QA R δ) :=
  blk (kx u) (-(b₂ * cjQ (ky u))) (b₁ * ky u) (cjQ (kx u))

theorem act_mul_frame (σ : R) (z u : DQ R δ b₁ b₂) :
    act u * (frm R δ b₁ b₂).frame (va σ z) (vb σ z) =
      (frm R δ b₁ b₂).frame (va σ (z * u)) (vb σ (z * u)) := by
  simp only [act, Form.frame, blk_mul_blk, va, vb, kx_mul, ky_mul, frm_τ, frm_b₁, frm_b₂,
    map_mul, map_sub, map_add, map_natCast, cj_sc, cjQ_cjQ, sc_mul, sc_natCast]
  congr 1 <;> ring

theorem inH_act {u : DQ R δ b₁ b₂} (hu : nd u = 1) : (frm R δ b₁ b₂).IsH (act u) := by
  have h := mul_starD u
  rw [hu, sc_one] at h
  have h1 := congrArg kx h
  simp only [kx_mul, kx_star, ky_star, kx_mkD, map_neg] at h1
  refine Form.inH_blk ⟨?_, Form.iso_of_entry fun i j => ?_⟩
  · rw [det_blk]; linear_combination h1
  · fin_cases i <;> fin_cases j <;> simp [blk, Form.J, Form.h]
    · linear_combination (b₁ : QA R δ) * h1
    · ring
    · ring
    · linear_combination (b₂ : QA R δ) * h1

/-- `w u_K + u_j j`. -/
def tw (w : QA R δ) (u : DQ R δ b₁ b₂) : DQ R δ b₁ b₂ := mkD (w * kx u) (ky u)

/-- The numerator of the lower block. -/
def low (w : QA R δ) (z z' ξ : DQ R δ b₁ b₂) : DQ R δ b₁ b₂ := tw w (ξ * star z') * z

/-- `j`. -/
def jj : DQ R δ b₁ b₂ := mkD 0 1

/-- The element of `SU` with column `(ζ, σ io z)` whose inverse has column `(ζ̄, -σ io z')`;
`m = 1/nrd z`, `c = m / b₁`. -/
def comp (m c σ : R) (ζ : QA R δ) (z z' : DQ R δ b₁ b₂) : M3 (QA R δ) :=
  !![ζ, -(sc (σ * b₁) * cjQ (kx z')), -(sc (σ * b₁ * b₂) * cjQ (ky z'));
     va σ z, sc m * kx (low (cjQ ζ) z z' 1), sc c * kx (low (cjQ ζ) z z' jj);
     vb σ z, sc (m * b₁) * ky (low (cjQ ζ) z z' 1), sc m * ky (low (cjQ ζ) z z' jj)]

@[simp] theorem comp_00 (m c σ : R) (ζ : QA R δ) (z z' : DQ R δ b₁ b₂) :
    comp m c σ ζ z z' 0 0 = ζ := rfl
@[simp] theorem comp_10 (m c σ : R) (ζ : QA R δ) (z z' : DQ R δ b₁ b₂) :
    comp m c σ ζ z z' 1 0 = va σ z := rfl
@[simp] theorem comp_20 (m c σ : R) (ζ : QA R δ) (z z' : DQ R δ b₁ b₂) :
    comp m c σ ζ z z' 2 0 = vb σ z := rfl

theorem low_add (w : QA R δ) (z z' ξ ξ' : DQ R δ b₁ b₂) (c c' : QA R δ) :
    low w z z' (mkD c 0 * ξ + mkD c' 0 * ξ') = mkD c 0 * low w z z' ξ + mkD c' 0 * low w z z' ξ' := by
  simp only [low, tw, kx_mul, ky_mul, kx_add, ky_add, kx_mkD, ky_mkD]
  apply dq_ext <;> simp <;> ring

theorem low_self (w : QA R δ) (z z' : DQ R δ b₁ b₂) :
    low w z z' z' = nd z' • (mkD w 0 * z) := by
  rw [low, mul_starD, show tw w (mkD (sc (nd z')) 0) = (nd z' • mkD w 0 : DQ R δ b₁ b₂) from
    dq_ext (by simp [tw, mul_comm]) (by simp [tw]), smul_mul_assoc]

theorem low_perp (w : QA R δ) (z z' : DQ R δ b₁ b₂) :
    low w z z' (jj * z') = nd z' • (jj * z) := by
  rw [low, mul_assoc, mul_starD, mul_mkD_sc,
    show tw w (nd z' • jj) = (nd z' • jj : DQ R δ b₁ b₂) from
    dq_ext (by simp [tw, jj]) (by simp [tw, jj]), smul_mul_assoc]

theorem comp_mul_frame {m c : R} (σ : R) (ζ : QA R δ) {z z' : DQ R δ b₁ b₂} (hm : m * nd z' = 1)
    (hc : c * b₁ = m) :
    comp m c σ ζ z z' * (frm R δ b₁ b₂).frame (va σ z') (vb σ z') =
      (frm R δ b₁ b₂).frame (va σ z) (vb σ z) *
        top ζ (-(frm R δ b₁ b₂).n2 (va σ z') (vb σ z')) 1 (cjQ ζ) 1 := by
  rw [n2_v]
  have h1 := congrArg kx (mul_starD z')
  simp only [kx_mul, kx_star, ky_star, kx_mkD, map_neg] at h1
  have hm' : (sc m * sc (nd z') : QA R δ) = 1 := by rw [sc_mul_sc, hm, sc_one]
  have e1 := low_add (cjQ ζ) z z' 1 jj (kx z') (ky z')
  have e2 := low_add (cjQ ζ) z z' 1 jj (-((b₁ : QA R δ) * (b₂ : QA R δ) * cjQ (ky z'))) (cjQ (kx z'))
  rw [show (mkD (kx z') 0 * 1 + mkD (ky z') 0 * jj : DQ R δ b₁ b₂) = z' from
    dq_ext (by simp [jj]) (by simp [jj]), low_self] at e1
  rw [show (mkD (-((b₁ : QA R δ) * (b₂ : QA R δ) * cjQ (ky z'))) 0 * 1 + mkD (cjQ (kx z')) 0 * jj : DQ R δ b₁ b₂) =
    jj * z' from dq_ext (by simp [jj]) (by simp [jj]), low_perp] at e2
  have f1 := congrArg kx e1
  have f2 := congrArg ky e1
  have f3 := congrArg kx e2
  have f4 := congrArg ky e2
  simp only [kx_add, ky_add, kx_mul, ky_mul, kx_mkD, ky_mkD, kx_smul, ky_smul, jj] at f3 f4
  simp only [kx_add, ky_add, kx_mul, ky_mul, kx_mkD, ky_mkD, kx_smul, ky_smul] at f1 f2
  unfold jj at f1 f2
  have hc' : (sc c * (b₁ : QA R δ)) = sc m := by rw [← sc_natCast, sc_mul_sc, hc]
  generalize nd z' = n at *
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [comp, jj, va, vb, Form.frame, blk, top, Matrix.mul_apply,
      Fin.sum_univ_three, sc_natCast]
  · linear_combination (-(sc σ * sc σ * (b₁ : QA R δ))) * h1
  · ring
  · linear_combination (-(sc σ * sc m)) * f1 + (sc σ * kx z * cjQ ζ) * hm' +
      (sc σ * ky z' * kx (low (cjQ ζ) z z' (mkD 0 1))) * hc'
  · linear_combination (-(sc σ * sc m)) * f3 + (-(sc σ * (b₁ : QA R δ) * (b₂ : QA R δ) * cjQ (ky z))) * hm' +
      (sc σ * cjQ (kx z') * kx (low (cjQ ζ) z z' (mkD 0 1))) * hc'
  · linear_combination (-(sc σ * (b₁ : QA R δ) * sc m)) * f2 + (sc σ * (b₁ : QA R δ) * ky z * cjQ ζ) * hm'
  · linear_combination (-(sc σ * (b₁ : QA R δ) * sc m)) * f4 + (sc σ * (b₁ : QA R δ) * cjQ (kx z)) * hm'

theorem inSU_comp {m c m' σ : R} {ζ : QA R δ} {z z' : DQ R δ b₁ b₂} (hm : m * nd z = 1) (hc : c * b₁ = m)
    (he : nd z' = nd z) (hn : σ ^ 2 * b₁ * nd z = 1 - nq ζ) (hm' : m' * (σ ^ 2 * b₁ * nd z) = 1) :
    (frm R δ b₁ b₂).InSU (comp m c σ ζ z z') := by
  have hn' : (frm R δ b₁ b₂).n2 (va σ z) (vb σ z) = 1 - (frm R δ b₁ b₂).nm ζ := by
    rw [n2_v, nm_eq, hn, sc_sub, sc_one]
  have hm1 : sc m' * (frm R δ b₁ b₂).n2 (va σ z) (vb σ z) = 1 := by
    rw [n2_v, sc_mul_sc, hm', sc_one]
  have he' : (frm R δ b₁ b₂).n2 (va σ z) (vb σ z) = (frm R δ b₁ b₂).n2 (va σ z') (vb σ z') := by
    rw [n2_v, n2_v, he]
  have hm2 : sc m' * (frm R δ b₁ b₂).n2 (va σ z') (vb σ z') = 1 := by rwa [← he']
  have : comp m c σ ζ z z' = (frm R δ b₁ b₂).lift (sc m') ζ (va σ z) (vb σ z) *
      (frm R δ b₁ b₂).move (sc m') (va σ z') (vb σ z') (va σ z) (vb σ z) := by
    apply eq_of_mul_eq (Form.isUnit_det_frame hm2)
    rw [comp_mul_frame σ ζ (he ▸ hm) hc, mul_assoc, Form.move_mul_frame hm2,
      Form.lift_mul_frame hm1, he']; rfl
  rw [this]
  exact (Form.inSU_lift hn' hm1).mul (Form.inH_move hm2 he').1

/-- An element of `H` moving `io z` to `io z'` is right multiplication. -/
theorem eq_act {X : M3 (QA R δ)} (hX : (frm R δ b₁ b₂).IsH X) {m m' σ : R}
    {z z' : DQ R δ b₁ b₂} (hm : m * nd z = 1) (he : nd z' = nd z)
    (hm' : m' * (σ ^ 2 * b₁ * nd z) = 1)
    (h1 : X 1 1 * va σ z + X 1 2 * vb σ z = va σ z')
    (h2 : X 2 1 * va σ z + X 2 2 * vb σ z = vb σ z') :
    X = act (m • (star z * z')) := by
  have hm1 : sc m' * (frm R δ b₁ b₂).n2 (va σ z) (vb σ z) = 1 := by
    rw [n2_v, sc_mul_sc, hm', sc_one]
  have hu : nd (m • (star z * z')) = 1 := by
    rw [nd_smul, nd_mul, nd_star, he]; linear_combination (m * nd z + 1) * hm
  have hz : z * (m • (star z * z')) = z' := by
    rw [mul_smul_comm, ← mul_assoc, mul_starD, mkD_sc_mul, smul_smul, hm, one_smul]
  apply eq_of_mul_eq (Form.isUnit_det_frame hm1)
  rw [hX.ext_frame, h1, h2, act_mul_frame, hz]

/-- The decomposition behind the integrality criterion. -/
theorem low_decomp (w : QA R δ) (z z' ξ : DQ R δ b₁ b₂) :
    ((2 * δ : R)) • low w z z' ξ =
      (δ : R) • (ξ * (star z' * mkD (w + 1) 0 * z)) +
        mkD ⟨0, 1⟩ 0 * ξ * (star z' * mkD (⟨0, 1⟩ * (1 - w)) 0 * z) := by
  ext <;> simp [low, tw, mkD, kx, ky, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

theorem map_comp {S : Type} [CommRing S] (f : R →+* S) (m c σ : R) (ζ : QA R δ)
    (z z' : DQ R δ b₁ b₂) :
    (comp m c σ ζ z z').map (mapQ f) = comp (f m) (f c) (f σ) (mapQ f ζ) (mapD f z) (mapD f z') := by
  have hl : ∀ ξ, mapD f (low (cjQ ζ) z z' ξ) =
      low (cjQ (mapQ f ζ)) (mapD f z) (mapD f z') (mapD f ξ) := fun ξ => by
    rw [low, low, map_mul]
    congr 1
    apply dq_ext <;> simp [tw, mapQ_cjQ]
  have hj : mapD f (jj : DQ R δ b₁ b₂) = jj := by
    apply dq_ext <;> simp [jj]
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [comp, ← kx_mapD, ← ky_mapD, hl, hj, va, vb, mapQ_cjQ]

end Alg

end

end OrbitLib
