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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Core.Defs
public import TernaryKernel.Witness.Level
public import TernaryKernel.Witness.Inv
public import TernaryKernel.Quaternion.Base

/-!
# `SL₁(-δ, -c₁c₂)` as `SU(⟨c₁, c₂⟩)`

For `u = x + y j` the block `[[x̄, c₂ ȳ], [-c₁ y, x]]` is the matrix of `io z ↦ io (z ū)`,
where `io (x + y j) = (x, c₁ y)`. `put k` places a block in the coordinate plane
`⟨e_{k+1}, e_{k+2}⟩` and fixes `e_k`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open CoreLib OrbitLib Full
open scoped Matrix

noncomputable section

section Alg

variable {F : Type} [Field F] {δ : ℕ} {a b : F}

/-- The scalar `c` in `F[√-δ]`. -/
def sc (c : F) : QA F δ := ⟨c, 0⟩

/-- The norm of `F[√-δ]`. -/
def nq (x : QA F δ) : F := x.re ^ 2 + δ * x.im ^ 2

/-- The inverse in `F[√-δ]`. -/
def iq (x : QA F δ) : QA F δ := ⟨x.re / nq x, -x.im / nq x⟩

@[simp] theorem sc_re (c : F) : (sc c : QA F δ).re = c := rfl
@[simp] theorem sc_im (c : F) : (sc c : QA F δ).im = 0 := rfl
@[simp] theorem cj_sc (c : F) : cjQ (sc c : QA F δ) = sc c := by ext <;> simp

theorem sc_mul (c d : F) : (sc (c * d) : QA F δ) = sc c * sc d := by ext <;> simp
theorem sc_add (c d : F) : (sc (c + d) : QA F δ) = sc c + sc d := by ext <;> simp
theorem sc_sub (c d : F) : (sc (c - d) : QA F δ) = sc c - sc d := by ext <;> simp
theorem sc_neg (c : F) : (sc (-c) : QA F δ) = -sc c := by ext <;> simp
theorem sc_one : (sc 1 : QA F δ) = 1 := rfl
theorem sc_zero : (sc 0 : QA F δ) = 0 := rfl
theorem sc_nat (n : ℕ) : (sc n : QA F δ) = n := by ext <;> simp
theorem sc_inj : Function.Injective (sc : F → QA F δ) := fun _ _ h => congrArg QuadraticAlgebra.re h
@[simp] theorem sc_eq_zero {c : F} : (sc c : QA F δ) = 0 ↔ c = 0 :=
  ⟨fun h => congrArg QuadraticAlgebra.re h, fun h => by rw [h]; rfl⟩
@[simp] theorem sc_eq_one {c : F} : (sc c : QA F δ) = 1 ↔ c = 1 :=
  ⟨fun h => congrArg QuadraticAlgebra.re h, fun h => by rw [h]; rfl⟩
@[simp] theorem sc_inj' {c d : F} : (sc c : QA F δ) = sc d ↔ c = d := sc_inj.eq_iff

theorem mul_cj (x : QA F δ) : x * cjQ x = sc (nq x) := by ext <;> simp [nq] <;> ring
theorem cj_mul (x : QA F δ) : cjQ x * x = sc (nq x) := by rw [mul_comm, mul_cj]
@[simp] theorem nq_mul (x y : QA F δ) : nq (x * y) = nq x * nq y := by simp [nq]; ring
@[simp] theorem nq_cj (x : QA F δ) : nq (cjQ x) = nq x := by simp [nq]
@[simp] theorem nq_sc (c : F) : nq (sc c : QA F δ) = c ^ 2 := by simp [nq]
@[simp] theorem nq_one : nq (1 : QA F δ) = 1 := by
  simp [nq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
@[simp] theorem nq_zero : nq (0 : QA F δ) = 0 := by simp [nq]
@[simp] theorem nq_neg (x : QA F δ) : nq (-x) = nq x := by simp [nq]

theorem mul_iq {x : QA F δ} (h : nq x ≠ 0) : x * iq x = 1 := by
  have : iq x = sc (nq x)⁻¹ * cjQ x := by ext <;> simp [iq] <;> ring
  rw [this, mul_left_comm, mul_cj, ← sc_mul, inv_mul_cancel₀ h, sc_one]

theorem nq_ne_zero {x : QA F δ} (h : ¬ ∃ r : F, r * r = -(δ : F)) (hx : x ≠ 0) : nq x ≠ 0 := by
  intro e
  unfold nq at e
  by_cases hi : x.im = 0
  · rw [hi] at e
    exact hx (QuadraticAlgebra.ext (by simpa using e) hi)
  · exact h ⟨x.re / x.im, by field_simp; linear_combination e⟩

/-! ### The block -/

/-- A `2 × 2` block. -/
structure B2 (R : Type) where
  p : R
  q : R
  r : R
  s : R

namespace B2

variable {R : Type} [CommRing R]

def mul (A B : B2 R) : B2 R :=
  ⟨A.p * B.p + A.q * B.r, A.p * B.q + A.q * B.s, A.r * B.p + A.s * B.r, A.r * B.q + A.s * B.s⟩

def one : B2 R := ⟨1, 0, 0, 1⟩

def det (A : B2 R) : R := A.p * A.s - A.q * A.r

def app (A : B2 R) (x : R × R) : R × R := (A.p * x.1 + A.q * x.2, A.r * x.1 + A.s * x.2)

end B2

/-- The block of `u`. -/
def bq (c₁ c₂ : F) (u : Quat a b) : B2 (QA F δ) :=
  ⟨⟨u.re, -u.imI⟩, ⟨c₂ * u.imJ, -(c₂ * u.imK)⟩, ⟨-(c₁ * u.imJ), -(c₁ * u.imK)⟩, ⟨u.re, u.imI⟩⟩

/-- The quaternion of a block. -/
def qb (c₁ : F) (A : B2 (QA F δ)) : Quat a b :=
  ⟨A.s.re, A.s.im, -(A.r.re / c₁), -(A.r.im / c₁)⟩

theorem qb_bq {c₁ : F} (h : c₁ ≠ 0) (c₂ : F) (u : Quat a b) :
    qb c₁ (bq (δ := δ) c₁ c₂ u) = u := by
  ext <;> simp [qb, bq, h] <;> field_simp

theorem bq_one (c₁ c₂ : F) : bq (δ := δ) c₁ c₂ (1 : Quat a b) = B2.one := by
  simp only [bq, B2.one, B2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem bq_mul {c₁ c₂ : F} (ha : a = -δ) (hb : b = -(c₁ * c₂)) (u w : Quat a b) :
    bq (δ := δ) c₁ c₂ (u * w) = (bq c₁ c₂ u).mul (bq c₁ c₂ w) := by
  subst ha hb
  simp only [bq, B2.mul, B2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

theorem det_bq {c₁ c₂ : F} (ha : a = -δ) (hb : b = -(c₁ * c₂)) (u : Quat a b) :
    (bq (δ := δ) c₁ c₂ u).det = sc (nrd u) := by
  subst ha hb
  simp only [bq, B2.det, nrd]
  ext <;> simp <;> ring

theorem bq_p (c₁ c₂ : F) (u : Quat a b) : (bq (δ := δ) c₁ c₂ u).p = cjQ (bq (δ := δ) c₁ c₂ u).s :=
  rfl

/-- `A` lies in `SU(⟨c₁, c₂⟩)`. -/
def Good2 (c₁ c₂ : F) (A : B2 (QA F δ)) : Prop :=
  A.det = 1 ∧ c₁ * nq A.p + c₂ * nq A.r = c₁ ∧ c₁ * nq A.q + c₂ * nq A.s = c₂ ∧
    sc c₁ * (A.p * cjQ A.q) + sc c₂ * (A.r * cjQ A.s) = 0

theorem good2_of_shape {c₁ c₂ : F} {A : B2 (QA F δ)} (hd : A.det = 1) (hp : A.p = cjQ A.s)
    (hq : sc c₁ * A.q = -(sc c₂ * cjQ A.r)) (hr : sc c₂ * A.r = -(sc c₁ * cjQ A.q)) :
    Good2 c₁ c₂ A := by
  obtain ⟨p, q, r, s⟩ := A
  simp only [B2.det] at hd hp hq hr
  subst hp
  have h1 : sc c₁ * sc (nq (cjQ s)) + sc c₂ * sc (nq r) = (sc c₁ : QA F δ) := by
    rw [← mul_cj, ← mul_cj, cjQ_cjQ]
    linear_combination sc c₁ * hd + r * hq
  have h2 : sc c₁ * sc (nq q) + sc c₂ * sc (nq s) = (sc c₂ : QA F δ) := by
    rw [← mul_cj, ← mul_cj]
    linear_combination sc c₂ * hd + q * hr
  rw [← sc_mul, ← sc_mul, ← sc_add, sc_inj'] at h1 h2
  refine ⟨hd, h1, h2, ?_⟩
  simp only
  linear_combination cjQ s * hr

theorem good2_bq {c₁ c₂ : F} (ha : a = -δ) (hb : b = -(c₁ * c₂)) (u : SL1 a b) :
    Good2 c₁ c₂ (bq (δ := δ) c₁ c₂ u.val) :=
  good2_of_shape (by rw [det_bq ha hb, u.norm_eq, sc_one]) rfl
    (by ext <;> simp [bq] <;> ring) (by ext <;> simp [bq] <;> ring)

theorem shape_of_good2 {c₁ c₂ : F} {A : B2 (QA F δ)} (h : Good2 c₁ c₂ A) :
    sc c₁ * A.s = sc c₁ * cjQ A.p ∧ sc c₁ * A.q = -(sc c₂ * cjQ A.r) ∧
      sc c₂ * A.r = -(sc c₁ * cjQ A.q) := by
  obtain ⟨p, q, r, s⟩ := A
  obtain ⟨hd, h1, h2, h3⟩ := h
  simp only [B2.det] at hd h1 h2 h3 ⊢
  have e1 := congrArg (sc (δ := δ)) h1
  have e2 := congrArg (sc (δ := δ)) h2
  rw [sc_add, sc_mul, sc_mul, ← mul_cj, ← mul_cj] at e1 e2
  have e4 := congrArg cjQ h3
  simp only [map_add, map_mul, cj_sc, cjQ_cjQ, map_zero] at e4
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -s * e1 + r * e4 + sc c₁ * cjQ p * hd
  · linear_combination -q * e1 + p * e4 - sc c₂ * cjQ r * hd
  · linear_combination -r * e2 + s * h3 - sc c₁ * cjQ q * hd

theorem exists_bq {c₁ c₂ : F} (ha : a = -δ) (hb : b = -(c₁ * c₂)) (h₁ : c₁ ≠ 0)
    {A : B2 (QA F δ)} (h : Good2 c₁ c₂ A) : ∃ u : SL1 a b, bq c₁ c₂ u.val = A := by
  obtain ⟨hp, hq, -⟩ := shape_of_good2 h
  have hu : sc c₁ * (sc c₁⁻¹ : QA F δ) = 1 := by rw [← sc_mul, mul_inv_cancel₀ h₁, sc_one]
  have hp' : A.p = cjQ A.s := by
    have : A.s = cjQ A.p := by linear_combination sc c₁⁻¹ * hp - (A.s - cjQ A.p) * hu
    rw [this, cjQ_cjQ]
  have hr : (bq c₁ c₂ (qb (a := a) (b := b) c₁ A)).r = A.r := by
    ext <;> simp [bq, qb] <;> field_simp
  have e : bq c₁ c₂ (qb (a := a) (b := b) c₁ A) = A := by
    have hq2 : sc c₁ * (bq c₁ c₂ (qb (a := a) (b := b) c₁ A)).q =
        -(sc c₂ * cjQ (bq (δ := δ) c₁ c₂ (qb (a := a) (b := b) c₁ A)).r) := by
      ext <;> simp [bq] <;> ring
    rw [hr, ← hq] at hq2
    have hq3 : (bq c₁ c₂ (qb (a := a) (b := b) c₁ A)).q = A.q := by
      linear_combination sc c₁⁻¹ * hq2 -
        ((bq c₁ c₂ (qb (a := a) (b := b) c₁ A)).q - A.q) * hu
    obtain ⟨p, q, r, s⟩ := A
    simp only at hp' hr hq3
    rw [B2.mk.injEq]
    exact ⟨hp'.symm, hq3, hr, rfl⟩
  refine ⟨⟨qb c₁ A, ?_⟩, e⟩
  have := det_bq (δ := δ) ha hb (qb c₁ A)
  rw [e, h.1] at this
  exact sc_eq_one.1 this.symm

/-! ### Placement in a coordinate plane -/

section Put

variable {R : Type} [CommRing R]

/-- The block `A` on `⟨e_{k+1}, e_{k+2}⟩`, fixing `e_k`. -/
def put (k : Fin 3) (A : B2 R) : M3 R :=
  ![blk A.p A.q A.r A.s, !![A.s, 0, A.r; 0, 1, 0; A.q, 0, A.p], top A.p A.q A.r A.s 1] k

/-- The block of `g` on `⟨e_{k+1}, e_{k+2}⟩`. -/
def get (k : Fin 3) (g : M3 R) : B2 R :=
  ![⟨g 1 1, g 1 2, g 2 1, g 2 2⟩, ⟨g 2 2, g 2 0, g 0 2, g 0 0⟩, ⟨g 0 0, g 0 1, g 1 0, g 1 1⟩] k

/-- The coordinates of `x` on `⟨e_{k+1}, e_{k+2}⟩`. -/
def pr (k : Fin 3) (x : Fin 3 → R) : R × R :=
  ![(x 1, x 2), (x 2, x 0), (x 0, x 1)] k

/-- The vector with coordinate `t` at `k` and `y` on the plane. -/
def unpr (k : Fin 3) (t : R) (y : R × R) : Fin 3 → R :=
  ![![t, y.1, y.2], ![y.2, t, y.1], ![y.1, y.2, t]] k

theorem get_put (k : Fin 3) (A : B2 R) : get k (put k A) = A := by
  fin_cases k <;> rfl

theorem put_mul (k : Fin 3) (A B : B2 R) : put k (A.mul B) = put k A * put k B := by
  fin_cases k
  · exact (blk_mul_blk ..).symm
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [put, B2.mul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · have := top_mul_top A.p A.q A.r A.s 1 B.p B.q B.r B.s 1
    rw [mul_one] at this
    exact this.symm

theorem put_one (k : Fin 3) : put k (B2.one : B2 R) = 1 := by
  fin_cases k
  · exact blk_one
  · ext i j; fin_cases i <;> fin_cases j <;> simp [put, B2.one]
  · exact top_one

theorem det_put (k : Fin 3) (A : B2 R) : (put k A).det = A.det := by
  fin_cases k
  · exact det_blk ..
  · rw [Matrix.det_fin_three]; simp [put, B2.det]; ring
  · exact (det_top ..).trans (mul_one _)

theorem put_mulVec (k : Fin 3) (A : B2 R) (x : Fin 3 → R) :
    put k A *ᵥ x = unpr k (x k) (A.app (pr k x)) := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [put, unpr, pr, B2.app, blk, top, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem pr_unpr (k : Fin 3) (t : R) (y : R × R) : pr k (unpr k t y) = y := by
  fin_cases k <;> rfl

theorem unpr_self (k : Fin 3) (t : R) (y : R × R) : unpr k t y k = t := by
  fin_cases k <;> rfl

theorem unpr_pr (k : Fin 3) (x : Fin 3 → R) : unpr k (x k) (pr k x) = x := by
  fin_cases k <;> ext i <;> fin_cases i <;> rfl

/-- `g` fixes `e_k`. -/
def Fix (k : Fin 3) (g : M3 R) : Prop := ∀ i, g i k = (1 : M3 R) i k

theorem fix_put (k : Fin 3) (A : B2 R) : Fix k (put k A) := by
  intro i; fin_cases k <;> fin_cases i <;> rfl

end Put

/-! ### The form -/

/-- The diagonal coefficients. -/
def dg (b₁ b₂ : ℕ) : Fin 3 → ℕ := ![1, b₁, b₂]

/-- First coefficient of plane `k`. -/
def c1 (b₁ b₂ : ℕ) (k : Fin 3) : ℕ := ![b₁, b₂, 1] k

/-- Second coefficient of plane `k`. -/
def c2 (b₁ b₂ : ℕ) (k : Fin 3) : ℕ := ![b₂, 1, b₁] k

variable {b₁ b₂ : ℕ}

/-- The form `⟨1, b₁, b₂⟩` as an `OrbitLib.Form`. -/
def fm (F : Type) [Field F] (δ b₁ b₂ : ℕ) : Form (QA F δ) :=
  ⟨cjQ, cjQ_cjQ, b₁, b₂, map_natCast _ _, map_natCast _ _⟩

@[simp] theorem fm_τ (x : QA F δ) : (fm F δ b₁ b₂).τ x = cjQ x := rfl
@[simp] theorem fm_b₁ : (fm F δ b₁ b₂).b₁ = b₁ := rfl
@[simp] theorem fm_b₂ : (fm F δ b₁ b₂).b₂ = b₂ := rfl

theorem fm_nm (x : QA F δ) : (fm F δ b₁ b₂).nm x = sc (nq x) := mul_cj x

/-- The hermitian form. -/
def hf (b₁ b₂ : ℕ) (x y : Fin 3 → QA F δ) : QA F δ := (fm F δ b₁ b₂).h x y

/-- The value `h(x, x)`. -/
def nv (b₁ b₂ : ℕ) (x : Fin 3 → QA F δ) : F := nq (x 0) + b₁ * nq (x 1) + b₂ * nq (x 2)

theorem hf_self (x : Fin 3 → QA F δ) : hf b₁ b₂ x x = sc (nv b₁ b₂ x) := by
  simp only [hf, Form.h, fm_τ, fm_b₁, fm_b₂, mul_cj, nv, sc_add, sc_mul, sc_nat]

theorem hf_swap (x y : Fin 3 → QA F δ) : hf b₁ b₂ y x = cjQ (hf b₁ b₂ x y) := by
  simp only [hf, Form.h, fm_τ, fm_b₁, fm_b₂, map_add, map_mul, cjQ_cjQ, map_natCast]; ring

theorem inSU (g : SUq F δ b₁ b₂) : (fm F δ b₁ b₂).InSU (mat g) :=
  ⟨det_mat g, by rw [Form.Iso, Form.J_eq]; exact g.2⟩

/-- The group element with matrix `A`. -/
def ofSU (A : M3 (QA F δ)) (h : (fm F δ b₁ b₂).InSU A) : SUq F δ b₁ b₂ :=
  mkSU A h.1 (by have := h.2; rw [Form.Iso, Form.J_eq] at this; exact this)

@[simp] theorem mat_ofSU (A : M3 (QA F δ)) (h : (fm F δ b₁ b₂).InSU A) : mat (ofSU A h) = A := rfl

theorem hf_mulVec (g : SUq F δ b₁ b₂) (x y : Fin 3 → QA F δ) :
    hf b₁ b₂ (mat g *ᵥ x) (mat g *ᵥ y) = hf b₁ b₂ x y := (inSU g).2.h_mulVec x y

theorem nv_mulVec (g : SUq F δ b₁ b₂) (x : Fin 3 → QA F δ) : nv b₁ b₂ (mat g *ᵥ x) = nv b₁ b₂ x :=
  sc_inj (by rw [← hf_self, ← hf_self, hf_mulVec])

theorem hf_entry (g : SUq F δ b₁ b₂) (i j : Fin 3) :
    hf b₁ b₂ (fun l => mat g l i) (fun l => mat g l j) = (gram b₁ b₂ : M3 (QA F δ)) i j := by
  have := (inSU g).2.entry i j
  rwa [Form.J_eq] at this

/-- The form on plane `k`. -/
def n2k (b₁ b₂ : ℕ) (k : Fin 3) (y : QA F δ × QA F δ) : F :=
  c1 b₁ b₂ k * nq y.1 + c2 b₁ b₂ k * nq y.2

theorem nv_split (k : Fin 3) (x : Fin 3 → QA F δ) :
    nv b₁ b₂ x = dg b₁ b₂ k * nq (x k) + n2k b₁ b₂ k (pr k x) := by
  fin_cases k <;> simp [nv, dg, n2k, c1, c2, pr] <;> ring

theorem hf_split (k : Fin 3) (x y : Fin 3 → QA F δ) :
    hf b₁ b₂ x y = sc (F := F) (dg b₁ b₂ k) * (x k * cjQ (y k)) +
      (sc (F := F) (c1 b₁ b₂ k) * ((pr k x).1 * cjQ (pr k y).1) +
        sc (F := F) (c2 b₁ b₂ k) * ((pr k x).2 * cjQ (pr k y).2)) := by
  simp only [sc_nat, hf, Form.h, fm_τ, fm_b₁, fm_b₂]
  fin_cases k <;> simp [dg, c1, c2, pr] <;> ring

theorem gram_self (i : Fin 3) : (gram b₁ b₂ : M3 (QA F δ)) i i = sc (F := F) (dg b₁ b₂ i) := by
  fin_cases i <;> simp [gram, dg, sc_nat] <;> rfl

theorem gram_ne {i j : Fin 3} (h : i ≠ j) : (gram b₁ b₂ : M3 (QA F δ)) i j = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Indices of plane `k`. -/
def i1 (k : Fin 3) : Fin 3 := ![1, 2, 0] k
def i2 (k : Fin 3) : Fin 3 := ![2, 0, 1] k

theorem idx (k : Fin 3) : dg b₁ b₂ (i1 k) = c1 b₁ b₂ k ∧ dg b₁ b₂ (i2 k) = c2 b₁ b₂ k ∧
    i1 k ≠ k ∧ i2 k ≠ k ∧ i1 k ≠ i2 k ∧ ∀ i : Fin 3, i = k ∨ i = i1 k ∨ i = i2 k := by
  fin_cases k <;> exact ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

theorem pr_eq {R : Type} (k : Fin 3) (x : Fin 3 → R) : pr k x = (x (i1 k), x (i2 k)) := by
  fin_cases k <;> rfl

theorem get_eq {R : Type} (k : Fin 3) (g : M3 R) :
    get k g = ⟨g (i1 k) (i1 k), g (i1 k) (i2 k), g (i2 k) (i1 k), g (i2 k) (i2 k)⟩ := by
  fin_cases k <;> rfl

theorem eq_put_of {R : Type} [CommRing R] (k : Fin 3) (g : M3 R) (h0 : g k k = 1)
    (h1 : g (i1 k) k = 0) (h2 : g (i2 k) k = 0) (h3 : g k (i1 k) = 0) (h4 : g k (i2 k) = 0) :
    g = put k (get k g) := by
  rw [get_eq]
  fin_cases k <;> simp [i1, i2] at h0 h1 h2 h3 h4 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [put, blk, top, i1, i2, h0, h1, h2, h3, h4]

theorem col_put {R : Type} [CommRing R] (k : Fin 3) (A : B2 R) :
    (fun l => put k A l k) = unpr k 1 (0, 0) ∧ (fun l => put k A l (i1 k)) = unpr k 0 (A.p, A.r) ∧
      (fun l => put k A l (i2 k)) = unpr k 0 (A.q, A.s) := by
  fin_cases k <;> refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl

theorem inSU_put (k : Fin 3) {A : B2 (QA F δ)} (h : Good2 (F := F) (c1 b₁ b₂ k) (c2 b₁ b₂ k) A) :
    (fm F δ b₁ b₂).InSU (put k A) := by
  obtain ⟨hd, h1, h2, h3⟩ := h
  obtain ⟨d1, d2, n1, n2, n12, hall⟩ := idx (b₁ := b₁) (b₂ := b₂) k
  obtain ⟨e0, e1, e2⟩ := col_put k A
  have f00 : hf b₁ b₂ (fun l => put k A l k) (fun l => put k A l k) = gram b₁ b₂ k k := by
    rw [e0, hf_self, gram_self, nv_split k, unpr_self, pr_unpr, n2k]; simp
  have f11 : hf b₁ b₂ (fun l => put k A l (i1 k)) (fun l => put k A l (i1 k)) =
      gram b₁ b₂ (i1 k) (i1 k) := by
    rw [e1, hf_self, gram_self, nv_split k, unpr_self, pr_unpr, n2k, d1]; simpa using h1
  have f22 : hf b₁ b₂ (fun l => put k A l (i2 k)) (fun l => put k A l (i2 k)) =
      gram b₁ b₂ (i2 k) (i2 k) := by
    rw [e2, hf_self, gram_self, nv_split k, unpr_self, pr_unpr, n2k, d2]; simpa using h2
  have f01 : hf b₁ b₂ (fun l => put k A l k) (fun l => put k A l (i1 k)) = 0 := by
    rw [e0, e1, hf_split k]; simp [unpr_self, pr_unpr]
  have f02 : hf b₁ b₂ (fun l => put k A l k) (fun l => put k A l (i2 k)) = 0 := by
    rw [e0, e2, hf_split k]; simp [unpr_self, pr_unpr]
  have f12 : hf b₁ b₂ (fun l => put k A l (i1 k)) (fun l => put k A l (i2 k)) = 0 := by
    rw [e1, e2, hf_split k]; simpa [unpr_self, pr_unpr] using h3
  refine ⟨by rw [det_put, hd], Form.iso_of_entry fun i j => ?_⟩
  change hf b₁ b₂ _ _ = _
  rw [Form.J_eq]
  change _ = (gram b₁ b₂ : M3 (QA F δ)) i j
  rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl
  · exact f00
  · rw [f01, gram_ne n1.symm]
  · rw [f02, gram_ne n2.symm]
  · rw [hf_swap, f01, gram_ne n1, map_zero]
  · exact f11
  · rw [f12, gram_ne n12]
  · rw [hf_swap, f02, gram_ne n2, map_zero]
  · rw [hf_swap, f12, gram_ne n12.symm, map_zero]
  · exact f22

theorem good2_of_fix (k : Fin 3) (hk : (dg b₁ b₂ k : F) ≠ 0) (g : SUq F δ b₁ b₂)
    (h : Fix k (mat g)) :
    mat g = put k (get k (mat g)) ∧ Good2 (F := F) (c1 b₁ b₂ k) (c2 b₁ b₂ k) (get k (mat g)) := by
  obtain ⟨d1, d2, n1, n2, n12, hall⟩ := idx (b₁ := b₁) (b₂ := b₂) k
  have h0 : mat g k k = 1 := by rw [h k, Matrix.one_apply_eq]
  have h1 : mat g (i1 k) k = 0 := by rw [h, Matrix.one_apply_ne n1]
  have h2 : mat g (i2 k) k = 0 := by rw [h, Matrix.one_apply_ne n2]
  have row : ∀ j, j ≠ k → mat g k j = 0 := fun j hj => by
    have := hf_entry g j k
    rw [gram_ne hj, hf_split k, pr_eq, pr_eq] at this
    simp only [h0, h1, h2, map_one, map_zero, mul_zero, mul_one, add_zero] at this
    have hu : sc (dg b₁ b₂ k : F)⁻¹ * (sc (dg b₁ b₂ k) : QA F δ) = 1 := by
      rw [← sc_mul, inv_mul_cancel₀ hk, sc_one]
    linear_combination sc (dg b₁ b₂ k : F)⁻¹ * this - mat g k j * hu
  have h3 := row _ n1
  have h4 := row _ n2
  have e := eq_put_of k (mat g) h0 h1 h2 h3 h4
  refine ⟨e, ?_, ?_⟩
  · rw [← det_put k, ← e, det_mat]
  have f1 := hf_entry g (i1 k) (i1 k)
  have f2 := hf_entry g (i2 k) (i2 k)
  have f3 := hf_entry g (i1 k) (i2 k)
  rw [hf_self, gram_self, d1, nv_split k, pr_eq, n2k, sc_inj'] at f1
  rw [hf_self, gram_self, d2, nv_split k, pr_eq, n2k, sc_inj'] at f2
  rw [gram_ne n12, hf_split k, pr_eq, pr_eq] at f3
  simp only [h3, h4, nq_zero, mul_zero, zero_mul, zero_add] at f1 f2 f3
  rw [get_eq]
  exact ⟨f1, f2, f3⟩

/-- The block of `u` for plane `k`. -/
abbrev bk (b₁ b₂ : ℕ) (k : Fin 3) (u : Quat a b) : B2 (QA F δ) :=
  bq (c1 b₁ b₂ k) (c2 b₁ b₂ k) u

/-- `SL₁(-δ, -c₁c₂) → SU₃` in plane `k`. -/
def putHom (k : Fin 3) (ha : a = -δ) (hb : b = -((c1 b₁ b₂ k : F) * c2 b₁ b₂ k)) :
    SL1 a b →* SUq F δ b₁ b₂ where
  toFun u := ofSU (put k (bk b₁ b₂ k u.val)) (inSU_put k (good2_bq ha hb u))
  map_one' := mat_inj (by rw [mat_ofSU, mat_one, SL1.val_one, bk, bq_one, put_one])
  map_mul' u w := mat_inj (by rw [mat_mul, mat_ofSU, mat_ofSU, mat_ofSU, SL1.val_mul,
    bk, bq_mul ha hb, put_mul])

theorem mat_putHom (k : Fin 3) (ha : a = -δ) (hb : b = -((c1 b₁ b₂ k : F) * c2 b₁ b₂ k))
    (u : SL1 a b) : mat (putHom k ha hb u) = put k (bk b₁ b₂ k u.val) := rfl

theorem putHom_inj (k : Fin 3) (ha : a = -δ) (hb : b = -((c1 b₁ b₂ k : F) * c2 b₁ b₂ k))
    (h₁ : (c1 b₁ b₂ k : F) ≠ 0) : Function.Injective (putHom k ha hb) := fun u w h => by
  have := congrArg (fun g => get k (mat g)) h
  simp only [mat_putHom, get_put] at this
  exact SL1.ext (by rw [← qb_bq (δ := δ) h₁ (c2 b₁ b₂ k) u.val, ← qb_bq (δ := δ) h₁ (c2 b₁ b₂ k) w.val]; exact congrArg _ this)

theorem mem_range_putHom (k : Fin 3) (ha : a = -δ) (hb : b = -((c1 b₁ b₂ k : F) * c2 b₁ b₂ k))
    (hk : (dg b₁ b₂ k : F) ≠ 0) (h₁ : (c1 b₁ b₂ k : F) ≠ 0) (g : SUq F δ b₁ b₂) :
    g ∈ (putHom k ha hb).range ↔ Fix k (mat g) := by
  constructor
  · rintro ⟨u, rfl⟩; exact fix_put k _
  · intro h
    obtain ⟨e, hg⟩ := good2_of_fix k hk g h
    obtain ⟨u, hu⟩ := exists_bq ha hb h₁ hg
    exact ⟨u, mat_inj (by rw [mat_putHom, bk, hu, ← e])⟩

theorem fix_zero {R : Type} [CommRing R] (g : M3 R) : Fix 0 g ↔ InH g :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]⟩

theorem map_put {E : Type} [Field E] (f : F →+* E) (k : Fin 3) (u : Quat a b) :
    (put k (bk (δ := δ) b₁ b₂ k u)).map (mapQ f) = put k (bk b₁ b₂ k (qmap f u)) := by
  fin_cases k <;> refine Matrix.ext fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    ext <;> simp [put, bk, bq, blk, top]

end Alg

end

end PlaneLib
