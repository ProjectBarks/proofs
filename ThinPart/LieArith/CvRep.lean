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

public import ThinPart.LieArith.CvFilt
public import ThinPart.Shared.Tor.Symm

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

/-! # Graded faithful representations of a split Lie algebra in standard coordinates -/

open Shared.Tor (cst ev_cst pr)

/-! ### Combinatorics -/

/-- A root in fundamental weight coordinates. -/
def fw (S : RSys) (a : Fin S.r → ℤ) : Fin S.r → ℤ := a ᵥ* S.C

theorem fw_dot (S : RSys) (a μ : Fin S.r → ℤ) : fw S a ⬝ᵥ μ = a ⬝ᵥ (S.C *ᵥ μ) :=
  (dotProduct_mulVec _ _ _).symm

theorem fw_co (S : RSys) (a : Fin S.r → ℤ) (i : Fin S.m) : fw S a ⬝ᵥ S.co i = a ⬝ᵥ S.cor i :=
  fw_dot S a _

@[simp] theorem fw_zero (S : RSys) : fw S 0 = 0 := zero_vecMul _
@[simp] theorem fw_add (S : RSys) (a b : Fin S.r → ℤ) : fw S (a + b) = fw S a + fw S b :=
  add_vecMul _ _ _
@[simp] theorem fw_neg (S : RSys) (a : Fin S.r → ℤ) : fw S (-a) = -fw S a := neg_vecMul _ _
@[simp] theorem fw_sub (S : RSys) (a b : Fin S.r → ℤ) : fw S (a - b) = fw S a - fw S b :=
  sub_vecMul _ _ _
theorem fw_smul (S : RSys) (k : ℤ) (a : Fin S.r → ℤ) : fw S (k • a) = k • fw S a :=
  smul_vecMul _ _ _

/-- A multiple of a coweight in coroot coordinates. -/
def lift (S : RSys) (ν : Fin S.r → ℤ) : Fin S.r → ℤ := S.C.det • (S.C.adjugate *ᵥ ν)

theorem lift_spec (S : RSys) (ν : Fin S.r → ℤ) : S.C *ᵥ lift S ν = (S.C.det * S.C.det) • ν := by
  rw [lift, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul]

theorem det_sq_pos (S : RSys) : 0 < S.C.det * S.C.det := mul_self_pos.2 S.det

theorem ev_lift (S : RSys) (ν : Fin S.r → ℤ) (i : Fin S.m) :
    S.ev (S.C *ᵥ lift S ν) i = S.C.det * S.C.det * S.ev ν i := by
  rw [lift_spec]; exact congrFun (mulVec_smul _ _ _) i

theorem fw_inj (S : RSys) : Function.Injective (fw S) := fun a b h => by
  have := congrArg (· ᵥ* S.C.adjugate) h
  simp only [fw, vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one] at this
  exact funext fun j => mul_left_cancel₀ S.det (congrFun this j)

/-- Combinatorial data: a root system, a numbering of the frame, and weights. -/
structure Dat where
  S : RSys
  D : ℕ
  ix : S.Ix ≃ Fin D
  n : ℕ
  /-- Weights of the representation in fundamental weight coordinates. -/
  wt : Fin n → Fin S.r → ℤ

namespace Dat
variable (X : Dat)

/-- Weight of a coordinate of the Lie algebra in root coordinates. -/
def rw' (i : Fin X.D) : Fin X.S.r → ℤ := X.S.wt (X.ix.symm i)

/-- Degree of a coordinate of the Lie algebra for `μ` in coroot coordinates. -/
def dl (μ : Fin X.S.r → ℤ) (i : Fin X.D) : ℤ := X.rw' i ⬝ᵥ (X.S.C *ᵥ μ)

/-- Degree of a coordinate of the representation. -/
def dv (μ : Fin X.S.r → ℤ) (a : Fin X.n) : ℤ := X.wt a ⬝ᵥ μ

@[simp] theorem rw'_ix (a : X.S.Ix) : X.rw' (X.ix a) = X.S.wt a := by simp [rw']
@[simp] theorem dl_ix (μ : Fin X.S.r → ℤ) (a : X.S.Ix) :
    X.dl μ (X.ix a) = X.S.wt a ⬝ᵥ (X.S.C *ᵥ μ) := by simp [dl]

theorem dl_neg (μ : Fin X.S.r → ℤ) : X.dl (-μ) = -X.dl μ := by
  ext i; simp [dl, mulVec_neg]
theorem dv_neg (μ : Fin X.S.r → ℤ) : X.dv (-μ) = -X.dv μ := by ext i; simp [dv]

end Dat

/-- The standard dual basis. -/
def stdB {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} (F : Type) [CommRing F]
    (ix : ι ≃ Fin D) : DBas ι D F where
  v a := Pi.single (ix a) 1
  w a := Pi.single (ix a) 1
  dual a b := by simp [Pi.single_apply, eq_comm]
  recon x := by
    simp only [single_dotProduct, one_mul]
    rw [Equiv.sum_comp ix fun i => x i • (Pi.single i 1 : Vec D F), ← pi_eq_sum_univ']

/-- Pairs of an element of `GL_n` and its adjoint image. -/
abbrev Pr (X : Dat) (F : Type) [Field F] := (Mat X.n F)ˣ × (Mat X.D F)ˣ

/-- The action of a pair on the Lie algebra. -/
def ac {X : Dat} {F : Type} [Field F] (u : Pr X F) (x : Vec X.D F) : Vec X.D F :=
  (u.2 : Mat X.D F) *ᵥ x

section Ac
variable {X : Dat} {F : Type} [Field F] (u v : Pr X F) (x y : Vec X.D F)
@[simp] theorem ac_mul : ac (u * v) x = ac u (ac v x) := by simp [ac, mulVec_mulVec]
@[simp] theorem ac_one : ac (1 : Pr X F) x = x := by simp [ac]
@[simp] theorem ac_inv_ac : ac u⁻¹ (ac u x) = x := by rw [← ac_mul]; simp
@[simp] theorem ac_ac_inv : ac u (ac u⁻¹ x) = x := by rw [← ac_mul]; simp
@[simp] theorem ac_add : ac u (x + y) = ac u x + ac u y := mulVec_add _ _ _
@[simp] theorem ac_sub : ac u (x - y) = ac u x - ac u y := mulVec_sub _ _ _
@[simp] theorem ac_smul (r : F) : ac u (r • x) = r • ac u x := mulVec_smul _ _ _
@[simp] theorem ac_neg : ac u (-x) = -ac u x := mulVec_neg _ _
@[simp] theorem ac_zero : ac u 0 = 0 := mulVec_zero _
theorem ac_sum {ι : Type} (s : Finset ι) (f : ι → Vec X.D F) :
    ac u (∑ i ∈ s, f i) = ∑ i ∈ s, ac u (f i) := mulVec_sum _ _ _
theorem ac_single (i j : Fin X.D) : ac u (Pi.single j 1) i = (u.2 : Mat X.D F) i j := by
  simp [ac]
end Ac

/-- A faithful representation of a split Lie algebra whose frame is the standard basis,
diagonalized by the Cartan subalgebra. -/
structure Rep (X : Dat) (F : Type) [Field F] where
  c : Bracket X.D F
  hc : IsSemisimple c
  R : RFr X.S c
  std : R.toDBas = stdB F X.ix
  τ : Vec X.D F →ₗ[F] Mat X.n F
  inj : Function.Injective τ
  hom : ∀ x y, τ (br c x y) = τ x * τ y - τ y * τ x
  /-- The simple coroots act diagonally by the weights. -/
  diag : ∀ j, τ (R.cart (cst F (X.S.C *ᵥ Pi.single j 1))) = diagonal fun a => (X.wt a j : F)

namespace Rep
variable {X : Dat} {F : Type} [Field F] (P : Rep X F)

theorem v_eq (a : X.S.Ix) : P.R.v a = Pi.single (X.ix a) 1 := by rw [P.std]; rfl

@[simp] theorem co_eq (a : X.S.Ix) (x : Vec X.D F) : P.R.co a x = x (X.ix a) := by
  rw [DBas.co_apply, P.std]; simp [stdB]

theorem dg_eq (d : X.S.Ix → F) : P.R.dg d = diagonal fun i => d (X.ix.symm i) :=
  (P.R.eq_dg fun a => by
    rw [v_eq, diagonal_mulVec_single]; ext i
    by_cases h : i = X.ix a <;> simp [h]).symm

theorem sum_coord (x : Vec X.D F) : ∑ a, x (X.ix a) • P.R.v a = x := by
  simpa using P.R.sum_co x

/-- The Cartan point of `μ` in coroot coordinates. -/
def H (μ : Fin X.S.r → ℤ) : Vec X.D F := P.R.cart (cst F (X.S.C *ᵥ μ))

/-- `cart` as a linear map. -/
def cartL : (Fin X.S.r → F) →ₗ[F] Vec X.D F where
  toFun := P.R.cart
  map_add' := P.R.cart_add
  map_smul' := P.R.cart_smul

theorem cst_add {r : ℕ} (a b : Fin r → ℤ) : cst F (a + b) = cst F a + cst F b := by
  ext; simp [cst]
theorem cst_smul {r : ℕ} (k : ℤ) (a : Fin r → ℤ) : cst F (k • a) = (k : F) • cst F a := by
  ext; simp [cst]
theorem cst_sum {r : ℕ} {ι : Type} (s : Finset ι) (a : ι → Fin r → ℤ) :
    cst F (∑ i ∈ s, a i) = ∑ i ∈ s, cst F (a i) := by ext; simp [cst, Finset.sum_apply]

theorem τ_H (μ : Fin X.S.r → ℤ) : P.τ (P.H μ) = dgZ (X.dv μ) := by
  have hμ : μ = ∑ j, μ j • (Pi.single j 1 : Fin X.S.r → ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have : P.H μ = ∑ j, (μ j : F) • P.R.cart (cst F (X.S.C *ᵥ Pi.single j 1)) := by
    conv_lhs => rw [H, hμ]
    rw [mulVec_sum, cst_sum]
    change P.cartL _ = _
    rw [map_sum]
    exact sum_congr rfl fun j _ => by rw [mulVec_smul, cst_smul, map_smul]; rfl
  rw [this, map_sum]
  simp only [map_smul, P.diag]
  ext a b
  simp only [dgZ, Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs
  · simp [Dat.dv, dotProduct, mul_comm]
  · simp

theorem ad_H (μ : Fin X.S.r → ℤ) : ad P.c (P.H μ) = dgZ (X.dl μ) := by
  rw [H, P.R.ad_cart, dg_eq, dgZ]
  congr 1; ext i; rw [X.S.evI_cast, X.S.evI_eq]; rfl

theorem br_H (μ : Fin X.S.r → ℤ) (x : Vec X.D F) (i : Fin X.D) :
    br P.c (P.H μ) x i = X.dl μ i * x i := by
  rw [← ad_mulVec, ad_H, dgZ, mulVec_diagonal]

theorem H_co (i : Fin X.S.m) : P.H (X.S.co i) = P.R.cart (cst F (X.S.cor i)) := rfl

theorem H_add (μ μ' : Fin X.S.r → ℤ) : P.H (μ + μ') = P.H μ + P.H μ' := by
  rw [H, mulVec_add, cst_add, P.R.cart_add]; rfl

theorem H_smul (k : ℤ) (μ : Fin X.S.r → ℤ) : P.H (k • μ) = (k : F) • P.H μ := by
  rw [H, mulVec_smul, cst_smul, P.R.cart_smul]; rfl

theorem H_sub (μ μ' : Fin X.S.r → ℤ) : P.H (μ - μ') = P.H μ - P.H μ' := by
  rw [eq_sub_iff_add_eq, ← H_add, sub_add_cancel]

theorem cart_apply (t : Fin X.S.r → F) (l : Fin X.S.m) : P.R.cart t (X.ix (.inr l)) = 0 := by
  exact (P.co_eq _ _).symm.trans (P.R.co_cart_inr _ _)

theorem upV_cart (t : Fin X.S.r → F) (μ : Fin X.S.r → ℤ) : UpV (X.dl μ) 0 (P.R.cart t) :=
  fun i hi => by
    obtain ⟨a, rfl⟩ := X.ix.surjective i
    rcases a with j | j
    · simp [RSys.wt] at hi
    · exact P.cart_apply _ _

variable [CharZero F]

/-- The shift of a root vector in the representation. -/
theorem shift {i : Fin X.S.m} {a b : Fin X.n} (h : P.τ (P.R.e i) a b ≠ 0) :
    X.wt a = X.wt b + fw X.S (X.S.A i) := by
  ext j
  have := congrFun (congrFun (P.hom (P.H (Pi.single j 1)) (P.R.e i)) a) b
  rw [H, P.R.br_cart_e, ev_cst, map_smul, ← H, τ_H] at this
  simp only [dgZ, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    smul_eq_mul] at this
  have e : X.S.ev (X.S.C *ᵥ Pi.single j 1) i = fw X.S (X.S.A i) j := by
    have := fw_dot X.S (X.S.A i) (Pi.single j 1)
    rw [dotProduct_single, mul_one] at this; exact this.symm
  rw [e] at this
  simp only [Dat.dv, dotProduct_single, mul_one] at this
  refine Int.cast_injective (α := F) (mul_right_cancel₀ h ?_)
  rw [Pi.add_apply]; push_cast; linear_combination -this

theorem shift_l {a b d : X.S.Ix} (h : P.c (X.ix a) (X.ix b) (X.ix d) ≠ 0) :
    X.S.wt d = X.S.wt a + X.S.wt b := by
  by_contra hne
  have := P.R.co_br_eq_zero P.hc hne
  rw [co_eq, v_eq, v_eq, br_single] at this
  exact h this

theorem shift_l' {i j l : Fin X.D} (h : P.c i j l ≠ 0) : X.rw' l = X.rw' i + X.rw' j := by
  obtain ⟨a, rfl⟩ := X.ix.surjective i
  obtain ⟨b, rfl⟩ := X.ix.surjective j
  obtain ⟨d, rfl⟩ := X.ix.surjective l
  simpa using P.shift_l h

theorem dl_br {μ : Fin X.S.r → ℤ} {i j l : Fin X.D} (h : P.c i j l ≠ 0) :
    X.dl μ l = X.dl μ i + X.dl μ j := by
  simp only [Dat.dl, P.shift_l' h, add_dotProduct]

theorem up_ad {μ : Fin X.S.r → ℤ} {k : ℤ} {x : Vec X.D F} (hx : UpV (X.dl μ) k x) :
    Up (X.dl μ) k (ad P.c x) := fun l j hl => by
  change ∑ i, x i * P.c i j l = 0
  refine sum_eq_zero fun i _ => ?_
  by_cases h : P.c i j l = 0
  · rw [h, mul_zero]
  · rw [hx i (by have := P.dl_br (μ := μ) h; omega), zero_mul]

theorem up_τ {μ : Fin X.S.r → ℤ} {k : ℤ} {x : Vec X.D F} (hx : UpV (X.dl μ) k x) :
    Up (X.dv μ) k (P.τ x) := by
  rw [← P.sum_coord x, map_sum]
  refine Up.sum fun a _ => ?_
  by_cases h : X.dl μ (X.ix a) < k
  · rw [hx _ h, zero_smul, map_zero]; exact Up.zero _
  rw [map_smul]
  refine Up.smul (fun p q hpq => ?_) _
  rcases a with j | i
  · have := congrFun (congrFun (P.hom (P.H μ) (P.R.cart (Pi.single j 1))) p) q
    rw [H, P.R.br_cart_cart, map_zero, ← H, τ_H, P.R.cart_single] at this
    simp only [dgZ, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply] at this
    by_contra h0
    have : X.dv μ p = X.dv μ q := Int.cast_injective (α := F)
      (mul_right_cancel₀ h0 (by linear_combination -this))
    simp [RSys.wt] at h; omega
  · by_contra h0
    have := congrArg (· ⬝ᵥ μ) (P.shift h0)
    simp only [add_dotProduct, fw_dot] at this
    simp only [Dat.dl, Dat.rw'_ix, RSys.wt] at h
    simp only [Dat.dv] at hpq; omega

end Rep

end

end LieArith.Cv
