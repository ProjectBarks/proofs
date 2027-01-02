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

public import ThinPart.LieArith.LieBasic
public import ThinPart.LieArith.RSys

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! ### Dual bases in coordinates -/

/-- A basis of `Vec D F` with its dual basis, both given in coordinates. -/
structure DBas (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) (F : Type) [CommRing F] where
  v : ι → Vec D F
  w : ι → Vec D F
  dual : ∀ a b, w a ⬝ᵥ v b = if a = b then 1 else 0
  recon : ∀ x : Vec D F, ∑ a, (w a ⬝ᵥ x) • v a = x

namespace DBas

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {F : Type} [CommRing F]
  (B : DBas ι D F)

/-- The coordinate functional. -/
def co (a : ι) : Vec D F →ₗ[F] F where
  toFun x := B.w a ⬝ᵥ x
  map_add' := dotProduct_add _
  map_smul' r x := dotProduct_smul r _ _

theorem co_apply (a : ι) (x : Vec D F) : B.co a x = B.w a ⬝ᵥ x := rfl

@[simp] theorem co_v (a b : ι) : B.co a (B.v b) = if a = b then 1 else 0 := B.dual a b

theorem co_v_self (a : ι) : B.co a (B.v a) = 1 := by simp

theorem sum_co (x : Vec D F) : ∑ a, B.co a x • B.v a = x := B.recon x

theorem co_sum (t : ι → F) (a : ι) : B.co a (∑ b, t b • B.v b) = t a := by simp

theorem ext {x y : Vec D F} (h : ∀ a, B.co a x = B.co a y) : x = y := by
  rw [← B.sum_co x, ← B.sum_co y]; simp only [h]

theorem mat_ext {M N : Mat D F} (h : ∀ a, M *ᵥ B.v a = N *ᵥ B.v a) : M = N :=
  toLin'.injective (LinearMap.ext fun x => by
    rw [← B.sum_co x, map_sum, map_sum]
    exact sum_congr rfl fun a _ => by rw [map_smul, map_smul, toLin'_apply, toLin'_apply, h])

/-- The diagonal matrix in this basis. -/
def dg (d : ι → F) : Mat D F := ∑ a, d a • vecMulVec (B.v a) (B.w a)

theorem dg_mulVec (d : ι → F) (x : Vec D F) : B.dg d *ᵥ x = ∑ a, (d a * B.co a x) • B.v a := by
  rw [dg, sum_mulVec]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, co_apply]

@[simp] theorem dg_v (d : ι → F) (a : ι) : B.dg d *ᵥ B.v a = d a • B.v a := by
  rw [dg_mulVec]; simp

@[simp] theorem co_dg (d : ι → F) (x : Vec D F) (a : ι) : B.co a (B.dg d *ᵥ x) = d a * B.co a x := by
  rw [dg_mulVec, co_sum]

theorem eq_dg {M : Mat D F} {d : ι → F} (h : ∀ a, M *ᵥ B.v a = d a • B.v a) : M = B.dg d :=
  B.mat_ext fun a => by rw [h, dg_v]

theorem dg_mul (d d' : ι → F) : B.dg d * B.dg d' = B.dg (d * d') :=
  B.eq_dg fun a => by rw [← mulVec_mulVec, dg_v, mulVec_smul, dg_v, smul_smul, Pi.mul_apply,
    mul_comm]

theorem dg_one : B.dg 1 = 1 := (B.eq_dg fun a => by simp).symm

theorem dg_pow (d : ι → F) (n : ℕ) : B.dg d ^ n = B.dg (d ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, dg_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, dg_mul]

theorem dg_add (d d' : ι → F) : B.dg d + B.dg d' = B.dg (d + d') :=
  B.eq_dg fun a => by rw [add_mulVec, dg_v, dg_v, Pi.add_apply, add_smul]

theorem dg_sub (d d' : ι → F) : B.dg d - B.dg d' = B.dg (d - d') :=
  B.eq_dg fun a => by rw [sub_mulVec, dg_v, dg_v, Pi.sub_apply, sub_smul]

theorem dg_smul (r : F) (d : ι → F) : r • B.dg d = B.dg (r • d) :=
  B.eq_dg fun a => by rw [smul_mulVec, dg_v, Pi.smul_apply, smul_smul, smul_eq_mul]

theorem trace_dg (d : ι → F) : trace (B.dg d) = ∑ a, d a := by
  simp [dg, trace_vecMulVec, dotProduct_comm (B.v _), B.dual]

theorem trace_eq (M : Mat D F) : trace M = ∑ a, B.co a (M *ᵥ B.v a) := by
  conv_lhs => rw [← Matrix.mul_one M, ← B.dg_one]
  rw [dg, mul_sum, trace_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Pi.one_apply, one_smul, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, co_apply]

theorem dg_injective : Function.Injective B.dg := fun d d' h => funext fun a => by
  have := congrArg (fun M => B.co a (M *ᵥ B.v a)) h
  simpa using this

/-- The diagonal unit in this basis. -/
def dgu : (ι → Fˣ) →* (Mat D F)ˣ where
  toFun d := ⟨B.dg fun a => d a, B.dg fun a => (d a)⁻¹.1,
    by rw [dg_mul, ← B.dg_one]; congr 1; ext a; simp,
    by rw [dg_mul, ← B.dg_one]; congr 1; ext a; simp⟩
  map_one' := Units.ext B.dg_one
  map_mul' d d' := Units.ext (B.dg_mul _ _).symm

theorem coe_dgu (d : ι → Fˣ) : (B.dgu d : Mat D F) = B.dg fun a => d a := rfl

/-- Base change. -/
def map {F' : Type} [CommRing F'] (f : F →+* F') : DBas ι D F' where
  v a := f ∘ B.v a
  w a := f ∘ B.w a
  dual a b := by
    rw [← RingHom.map_dotProduct, B.dual]; split_ifs <;> simp
  recon x := by
    have h : (∑ a, vecMulVec (B.v a) (B.w a) : Mat D F) = 1 := by
      have := B.dg_one
      simpa [dg] using this
    have h' : (∑ a, vecMulVec (f ∘ B.v a) (f ∘ B.w a) : Mat D F') = 1 := by
      rw [← Matrix.map_one f (map_zero f) (map_one f), ← h]
      ext i j
      simp [vecMulVec, Matrix.sum_apply]
    conv_rhs => rw [← one_mulVec x, ← h', sum_mulVec]
    simp only [vecMulVec_mulVec, op_smul_eq_smul]

end DBas

/-- Dual basis from a `Basis`. -/
def DBas.ofBasis {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {F : Type} [CommRing F]
    (b : Module.Basis ι F (Vec D F)) : DBas ι D F :=
  have h : ∀ a x, (fun i => b.repr (Pi.single i 1) a) ⬝ᵥ x = b.repr x a := fun a x => by
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp [dotProduct, mul_comm]
  { v := b
    w := fun a i => b.repr (Pi.single i 1) a
    dual := fun a a' => by rw [h, b.repr_self, Finsupp.single_apply]; simp [eq_comm]
    recon := fun x => by simp only [h, b.sum_repr] }

/-! ### Root frames -/

/-- Index of a root frame: fundamental coweights and roots. -/
abbrev RSys.Ix (S : RSys) := Fin S.r ⊕ Fin S.m

/-- The weight of a basis vector. -/
def RSys.wt (S : RSys) : S.Ix → Fin S.r → ℤ
  | .inl _ => 0
  | .inr i => S.A i

/-- The value of a coweight on the weight of a basis vector. -/
def RSys.evI (S : RSys) {R : Type} [CommRing R] (t : Fin S.r → R) : S.Ix → R
  | .inl _ => 0
  | .inr i => S.ev t i

/-- A root frame of a bracket: a basis of fundamental coweights and normalized root vectors. -/
structure RFr (S : RSys) {D : ℕ} {F : Type} [CommRing F] (c : Bracket D F)
    extends DBas S.Ix D F where
  comm : ∀ i j, br c (v (.inl i)) (v (.inl j)) = 0
  act : ∀ j i, br c (v (.inl j)) (v (.inr i)) = (S.A i j : F) • v (.inr i)
  opp : ∀ i, br c (v (.inr i)) (v (.inr (S.neg i))) = ∑ j, (S.cor i j : F) • v (.inl j)
  sum_ne : ∀ i j l, S.A l = S.A i + S.A j → br c (v (.inr i)) (v (.inr j)) ≠ 0

namespace RFr

variable {S : RSys} {D : ℕ} {F : Type} [Field F] {c : Bracket D F} (R : RFr S c)

/-- The `j`-th fundamental coweight. -/
abbrev h (j : Fin S.r) : Vec D F := R.v (.inl j)

/-- The `i`-th root vector. -/
abbrev e (i : Fin S.m) : Vec D F := R.v (.inr i)

/-- The point of the Cartan subalgebra with given coordinates. -/
def cart (t : Fin S.r → F) : Vec D F := ∑ j, t j • R.h j

@[simp] theorem co_cart_inl (t : Fin S.r → F) (j : Fin S.r) : R.co (.inl j) (R.cart t) = t j := by
  simp [cart]

@[simp] theorem co_cart_inr (t : Fin S.r → F) (i : Fin S.m) : R.co (.inr i) (R.cart t) = 0 := by
  simp [cart]

theorem cart_injective : Function.Injective R.cart := fun t t' h => funext fun j => by
  simpa using congrArg (R.co (.inl j)) h

theorem eq_cart {x : Vec D F} (hx : ∀ i, R.co (.inr i) x = 0) :
    x = R.cart fun j => R.co (.inl j) x := R.toDBas.ext fun a => by
  rcases a with j | i
  · simp
  · simp [hx]

theorem br_h_v (j : Fin S.r) (a : S.Ix) : br c (R.h j) (R.v a) = (S.wt a j : F) • R.v a := by
  rcases a with i | i
  · simp [RSys.wt, R.comm j i]
  · exact R.act j i

theorem ad_h (j : Fin S.r) : ad c (R.h j) = R.dg fun a => (S.wt a j : F) :=
  R.eq_dg fun a => by rw [ad_mulVec, br_h_v]

theorem co_br_h (j : Fin S.r) (x : Vec D F) (a : S.Ix) :
    R.co a (br c (R.h j) x) = (S.wt a j : F) * R.co a x := by
  rw [← ad_mulVec, ad_h, R.co_dg]

theorem ad_cart (t : Fin S.r → F) : ad c (R.cart t) = R.dg (S.evI t) :=
  R.eq_dg fun a => by
    rw [ad_mulVec]
    change brL c (R.cart t) (R.v a) = _
    rw [cart, map_sum, LinearMap.sum_apply]
    change ∑ j, br c (t j • R.h j) (R.v a) = _
    simp only [br_smul_left, br_h_v, smul_smul, ← sum_smul]
    rcases a with j | i
    · simp [RSys.wt, RSys.evI]
    · simp [RSys.wt, RSys.evI, RSys.ev_apply, mul_comm]

theorem br_cart_e (t : Fin S.r → F) (i : Fin S.m) : br c (R.cart t) (R.e i) = S.ev t i • R.e i := by
  rw [← ad_mulVec, ad_cart, R.dg_v]; rfl

theorem br_cart_cart (t t' : Fin S.r → F) : br c (R.cart t) (R.cart t') = 0 :=
  R.toDBas.ext fun a => by
    rw [← ad_mulVec, ad_cart, R.co_dg, map_zero]
    rcases a with j | i
    · simp [RSys.evI]
    · simp

theorem e_ne_zero (i : Fin S.m) : R.e i ≠ 0 := fun h => by
  simpa using congrArg (R.co (.inr i)) h

theorem h_ne_zero (j : Fin S.r) : R.h j ≠ 0 := fun h => by
  simpa using congrArg (R.co (.inl j)) h

/-- The torus element with values `z` on the simple roots. -/
def tor {G : Type} [CommGroup G] (z : Fin S.r → G) : S.Ix → G := fun a => mono z (S.wt a)

@[simp] theorem tor_inl {G : Type} [CommGroup G] (z : Fin S.r → G) (j : Fin S.r) :
    tor (S := S) z (.inl j) = 1 := mono_zero z

@[simp] theorem tor_inr {G : Type} [CommGroup G] (z : Fin S.r → G) (i : Fin S.m) :
    tor (S := S) z (.inr i) = mono z (S.A i) := rfl

/-- The torus of the frame. -/
def T : (Fin S.r → Fˣ) →* (Mat D F)ˣ :=
  R.dgu.comp ⟨⟨tor, funext fun a => mono_one _⟩, fun z z' => funext fun a => mono_mul z z' _⟩

theorem coe_T (z : Fin S.r → Fˣ) : (R.T z : Mat D F) = R.dg fun a => ((tor z a : Fˣ) : F) := rfl

theorem T_e (z : Fin S.r → Fˣ) (i : Fin S.m) :
    (R.T z : Mat D F) *ᵥ R.e i = ((mono z (S.A i) : Fˣ) : F) • R.e i := R.dg_v _ _

theorem T_h (z : Fin S.r → Fˣ) (j : Fin S.r) : (R.T z : Mat D F) *ᵥ R.h j = R.h j := by
  rw [coe_T, R.dg_v]; simp

theorem T_injective : Function.Injective R.T := fun z z' h => funext fun j => by
  have := R.dg_injective (congrArg Units.val h)
  have h2 := congrFun this (.inr (S.s j))
  exact Units.ext (by simpa [S.A_s] using h2)

theorem trace_T (z : Fin S.r → Fˣ) :
    trace (R.T z : Mat D F) = S.r + ∑ i, ((mono z (S.A i) : Fˣ) : F) := by
  rw [coe_T, R.trace_dg, Fintype.sum_sum_type]; simp

/-- The frame as a `Basis`. -/
def basis : Module.Basis S.Ix F (Vec D F) :=
  Module.Basis.ofEquivFun
    { toFun := fun x a => R.co a x
      invFun := fun t => ∑ a, t a • R.v a
      map_add' := fun x y => funext fun a => map_add _ _ _
      map_smul' := fun r x => funext fun a => map_smul _ _ _
      left_inv := R.sum_co
      right_inv := fun t => funext (R.co_sum t) }

include R in
theorem card_eq : S.r + S.m = D := by
  simpa using (finrank_eq_card_basis R.basis).symm

/-- The diagonal entry of `ad` of a Cartan point. -/
theorem co_br_cart (t : Fin S.r → F) (x : Vec D F) (a : S.Ix) :
    R.co a (br c (R.cart t) x) = S.evI t a * R.co a x := by
  rw [← ad_mulVec, ad_cart, R.co_dg]

theorem cart_single (j : Fin S.r) : R.cart (Pi.single j 1) = R.h j := by
  simp [cart, Pi.single_apply]

theorem br_opp (i : Fin S.m) : br c (R.e i) (R.e (S.neg i)) = R.cart fun j => (S.cor i j : F) :=
  R.opp i

theorem cart_add (t t' : Fin S.r → F) : R.cart (t + t') = R.cart t + R.cart t' := by
  simp [cart, add_smul, sum_add_distrib]

theorem cart_smul (r : F) (t : Fin S.r → F) : R.cart (r • t) = r • R.cart t := by
  simp [cart, smul_sum, smul_smul]

/-- A linear map is determined by its values on the frame. -/
theorem lin_ext {M : Type} [AddCommGroup M] [Module F M] {f g : Vec D F →ₗ[F] M}
    (h : ∀ a, f (R.v a) = g (R.v a)) : f = g :=
  LinearMap.ext fun x => by
    rw [← R.sum_co x, map_sum, map_sum]
    exact sum_congr rfl fun a _ => by rw [map_smul, map_smul, h]

variable [CharZero F]

/-- Grading of the bracket. -/
theorem co_br_eq_zero (hc : IsSemisimple c) {a b d : S.Ix} (h : S.wt d ≠ S.wt a + S.wt b) :
    R.co d (br c (R.v a) (R.v b)) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have := congrArg (R.co d) (hc.jacobi (R.h j) (R.v a) (R.v b))
  rw [co_br_h, br_h_v, br_h_v, br_smul_left, br_smul_right, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ← add_mul, ← Int.cast_add, ← sub_eq_zero, ← sub_mul] at this
  refine (mul_eq_zero.1 this).resolve_left fun e => hj ?_
  exact_mod_cast sub_eq_zero.1 e

theorem eq_smul_e {x : Vec D F} {i : Fin S.m}
    (hx : ∀ j, br c (R.h j) x = (S.A i j : F) • x) : x = R.co (.inr i) x • R.e i :=
  R.toDBas.ext fun a => by
    by_cases ha : a = .inr i
    · subst ha; simp
    · have hw : S.wt a ≠ S.A i := by
        rcases a with j | l
        · exact (S.ne i).symm
        · exact fun e => ha (by rw [S.inj e])
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
      have := congrArg (R.co a) (hx j)
      rw [co_br_h, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at this
      rw [(mul_eq_zero.1 this).resolve_left fun e => hj (by exact_mod_cast sub_eq_zero.1 e)]
      simp [ha]

theorem eq_cart_of_comm {x : Vec D F} (hx : ∀ j, br c (R.h j) x = 0) :
    x = R.cart fun j => R.co (.inl j) x := R.eq_cart fun i => by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.ne i)
  have := congrArg (R.co (.inr i)) (hx j)
  rw [co_br_h, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_left fun e => hj (by exact_mod_cast e)

theorem T_mem (hc : IsSemisimple c) (z : Fin S.r → Fˣ) : R.T z ∈ autGroup c := by
  have : (brL c).compr₂ (toLin' (R.T z : Mat D F)) =
      (brL c).compl₁₂ (toLin' (R.T z : Mat D F)) (toLin' (R.T z : Mat D F)) :=
    R.lin_ext fun a => R.lin_ext fun b => by
      change (R.T z : Mat D F) *ᵥ br c (R.v a) (R.v b) =
        br c ((R.T z : Mat D F) *ᵥ R.v a) ((R.T z : Mat D F) *ᵥ R.v b)
      rw [coe_T, R.dg_v, R.dg_v, br_smul_left, br_smul_right]
      refine R.toDBas.ext fun d => ?_
      rw [R.co_dg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      by_cases h : S.wt d = S.wt a + S.wt b
      · rw [tor, h, mono_add, Units.val_mul, mul_assoc]; rfl
      · simp [R.co_br_eq_zero hc h]
  exact LinearMap.congr_fun₂ this

theorem br_e_e (hc : IsSemisimple c) {i j l : Fin S.m} (h : S.A l = S.A i + S.A j) :
    ∃ u : F, u ≠ 0 ∧ br c (R.e i) (R.e j) = u • R.e l := by
  have e : br c (R.e i) (R.e j) = R.co (.inr l) (br c (R.e i) (R.e j)) • R.e l :=
    R.toDBas.ext fun a => by
      by_cases ha : a = .inr l
      · subst ha; simp
      · rw [R.co_br_eq_zero hc]
        · simp [ha]
        · intro e
          change S.wt a = S.A i + S.A j at e
          rw [← h] at e
          rcases a with j | l'
          · exact S.ne l e.symm
          · exact ha (by rw [S.inj e])
  exact ⟨_, fun h0 => R.sum_ne i j l h (by rw [e, h0, zero_smul]), e⟩

theorem br_e_e_eq_zero (hc : IsSemisimple c) {i j : Fin S.m} (hj : j ≠ S.neg i)
    (h : ∀ l, S.A l ≠ S.A i + S.A j) : br c (R.e i) (R.e j) = 0 :=
  R.toDBas.ext fun a => by
    rw [map_zero, R.co_br_eq_zero hc]
    rcases a with a | l
    · intro e
      refine hj (S.inj ?_)
      rw [S.A_neg]
      exact eq_neg_of_add_eq_zero_right e.symm
    · exact h l

/-! ### Transport of frames -/

/-- A map between frames that respects the bracket and the Cartan subalgebras. -/
structure Tr {c' : Bracket D F} (R : RFr S c) (R' : RFr S c') where
  σ : F →+* F
  f : Vec D F →+ Vec D F
  smul : ∀ (r : F) x, f (r • x) = σ r • f x
  br : ∀ x y, f (br c x y) = br c' (f x) (f y)
  inj : Function.Injective f
  cart : ∀ j, ∃ t, f (R.h j) = R'.cart t
  cart' : ∀ j, ∃ t, f (R.cart t) = R'.h j

namespace Tr

variable {R} {c' : Bracket D F} {R' : RFr S c'} (τ : Tr R R')

theorem map_cart (t : Fin S.r → F) : ∃ t', τ.f (R.cart t) = R'.cart t' := by
  choose u hu using τ.cart
  refine ⟨∑ j, τ.σ (t j) • u j, ?_⟩
  rw [RFr.cart, map_sum]
  simp only [τ.smul, hu, RFr.cart, Finset.sum_apply, Pi.smul_apply, sum_smul, smul_sum, smul_smul,
    smul_eq_mul]
  exact sum_comm

theorem exists_e (i : Fin S.m) : ∃ (l : Fin S.m) (u : F), u ≠ 0 ∧ τ.f (R.e i) = u • R'.e l := by
  choose t ht using τ.cart'
  have hev : ∀ j, ThinPart.br c' (R'.h j) (τ.f (R.e i)) = τ.σ (S.ev (t j) i) • τ.f (R.e i) :=
    fun j => by rw [← ht, ← τ.br, br_cart_e, τ.smul]
  have hco : ∀ a j, R'.co a (τ.f (R.e i)) ≠ 0 → (S.wt a j : F) = τ.σ (S.ev (t j) i) :=
    fun a j ha => by
      have := congrArg (R'.co a) (hev j)
      rw [co_br_h, map_smul, smul_eq_mul] at this
      exact mul_right_cancel₀ ha this
  have hne : τ.f (R.e i) ≠ 0 := fun h => R.e_ne_zero i (τ.inj (h.trans (map_zero _).symm))
  obtain ⟨a, ha⟩ : ∃ a, R'.co a (τ.f (R.e i)) ≠ 0 := by
    by_contra! h
    exact hne (R'.toDBas.ext fun a => by rw [h, map_zero])
  rcases a with j | l
  · exfalso
    obtain ⟨j', hj'⟩ := Function.ne_iff.1 (S.ne i)
    obtain ⟨t', ht'⟩ := τ.map_cart (Pi.single j' 1)
    have h1 := τ.br (R.cart (Pi.single j' 1)) (R.e i)
    rw [cart_single, R.act, τ.smul, ← cart_single, ht'] at h1
    have h2 := congrArg (R'.co (.inl j)) h1
    rw [co_br_cart, map_smul, smul_eq_mul, RSys.evI, zero_mul] at h2
    have h3 : τ.σ (S.A i j') = 0 := (mul_eq_zero.1 h2).resolve_right ha
    exact hj' (by exact_mod_cast (map_eq_zero τ.σ).1 h3)
  · exact ⟨l, _, ha, R'.eq_smul_e fun j => by rw [hev, ← hco _ j ha]; rfl⟩

/-- The root to which `i` is sent. -/
def rt (i : Fin S.m) : Fin S.m := (τ.exists_e i).choose

theorem rt_spec (i : Fin S.m) : ∃ u : F, u ≠ 0 ∧ τ.f (R.e i) = u • R'.e (τ.rt i) :=
  (τ.exists_e i).choose_spec

theorem rt_eq {i l : Fin S.m} {u : F} (h : τ.f (R.e i) = u • R'.e l) : τ.rt i = l := by
  obtain ⟨u', hu', h'⟩ := τ.rt_spec i
  by_contra hne
  have := congrArg (R'.co (.inr (τ.rt i))) (h'.symm.trans h)
  simp [hne, hu'] at this

theorem rt_injective : Function.Injective τ.rt := fun i i' h => by
  by_contra hne
  obtain ⟨u, hu, e⟩ := τ.rt_spec i
  obtain ⟨u', hu', e'⟩ := τ.rt_spec i'
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.inj.ne hne)
  have key : ∀ (l : Fin S.m) (u : F), τ.f (R.e l) = u • R'.e (τ.rt i) → u ≠ 0 →
      ThinPart.br c' (τ.f (R.h j)) (R'.e (τ.rt i)) = τ.σ (S.A l j) • R'.e (τ.rt i) :=
    fun l u e hu => smul_right_injective _ hu (by
      change u • _ = u • _
      rw [← br_smul_right, ← e, ← τ.br, R.act, τ.smul, e, smul_comm])
  have := congrArg (R'.co (.inr (τ.rt i))) ((key i u e hu).symm.trans (key i' u' (h ▸ e') hu'))
  simp only [map_smul, R'.co_v_self, smul_eq_mul, mul_one, map_intCast] at this
  exact hj (by exact_mod_cast this)

/-- The permutation of the roots induced by a transport. -/
def perm : Equiv.Perm (Fin S.m) := Equiv.ofBijective τ.rt (Finite.injective_iff_bijective.1
  τ.rt_injective)

theorem perm_apply (i : Fin S.m) : τ.perm i = τ.rt i := rfl

theorem perm_neg (hc' : IsSemisimple c') (i : Fin S.m) : τ.rt (S.neg i) = S.neg (τ.rt i) := by
  obtain ⟨u, hu, e⟩ := τ.rt_spec i
  obtain ⟨u', hu', e'⟩ := τ.rt_spec (S.neg i)
  obtain ⟨t, ht⟩ := τ.map_cart fun j => (S.cor i j : F)
  have h1 := τ.br (R.e i) (R.e (S.neg i))
  rw [br_opp, ht, e, e', br_smul_left, br_smul_right] at h1
  by_contra hne
  have h0 : ThinPart.br c' (R'.e (τ.rt i)) (R'.e (τ.rt (S.neg i))) = 0 :=
    R'.toDBas.ext fun a => by
      rw [map_zero]
      rcases a with j | l
      · refine R'.co_br_eq_zero hc' fun e => hne (S.inj ?_)
        rw [S.A_neg]
        exact eq_neg_of_add_eq_zero_right e.symm
      · have := congrArg (R'.co (.inr l)) h1
        simpa [hu, hu'] using this.symm
  rw [h0, smul_zero, smul_zero] at h1
  have h2 : R.cart (fun j => (S.cor i j : F)) = 0 := τ.inj (by
    rw [ht, h1, map_zero])
  obtain ⟨j, hj⟩ : ∃ j, S.cor i j ≠ 0 := by
    by_contra! h
    have := S.two i
    rw [show S.C *ᵥ S.co i = 0 from funext h] at this
    simp at this
  have := congrArg (R.co (.inl j)) h2
  simp [hj] at this

theorem isAut (hc : IsSemisimple c) (hc' : IsSemisimple c') : S.IsAut τ.perm :=
  RSys.isAut_of_add (fun i j l h => by
    obtain ⟨w, hw, e0⟩ := R.br_e_e hc h
    obtain ⟨u, hu, e⟩ := τ.rt_spec i
    obtain ⟨u', hu', e'⟩ := τ.rt_spec (S.s j)
    obtain ⟨u'', hu'', e''⟩ := τ.rt_spec l
    have h1 := τ.br (R.e i) (R.e (S.s j))
    rw [e0, τ.smul, e, e', e'', br_smul_left, br_smul_right] at h1
    by_contra hne
    have := congrArg (R'.co (.inr (τ.rt l))) h1
    have h0 := R'.co_br_eq_zero hc' (a := .inr (τ.rt i)) (b := .inr (τ.rt (S.s j)))
      (d := .inr (τ.rt l)) hne
    simp only [map_smul, h0] at this
    simp [hw, hu''] at this) (τ.perm_neg hc')

/-- Transport of Cartan points. -/
theorem map_cart_eq (hc : IsSemisimple c) (hc' : IsSemisimple c') (t : Fin S.r → F) :
    τ.f (R.cart t) = R'.cart (RSys.act τ.perm fun j => τ.σ (t j)) := by
  obtain ⟨t', ht'⟩ := τ.map_cart t
  rw [ht']
  congr 1
  refine S.ev_inj (funext fun l => ?_)
  obtain ⟨i, rfl⟩ := τ.perm.surjective l
  rw [(τ.isAut hc hc').ev_act]
  obtain ⟨u, hu, e⟩ := τ.rt_spec i
  have h1 := τ.br (R.cart t) (R.e i)
  rw [br_cart_e, τ.smul, ht', e, br_smul_right, br_cart_e, smul_comm] at h1
  have := congrArg (R'.co (.inr (τ.rt i))) h1
  simp only [map_smul, R'.co_v_self, smul_eq_mul, mul_one] at this
  rw [perm_apply, ← mul_left_cancel₀ hu this]
  simp [RSys.ev_apply]

/-- Transport of torus points. -/
theorem map_T (hc : IsSemisimple c) (hc' : IsSemisimple c')
    (z : Fin S.r → Fˣ) (x : Vec D F) :
    τ.f ((R.T z : Mat D F) *ᵥ x) = (R'.T (fun j => Units.map (τ.σ : F →* F)
      (monoM S.A z (τ.perm.symm (S.s j)))) : Mat D F) *ᵥ τ.f x := by
  rw [← R.sum_co x]
  simp only [mulVec_sum, mulVec_smul, map_sum, τ.smul]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  rcases a with j | i
  · obtain ⟨t', ht'⟩ := τ.cart j
    rw [T_h, ht', coe_T]
    refine R'.toDBas.ext fun a => ?_
    rcases a with j | i <;> simp
  · obtain ⟨u, hu, e⟩ := τ.rt_spec i
    rw [T_e, τ.smul, e, mulVec_smul, T_e, smul_comm]
    congr 2
    have := (τ.isAut hc hc').monoM_act z (τ.perm i)
    rw [Equiv.symm_apply_apply] at this
    rw [← map_mono]
    exact congrArg (fun x : Fˣ => τ.σ x) this.symm

end Tr

/-- Strong regularity of a torus point: all root values are distinct and differ from one. -/
def SReg {G : Type} [CommGroup G] (z : Fin S.r → G) : Prop :=
  Function.Injective (monoM S.A z) ∧ ∀ i, monoM S.A z i ≠ 1

theorem co_T_eq {z : Fin S.r → Fˣ} {x : Vec D F} {u : F} (hx : (R.T z : Mat D F) *ᵥ x = u • x)
    {a : S.Ix} (ha : R.co a x ≠ 0) : ((tor z a : Fˣ) : F) = u := by
  have := congrArg (R.co a) hx
  rw [coe_T, R.co_dg, map_smul, smul_eq_mul] at this
  exact mul_right_cancel₀ ha this

theorem eq_cart_of_fix {z : Fin S.r → Fˣ} (hz : SReg (S := S) z) {x : Vec D F}
    (hx : (R.T z : Mat D F) *ᵥ x = x) : x = R.cart fun j => R.co (.inl j) x :=
  R.eq_cart fun i => by
    by_contra ha
    exact hz.2 i (Units.ext (R.co_T_eq (u := 1) (by rw [hx, one_smul]) ha))

theorem eq_smul_e_of_T {z : Fin S.r → Fˣ} (hz : SReg (S := S) z) {x : Vec D F} {i : Fin S.m}
    (hx : (R.T z : Mat D F) *ᵥ x = ((mono z (S.A i) : Fˣ) : F) • x) :
    x = R.co (.inr i) x • R.e i := R.toDBas.ext fun a => by
  by_cases ha : a = .inr i
  · subst ha; simp
  · have : R.co a x = 0 := by
      by_contra h0
      have := Units.ext (R.co_T_eq hx h0)
      rcases a with j | l
      · exact hz.2 i (this.symm.trans (tor_inl z j))
      · exact ha (by rw [hz.1 this])
    simp [ha, this]

theorem T_cart (z : Fin S.r → Fˣ) (t : Fin S.r → F) : (R.T z : Mat D F) *ᵥ R.cart t = R.cart t :=
  R.toDBas.ext fun a => by rw [coe_T, R.co_dg]; rcases a with j | i <;> simp

/-- The centralizer of a strongly regular element is the torus. -/
theorem mem_range_T (hc : IsSemisimple c) {z : Fin S.r → Fˣ} (hz : SReg (S := S) z)
    {g : (Mat D F)ˣ} (hg : g ∈ autGroup c) (hgz : g * R.T z = R.T z * g) : g ∈ R.T.range := by
  have hg' : PreservesBracket c (g : Mat D F) := hg
  have hcomm : ∀ x, (R.T z : Mat D F) *ᵥ ((g : Mat D F) *ᵥ x) =
      (g : Mat D F) *ᵥ ((R.T z : Mat D F) *ᵥ x) := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, hgz]
  have hne : ∀ a, (g : Mat D F) *ᵥ R.v a ≠ 0 := fun a h => by
    have := congrArg (((g⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ ·) h
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at this
    simpa using congrArg (R.co a) this
  set u : Fin S.m → F := fun i => R.co (.inr i) ((g : Mat D F) *ᵥ R.e i)
  have he : ∀ i, (g : Mat D F) *ᵥ R.e i = u i • R.e i := fun i =>
    R.eq_smul_e_of_T hz (by rw [hcomm, T_e, mulVec_smul])
  have hu : ∀ i, u i ≠ 0 := fun i h => hne (.inr i) (by rw [he, h, zero_smul])
  have hh : ∀ j, (g : Mat D F) *ᵥ R.h j = R.h j := fun j => by
    have h1 := R.eq_cart_of_fix hz (x := (g : Mat D F) *ᵥ R.h j) (by rw [hcomm, T_h])
    rw [h1]; conv_rhs => rw [← cart_single]
    congr 1
    funext l
    have h2 := hg' (R.h j) (R.e (S.s l))
    rw [R.act, mulVec_smul, he, h1, br_smul_right, br_cart_e, RSys.ev_s, smul_comm] at h2
    have := congrArg (R.co (.inr (S.s l))) h2
    simp only [map_smul, R.co_v_self, smul_eq_mul, mul_one] at this
    rw [← mul_left_cancel₀ (hu _) this, S.A_s]
    by_cases hjl : l = j <;> simp [hjl]
  let w : Fin S.r → Fˣ := fun j => Units.mk0 _ (hu (S.s j))
  have hmul : ∀ i, u i = ((mono w (S.A i) : Fˣ) : F) := by
    refine S.ind _ (fun j => by simp [S.A_s, w]) (fun i hi => ?_) (fun i j l hl hi => ?_)
    · have h2 := hg' (R.e i) (R.e (S.neg i))
      rw [br_opp, he, he, br_smul_left, br_smul_right, br_opp] at h2
      have h3 : (g : Mat D F) *ᵥ R.cart (fun j => (S.cor i j : F)) =
          R.cart fun j => (S.cor i j : F) := by
        simp only [cart, mulVec_sum, mulVec_smul, hh]
      rw [h3] at h2
      have h4 := congrArg (fun x => R.co (.inr i) (br c x (R.e i))) h2
      simp only [br_smul_left, br_cart_e, map_smul, R.co_v_self, smul_eq_mul, mul_one] at h4
      have h5 : S.ev (fun j => (S.cor i j : F)) i = 2 := by
        have := congrArg (Int.cast : ℤ → F) (S.ev_cor i)
        simpa [RSys.ev_apply] using this
      rw [h5] at h4
      rw [S.A_neg, mono_neg, Units.val_inv_eq_inv_val, ← hi]
      exact eq_inv_of_mul_eq_one_right (by linear_combination -h4 / 2)
    · obtain ⟨v, hv, e⟩ := R.br_e_e hc hl
      have h2 := hg' (R.e i) (R.e (S.s j))
      rw [e, mulVec_smul, he, he, he, br_smul_left, br_smul_right, e] at h2
      have := congrArg (R.co (.inr l)) h2
      simp only [map_smul, R.co_v_self, smul_eq_mul, mul_one] at this
      rw [hl, mono_add, Units.val_mul, ← hi, S.A_s, mono_single, zpow_one]
      change _ = _ * u (S.s j)
      exact mul_left_cancel₀ hv (by linear_combination this)
  refine ⟨w, Units.ext (R.mat_ext fun a => ?_)⟩
  rcases a with j | i
  · rw [T_h, hh]
  · rw [T_e, he, hmul]

theorem exists_cart_of_comm_T {z : Fin S.r → Fˣ} (hz : SReg (S := S) z) {g : (Mat D F)ˣ}
    {z' : Fin S.r → Fˣ} (hz' : SReg (S := S) z') (hgz : g * R.T z = R.T z' * g) (j : Fin S.r) :
    ∃ t, (g : Mat D F) *ᵥ R.h j = R.cart t :=
  ⟨_, R.eq_cart_of_fix hz' (by
    rw [mulVec_mulVec, ← Units.val_mul, ← hgz, Units.val_mul, ← mulVec_mulVec, T_h])⟩

/-- An automorphism normalizing the torus, as a transport. -/
def trOf {z z' : Fin S.r → Fˣ} (hz : SReg (S := S) z) (hz' : SReg (S := S) z')
    {g : (Mat D F)ˣ} (hg : g ∈ autGroup c) (hgz : g * R.T z = R.T z' * g) : Tr R R where
  σ := RingHom.id F
  f := (toLin' (g : Mat D F)).toAddMonoidHom
  smul r x := mulVec_smul (g : Mat D F) r x
  br := hg
  inj x y h := by
    have := congrArg (((g⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ ·) h
    change _ *ᵥ ((g : Mat D F) *ᵥ x) = _ *ᵥ ((g : Mat D F) *ᵥ y) at this
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using this
  cart := R.exists_cart_of_comm_T hz hz' hgz
  cart' j := by
    obtain ⟨t, ht⟩ := R.exists_cart_of_comm_T hz' hz (g := g⁻¹)
      (by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hgz, mul_inv_cancel_right]) j
    refine ⟨t, ?_⟩
    change (g : Mat D F) *ᵥ _ = _
    rw [← ht, mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- A field automorphism fixing the bracket and normalizing the torus, as a transport. -/
def trGal (σ : F ≃+* F) (hσ : c.map σ = c) {z z' : Fin S.r → Fˣ} (hz : SReg (S := S) z)
    (hz' : SReg (S := S) z') (hgz : (R.T z : Mat D F).map σ = R.T z') : Tr R R :=
  have hbr : ∀ x y, σ ∘ br c x y = br c (σ ∘ x) (σ ∘ y) := fun x y => by
    have := br_map (c := c) (σ : F →+* F) x y
    rw [show c.map (σ : F →+* F) = c from hσ] at this
    exact this.symm
  have hmv : ∀ x, σ ∘ ((R.T z : Mat D F) *ᵥ x) = (R.T z' : Mat D F) *ᵥ (σ ∘ x) := fun x => by
    rw [← hgz]; exact funext fun i => (σ : F →+* F).map_mulVec _ _ i
  have hinj : Function.Injective fun x : Vec D F => σ ∘ x := fun x y h =>
    funext fun i => σ.injective (congrFun h i)
  { σ := σ
    f := ⟨⟨fun x => σ ∘ x, funext fun _ => map_zero σ⟩, fun x y => funext fun i => map_add σ _ _⟩
    smul := fun r x => funext fun i => map_mul σ _ _
    br := hbr
    inj := hinj
    cart := fun j => ⟨_, R.eq_cart_of_fix hz' (by
      change _ *ᵥ (σ ∘ _) = σ ∘ _
      rw [← hmv, T_h])⟩
    cart' := fun j => by
      have e : σ ∘ (σ.symm ∘ R.h j) = R.h j := funext fun i => σ.apply_symm_apply _
      have h2 : (R.T z : Mat D F) *ᵥ (σ.symm ∘ R.h j) = σ.symm ∘ R.h j := hinj (by
        change σ ∘ _ = σ ∘ _
        rw [hmv, e, T_h])
      obtain ⟨t, ht⟩ : ∃ t, σ.symm ∘ R.h j = R.cart t := ⟨_, R.eq_cart_of_fix hz h2⟩
      refine ⟨t, ?_⟩
      change σ ∘ _ = _
      rw [← ht, e] }

/-- Conjugation of torus points by a normalizing automorphism. -/
theorem conj_T (hc : IsSemisimple c) {z z' : Fin S.r → Fˣ} (hz : SReg (S := S) z)
    (hz' : SReg (S := S) z') {g : (Mat D F)ˣ} (hg : g ∈ autGroup c)
    (hgz : g * R.T z = R.T z' * g) (w : Fin S.r → Fˣ) :
    g * R.T w = R.T (fun j => monoM S.A w ((R.trOf hz hz' hg hgz).perm.symm (S.s j))) * g :=
  Units.ext (R.mat_ext fun a => by
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact (R.trOf hz hz' hg hgz).map_T hc hc w _)

/-- Galois action on torus points. -/
theorem gal_T (hc : IsSemisimple c) (σ : F ≃+* F) (hσ : c.map σ = c) {z z' : Fin S.r → Fˣ}
    (hz : SReg (S := S) z) (hz' : SReg (S := S) z') (hgz : (R.T z : Mat D F).map σ = R.T z')
    (w : Fin S.r → Fˣ) :
    (R.T w : Mat D F).map σ = R.T fun j => Units.map ((σ : F →+* F) : F →* F)
      (monoM S.A w ((R.trGal σ hσ hz hz' hgz).perm.symm (S.s j))) := by
  refine toLin'.injective (LinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y : Vec D F, σ ∘ y = x := ⟨σ.symm ∘ x, funext fun i => σ.apply_symm_apply _⟩
  have h1 : (R.T w : Mat D F).map σ *ᵥ (σ ∘ y) = σ ∘ ((R.T w : Mat D F) *ᵥ y) :=
    funext fun i => ((σ : F →+* F).map_mulVec _ _ i).symm
  rw [toLin'_apply, toLin'_apply, h1]
  exact (R.trGal σ hσ hz hz' hgz).map_T hc hc w y

omit [CharZero F] in
theorem comp_cart {F' : Type} [Field F'] (f : F →+* F') (t : Fin S.r → F) :
    f ∘ R.cart t = ∑ j, f (t j) • (f ∘ R.h j) := by
  ext i; simp [cart, Finset.sum_apply]

/-- Base change of a frame. -/
def map {F' : Type} [Field F'] (f : F →+* F') : RFr S (c.map f) where
  toDBas := R.toDBas.map f
  comm i j := by
    change br _ (f ∘ _) (f ∘ _) = 0
    rw [br_map, R.comm]; ext; simp
  act j i := by
    change br _ (f ∘ _) (f ∘ _) = _ • (f ∘ _)
    rw [br_map, R.act]; ext; simp
  opp i := by
    change br _ (f ∘ _) (f ∘ _) = ∑ j, _ • (f ∘ _)
    rw [br_map, br_opp, comp_cart]; simp
  sum_ne i j l h h0 := R.sum_ne i j l h (by
    change br _ (f ∘ _) (f ∘ _) = 0 at h0
    rw [br_map] at h0
    exact funext fun a => (map_eq_zero f).1 (congrFun h0 a))

omit [CharZero F] in
theorem map_cart {F' : Type} [Field F'] (f : F →+* F') (t : Fin S.r → F) :
    (R.map f).cart (f ∘ t) = f ∘ R.cart t := (R.comp_cart f t).symm

omit [CharZero F] in
theorem map_dg {F' : Type} [Field F'] (f : F →+* F') (d : S.Ix → F) :
    (R.map f).dg (f ∘ d) = (R.dg d).map f := by
  ext i j; simp [DBas.dg, DBas.map, map, Matrix.sum_apply, vecMulVec]

omit [CharZero F] in
theorem map_T {F' : Type} [Field F'] (f : F →+* F') (z : Fin S.r → Fˣ) :
    ((R.map f).T (fun j => Units.map (f : F →* F') (z j)) : Mat D F') = (R.T z : Mat D F).map f := by
  rw [coe_T, coe_T, ← map_dg]
  congr 1
  ext a
  exact congrArg Units.val (map_mono (Units.map (f : F →* F')) z (S.wt a)).symm

end RFr


end

end LieArith
