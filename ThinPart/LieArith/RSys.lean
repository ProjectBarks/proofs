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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Root systems in coordinates

A `RSys` records the roots of a root system in the basis of simple roots, together with the
Cartan matrix. Coweights are vectors `z : Fin r → ℤ` of values on the simple roots; the
`j`-th simple coroot is the `j`-th column of `C`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Matrix Finset

noncomputable section

/-! ### Monomials -/

section Mono

variable {r m : ℕ} {G H : Type*} [CommGroup G] [CommGroup H]

/-- The monomial `∏ j, z j ^ a j`. -/
def mono (z : Fin r → G) (a : Fin r → ℤ) : G := ∏ j, z j ^ a j

theorem mono_add (z : Fin r → G) (a b : Fin r → ℤ) : mono z (a + b) = mono z a * mono z b := by
  simp [mono, _root_.zpow_add, prod_mul_distrib]

@[simp] theorem mono_zero (z : Fin r → G) : mono z 0 = 1 := by simp [mono]

@[simp] theorem mono_neg (z : Fin r → G) (a : Fin r → ℤ) : mono z (-a) = (mono z a)⁻¹ := by
  simp [mono, prod_inv_distrib]

theorem mono_sub (z : Fin r → G) (a b : Fin r → ℤ) : mono z (a - b) = mono z a / mono z b := by
  rw [sub_eq_add_neg, mono_add, mono_neg, div_eq_mul_inv]

theorem mono_smul (z : Fin r → G) (n : ℤ) (a : Fin r → ℤ) : mono z (n • a) = mono z a ^ n := by
  simp [mono, ← prod_zpow, ← _root_.zpow_mul, mul_comm]

@[simp] theorem mono_single (z : Fin r → G) (j : Fin r) (n : ℤ) :
    mono z (Pi.single j n) = z j ^ n := by
  rw [mono, prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem mono_mul (z w : Fin r → G) (a : Fin r → ℤ) : mono (z * w) a = mono z a * mono w a := by
  simp [mono, mul_zpow, prod_mul_distrib]

@[simp] theorem mono_one (a : Fin r → ℤ) : mono (1 : Fin r → G) a = 1 := by simp [mono]

@[simp] theorem mono_inv (z : Fin r → G) (a : Fin r → ℤ) : mono z⁻¹ a = (mono z a)⁻¹ := by
  simp [mono, prod_inv_distrib]

theorem mono_zpow (z : Fin r → G) (n : ℤ) (a : Fin r → ℤ) : mono (z ^ n) a = mono z a ^ n := by
  simp [mono, ← prod_zpow, ← _root_.zpow_mul, mul_comm]

theorem map_mono (f : G →* H) (z : Fin r → G) (a : Fin r → ℤ) :
    f (mono z a) = mono (fun j => f (z j)) a := by
  simp [mono, map_prod]

theorem mono_sum {ι : Type*} (z : Fin r → G) (S : Finset ι) (a : ι → Fin r → ℤ) :
    mono z (∑ i ∈ S, a i) = ∏ i ∈ S, mono z (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi, prod_insert hi, mono_add, ih]

theorem mono_const (g : G) (a : Fin r → ℤ) : mono (fun _ => g) a = g ^ ∑ j, a j := by
  unfold mono
  induction (univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi, prod_insert hi, _root_.zpow_add, ih]

/-- The image of `z` under the monomial map given by the rows of `A`. -/
def monoM (A : Matrix (Fin m) (Fin r) ℤ) (z : Fin r → G) : Fin m → G := fun i => mono z (A i)

theorem mono_monoM (A : Matrix (Fin m) (Fin r) ℤ) (z : Fin r → G) (a : Fin m → ℤ) :
    mono (monoM A z) a = mono z (a ᵥ* A) := by
  have : a ᵥ* A = ∑ i, a i • A i := by
    ext j; simp [vecMul, dotProduct, Finset.sum_apply]
  rw [this, mono_sum]
  exact prod_congr rfl fun i _ => (mono_smul z _ _).symm

theorem monoM_monoM {l : ℕ} (B : Matrix (Fin l) (Fin m) ℤ) (A : Matrix (Fin m) (Fin r) ℤ)
    (z : Fin r → G) : monoM B (monoM A z) = monoM (B * A) z :=
  funext fun i => mono_monoM A z (B i)

theorem monoM_mul (A : Matrix (Fin m) (Fin r) ℤ) (z w : Fin r → G) :
    monoM A (z * w) = monoM A z * monoM A w := funext fun i => mono_mul z w _

/-- `monoM` as a homomorphism. -/
def monoHom (A : Matrix (Fin m) (Fin r) ℤ) : (Fin r → G) →* (Fin m → G) where
  toFun := monoM A
  map_one' := funext fun i => mono_one _
  map_mul' := monoM_mul A

end Mono

/-! ### Root systems -/

/-- A root system in the coordinates of a base. -/
structure RSys where
  r : ℕ
  m : ℕ
  /-- The simple roots. -/
  s : Fin r → Fin m
  /-- The rows are the roots in the basis of simple roots. -/
  A : Matrix (Fin m) (Fin r) ℤ
  /-- `C i j = ⟨α_i, α_j^∨⟩`. -/
  C : Matrix (Fin r) (Fin r) ℤ
  neg : Fin m → Fin m
  /-- The coroots in the basis of simple coroots. -/
  co : Fin m → Fin r → ℤ
  A_s : ∀ j, A (s j) = Pi.single j 1
  co_s : ∀ j, co (s j) = Pi.single j 1
  A_neg : ∀ i, A (neg i) = -A i
  inj : Function.Injective A
  ne : ∀ i, A i ≠ 0
  two : ∀ i, A i ⬝ᵥ (C *ᵥ co i) = 2
  det : C.det ≠ 0
  /-- Every root is reached from the simple roots by negation and adding simple roots. -/
  ind : ∀ p : Fin m → Prop, (∀ j, p (s j)) → (∀ i, p i → p (neg i)) →
    (∀ i j l, A l = A i + A (s j) → p i → p l) → ∀ i, p i

namespace RSys

variable (S : RSys)

/-- The coroot of `i` as a coweight. -/
def cor (i : Fin S.m) : Fin S.r → ℤ := S.C *ᵥ S.co i

theorem cor_s (j : Fin S.r) (l : Fin S.r) : S.cor (S.s j) l = S.C l j := by
  simp [cor, S.co_s]

theorem neg_neg (i : Fin S.m) : S.neg (S.neg i) = i := S.inj (by simp [S.A_neg])

theorem neg_ne (i : Fin S.m) : S.neg i ≠ i := fun h => S.ne i (by
  have := S.A_neg i
  rw [h] at this
  ext j
  have := congrFun this j
  simp at this ⊢; omega)

theorem s_inj : Function.Injective S.s := fun i j h => by
  by_contra hne
  have := congrFun (congrArg S.A h) i
  simp [S.A_s, hne] at this

/-- The values of a coweight on all roots. -/
def ev {R : Type*} [CommRing R] (z : Fin S.r → R) : Fin S.m → R :=
  S.A.map (Int.cast : ℤ → R) *ᵥ z

theorem ev_apply {R : Type*} [CommRing R] (z : Fin S.r → R) (i : Fin S.m) :
    S.ev z i = ∑ j, (S.A i j : R) * z j := rfl

@[simp] theorem ev_s {R : Type*} [CommRing R] (z : Fin S.r → R) (j : Fin S.r) :
    S.ev z (S.s j) = z j := by
  simp [ev_apply, S.A_s, Pi.single_apply]

theorem ev_neg {R : Type*} [CommRing R] (z : Fin S.r → R) (i : Fin S.m) :
    S.ev z (S.neg i) = -S.ev z i := by
  simp [ev_apply, S.A_neg, sum_neg_distrib]

theorem ev_add {R : Type*} [CommRing R] (z : Fin S.r → R) {i j l : Fin S.m}
    (h : S.A l = S.A i + S.A j) : S.ev z l = S.ev z i + S.ev z j := by
  simp [ev_apply, h, add_mul, sum_add_distrib]

theorem ev_int (z : Fin S.r → ℤ) : S.ev z = S.A *ᵥ z := rfl

theorem ev_inj {R : Type*} [CommRing R] : Function.Injective (S.ev (R := R)) := fun z w h =>
  funext fun j => by simpa using congrFun h (S.s j)

theorem ev_cor (i : Fin S.m) : S.ev (S.cor i) i = 2 := S.two i

/-- The selection of the simple coordinates. -/
def sel : Matrix (Fin S.r) (Fin S.m) ℤ := Matrix.of fun j i => if i = S.s j then 1 else 0

theorem sel_mulVec (y : Fin S.m → ℤ) : S.sel *ᵥ y = y ∘ S.s := by
  ext j; simp [sel, mulVec, dotProduct]

theorem sel_mul : S.sel * S.A = 1 := by
  ext j l
  have := congrFun (S.sel_mulVec fun i => S.A i l) j
  rw [Matrix.mul_apply]
  refine this.trans ?_
  simp [S.A_s, Pi.single_apply, Matrix.one_apply, eq_comm]

/-- The relations among the roots. -/
def rel : Matrix (Fin S.m) (Fin S.m) ℤ := 1 - S.A * S.sel

theorem rel_mulVec (y : Fin S.m → ℤ) : S.rel *ᵥ y = y - S.ev (y ∘ S.s) := by
  rw [rel, sub_mulVec, one_mulVec, ← mulVec_mulVec, sel_mulVec, ev_int]

theorem rel_eq_zero_iff (y : Fin S.m → ℤ) : S.rel *ᵥ y = 0 ↔ y = S.ev (y ∘ S.s) := by
  rw [rel_mulVec, sub_eq_zero]

theorem comp_ev {R : Type*} [CommRing R] (z : Fin S.r → R) : S.ev z ∘ S.s = z :=
  funext (S.ev_s z)

theorem monoM_rel {G : Type*} [CommGroup G] (x : Fin S.m → G) :
    monoM S.rel x = x * (monoM S.A (x ∘ S.s))⁻¹ := by
  have h1 : monoM S.sel x = x ∘ S.s := funext fun j => by
    have : S.sel j = Pi.single (S.s j) 1 := by ext i; simp [sel, Pi.single_apply]
    simp [monoM, this]
  rw [← h1, monoM_monoM]
  ext i
  have : S.rel i = Pi.single i 1 - (S.A * S.sel) i := by
    ext l; simp [rel, Pi.single_apply, Matrix.one_apply, eq_comm]
  change mono x (S.rel i) = x i * (mono x _)⁻¹
  rw [this, mono_sub, mono_single, zpow_one, div_eq_mul_inv]

theorem comp_monoM {G : Type*} [CommGroup G] (z : Fin S.r → G) : monoM S.A z ∘ S.s = z :=
  funext fun j => by simp [monoM, S.A_s]

/-- `z` lies in the coroot lattice. -/
def InQ (z : Fin S.r → ℤ) : Prop := ∃ w, S.C *ᵥ w = z

theorem inQ_cor (i : Fin S.m) : S.InQ (S.cor i) := ⟨_, rfl⟩

theorem C_inj : Function.Injective S.C.mulVec := fun z w h => by
  have := congrArg (S.C.adjugate *ᵥ ·) h
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at this
  exact funext fun j => mul_left_cancel₀ S.det (congrFun this j)

/-- A permutation of the roots induced by a linear automorphism. -/
def IsAut (π : Equiv.Perm (Fin S.m)) : Prop :=
  ∀ i, S.A (π i) = S.A i ᵥ* (Matrix.of fun j => S.A (π (S.s j)))

variable {S}

theorem IsAut.add {π : Equiv.Perm (Fin S.m)} (h : S.IsAut π) {i j l : Fin S.m}
    (e : S.A l = S.A i + S.A j) : S.A (π l) = S.A (π i) + S.A (π j) := by
  rw [h l, h i, h j, e, add_vecMul]

theorem IsAut.neg {π : Equiv.Perm (Fin S.m)} (h : S.IsAut π) (i : Fin S.m) :
    π (S.neg i) = S.neg (π i) := S.inj (by rw [h, S.A_neg, S.A_neg, neg_vecMul, ← h])

theorem isAut_of_add {π : Equiv.Perm (Fin S.m)}
    (hadd : ∀ i j l, S.A l = S.A i + S.A (S.s j) → S.A (π l) = S.A (π i) + S.A (π (S.s j)))
    (hneg : ∀ i, π (S.neg i) = S.neg (π i)) : S.IsAut π :=
  S.ind _ (fun j => by rw [S.A_s, single_one_vecMul]; rfl)
    (fun i hi => by rw [hneg, S.A_neg, S.A_neg, neg_vecMul, hi])
    (fun i j l e hi => by
      rw [hadd i j l e, e, add_vecMul, hi, S.A_s, single_one_vecMul]; rfl)

/-- The action of an automorphism on coweights. -/
def act (π : Equiv.Perm (Fin S.m)) {R : Type*} [CommRing R] (z : Fin S.r → R) : Fin S.r → R :=
  fun j => S.ev z (π.symm (S.s j))

theorem IsAut.ev_pull {π : Equiv.Perm (Fin S.m)} (h : S.IsAut π) {R : Type*} [CommRing R]
    (z : Fin S.r → R) (i : Fin S.m) :
    S.ev z (π i) = S.ev (fun j => S.ev z (π (S.s j))) i := by
  rw [ev_apply, h i]
  simp only [ev_apply, vecMul, dotProduct, of_apply, Int.cast_sum, Int.cast_mul, sum_mul,
    mul_sum, mul_assoc]
  exact sum_comm

theorem IsAut.symm {π : Equiv.Perm (Fin S.m)} (h : S.IsAut π) : S.IsAut π.symm := fun i => by
  set B : Matrix (Fin S.r) (Fin S.r) ℤ := Matrix.of fun j => S.A (π (S.s j))
  set B' : Matrix (Fin S.r) (Fin S.r) ℤ := Matrix.of fun j => S.A (π.symm (S.s j))
  have h1 : B' * B = 1 := by
    ext j l
    have : B' j ᵥ* B = Pi.single j 1 := by
      change S.A (π.symm (S.s j)) ᵥ* B = _
      rw [← h, Equiv.apply_symm_apply, S.A_s]
    refine (congrFun this l).trans ?_
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  have h2 : B * B' = 1 := mul_eq_one_comm.1 h1
  change _ = _ ᵥ* B'
  conv_rhs => rw [← π.apply_symm_apply i, h]
  rw [vecMul_vecMul, h2, vecMul_one]

theorem IsAut.ev_act {π : Equiv.Perm (Fin S.m)} (h : S.IsAut π) {R : Type*} [CommRing R]
    (z : Fin S.r → R) (i : Fin S.m) : S.ev (act π z) (π i) = S.ev z i := by
  have := h.symm.ev_pull z (π i)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

theorem IsAut.ev_act' {π : Equiv.Perm (Fin S.m)} (h : S.IsAut π) {R : Type*} [CommRing R]
    (z : Fin S.r → R) (i : Fin S.m) : S.ev (act π z) i = S.ev z (π.symm i) :=
  (h.symm.ev_pull z i).symm

theorem IsAut.monoM_act {π : Equiv.Perm (Fin S.m)} (h : S.IsAut π) {G : Type*} [CommGroup G]
    (z : Fin S.r → G) (i : Fin S.m) :
    monoM S.A (fun j => monoM S.A z (π.symm (S.s j))) i = monoM S.A z (π.symm i) := by
  change mono (monoM (Matrix.of fun j => S.A (π.symm (S.s j))) z) _ = mono z _
  rw [mono_monoM, ← h.symm i]

end RSys

end

end LieArith
