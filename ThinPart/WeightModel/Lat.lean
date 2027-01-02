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

public import ThinPart.WeightModel.Int

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # Comparison of the canonical model with a Lie lattice up to a modulus -/

/-! ### Integral scalars -/

section Ic
variable {F : Type} [Field F] {M : Md F} {N e f n : ℕ}

variable (F) in
/-- The algebraic integers of `F`. -/
def ic : IL F F := ⟨(integralClosure ℤ F).toSubring.toAddSubgroup, fun hs _ ht => hs.mul ht⟩

/-- `M ^ e • x` has integral coordinates. -/
def LvV (M : Md F) (e : ℕ) (x : Vec n F) : Prop := ∀ i, Lv M (ic F) e (x i)

/-- `M ^ e • A` has integral entries. -/
def LvM (M : Md F) (e : ℕ) (A : Mat n F) : Prop := ∀ p q, Lv M (ic F) e (A p q)

theorem Lv.isInt {s : F} (hs : Lv M (ic F) e s) : IsIntegral ℤ (M.val ^ e * s) :=
  hs

theorem lv_of_int {s : F} (hs : IsIntegral ℤ (M.val ^ e * s)) : Lv M (ic F) e s :=
  hs

theorem Lv.mul {s t : F} (hs : Lv M (ic F) e s) (ht : Lv M (ic F) f t) :
    Lv M (ic F) (e + f) (s * t) := by
  refine lv_of_int ?_
  convert hs.isInt.mul ht.isInt using 1; ring

theorem Lv.int {s : F} (hs : IsIntegral ℤ s) : Lv M (ic F) e s := Lv.of_mem hs

theorem LvM.mul {A B : Mat n F} (hA : LvM M e A) (hB : LvM M f B) : LvM M (e + f) (A * B) :=
  fun p q => by rw [Matrix.mul_apply]; exact Lv.sum _ fun l _ => (hA p l).mul (hB l q)

theorem LvM.tr {A : Mat n F} (hA : LvM M e A) : Lv M (ic F) e A.trace := Lv.sum _ fun p _ => hA p p

theorem LvM.mono {A : Mat n F} (hA : LvM M e A) (h : e ≤ f) : LvM M f A := fun p q => (hA p q).mono h

theorem LvV.mono {x : Vec n F} (hx : LvV M e x) (h : e ≤ f) : LvV M f x := fun i => (hx i).mono h

theorem LvV.mulVec {A : Mat n F} {x : Vec n F} (hA : LvM M e A) (hx : LvV M f x) :
    LvV M (e + f) (A *ᵥ x) := fun p => Lv.sum univ fun l _ => (hA p l).mul (hx l)

theorem LvM.smul {s : F} {A : Mat n F} (hs : Lv M (ic F) e s) (hA : LvM M f A) :
    LvM M (e + f) (s • A) := fun p q => hs.mul (hA p q)

theorem LvM.sum {ι : Type} (s : Finset ι) {A : ι → Mat n F} (h : ∀ i ∈ s, LvM M e (A i)) :
    LvM M e (∑ i ∈ s, A i) := fun p q => by
  rw [Matrix.sum_apply]; exact Lv.sum _ fun i hi => h i hi p q

theorem LvM.one : LvM M e (1 : Mat n F) := fun p q => Lv.int (by
  rw [Matrix.one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero])

theorem Dq.lv' [CharZero F] {q : ℚ} (h : Dq N q) (hN : Dv (N : F) M.val) : Lv M (ic F) 1 (q : F) := by
  simpa using h.lv hN (Lv.of_mem (e := 0) (x := (1 : F)) isIntegral_one)

theorem lvM_mq [CharZero F] {A : Mat n ℚ} (h : ∀ p q, Dq N (A p q)) (hN : Dv (N : F) M.val) :
    LvM M 1 (mq F A) := fun p q => (h p q).lv' hN

end Ic

/-! ### The fixed model -/

namespace Fx
variable {S : RSys} {D N K e : ℕ} {h : S.r + S.m = D} {F : Type} [Field F] [CharZero F] {M : Md F}
  (hf : Fx h N K) (hN : Dv (N : F) M.val)
include hf hN

theorem tm_lv {x : Vec D F} (hx : LvV M e x) : LvM M (e + 1) (tm h F x) := by
  rw [tm_apply]; exact LvM.sum _ fun a _ => LvM.smul (hx _) (lvM_mq (hf.mdl a) hN)

theorem lv_tm (hv : Vld h) {x : Vec D F} (hx : LvM M e (tm h F x)) : LvV M (1 + e) x := fun l => by
  obtain ⟨a, rfl⟩ := (ixOf S h).surjective l
  rw [← tr_du_tm h hv.tg x a]; exact LvM.tr (LvM.mul (lvM_mq (hf.du a) hN) hx)

theorem lv_ki (hv : Vld h) {x : Vec D F}
    (hx : ∀ i, Lv M (ic F) e (killing ((cq h).map (Rat.castHom F)) (Pi.single i 1) x)) :
    LvV M (1 + e) x := by
  have h1 : LvV M e (mq F (killingMat (cq h)) *ᵥ x) := fun i => by
    have := hx i; rwa [killing_eq, single_dotProduct, one_mul, killingMat_map] at this
  have h2 := LvV.mulVec (lvM_mq hf.ki hN) h1
  rwa [mulVec_mulVec, ← mq_mul, HW.ki, nonsing_inv_mul _ hv.hc.nondeg, mq_one, one_mulVec] at h2

/-- Short words carry levels in a multiplicatively closed group to the matrix units inside
blocks. -/
theorem lv_gen {W : IL F (Mat (nn S) F)} (hmul : ∀ {A B}, A ∈ W → B ∈ W → A * B ∈ W)
    (hone : 1 ∈ W) (hW : ∀ a, Lv M W e (mq F (HW.mdl S a))) {p q : Fin (nn S)}
    (hpq : bk S p = bk S q) : Lv M W (K * e + 1) (Matrix.single p q 1) := by
  refine Lv.of_nsmul hN ?_
  have hw : ∀ w : List S.Ix, Lv M W (w.length * e) (wdm (fun a => mq F (HW.mdl S a)) w) := by
    intro w
    induction w with
    | nil => rw [wdm_nil]; exact Lv.of_mem hone
    | cons a w ih =>
      rw [wdm_cons, List.length_cons, add_mul, one_mul, add_comm, Lv, pow_add,
        ← smul_mul_smul_comm]
      exact hmul (hW a) ih
  refine Lv.of_span (fun A hA => ?_) (hf.gen' (F := F) hpq)
  obtain ⟨w, hl, rfl⟩ := hA
  exact (hw w).mono (Nat.mul_le_mul_right _ hl)

end Fx


/-! ### Lattices over a number field -/

section Lat
open NumberField
variable {S : RSys} {D N K e f : ℕ} {L : Type} [Field L] [NumberField L] {M : Md L} {c : Bracket D L}
  {Λ : Submodule (𝓞 L) (Vec D L)}

theorem ism {V : Type} [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
    (Λ : Submodule (𝓞 L) V) {s : L} (hs : IsIntegral ℤ s) {x : V} (hx : x ∈ Λ) : s • x ∈ Λ :=
  let a : 𝓞 L := ⟨s, hs⟩
  (algebraMap_smul L a x ▸ Λ.smul_mem a hx :)

/-- A module over the integers of `L`. -/
def il {V : Type} [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
    (Λ : Submodule (𝓞 L) V) : IL L V := ⟨Λ.toAddSubgroup, ism Λ⟩

/-- A Lie lattice with integral Killing form. -/
structure LieL (c : Bracket D L) (Λ : Submodule (𝓞 L) (Vec D L)) : Prop where
  cl : ∀ x ∈ Λ, ∀ y ∈ Λ, br c x y ∈ Λ
  kil : ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ (killing c x y)

theorem LieL.lv_br (hΛ : LieL c Λ) {x y : Vec D L} (hx : Lv M (il Λ) e x) (hy : Lv M (il Λ) f y) :
    Lv M (il Λ) (e + f) (br c x y) := by
  have := hΛ.cl _ hx _ hy
  rwa [br_smul_left, br_smul_right, smul_smul, ← pow_add] at this

theorem LieL.lv_kil (hΛ : LieL c Λ) {x y : Vec D L} (hx : Lv M (il Λ) e x) (hy : y ∈ Λ) :
    Lv M (ic L) e (killing c x y) := by
  have := hΛ.kil _ hx _ hy
  rw [← kilL_apply, map_smul] at this
  exact lv_of_int this

theorem kil_map {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (c : Bracket D F) (x y : Vec D F) :
    killing (c.map φ) (φ ∘ x) (φ ∘ y) = φ (killing c x y) := by
  rw [killing, killing, ad_map, ad_map, ← Matrix.map_mul]; exact (AddMonoidHom.map_trace φ _).symm

theorem kil_smul {F : Type} [Field F] (c : Bracket D F) (s t : F) (x y : Vec D F) :
    killing c (s • x) (t • y) = s * t * killing c x y := by
  rw [← kilL_apply, ← kilL_apply, map_smul, map_smul]; simp; ring

/-- The exponent of the forward comparison. -/
def e1 (K : ℕ) : ℕ := 2 * K + 5

/-- The exponent of all comparisons. -/
def eA (K : ℕ) : ℕ := (K + 1) * (2 * e1 K + 2) + 1

namespace Can
variable {R : RFr S c} (X : Can R)

/-- The basis vector of index `a`. -/
abbrev bv (a : S.Ix) : Vec D L := (X.B : Mat D L) *ᵥ sv R a

/-- Standard coordinates. -/
abbrev co (y : Vec D L) : Vec D L := ((X.B⁻¹ : (Mat D L)ˣ) : Mat D L) *ᵥ y

theorem cs_eq : X.cs = (cq R.card_eq).map (Rat.castHom L) := X.isM.c_eq X.tg_unit

theorem τ_eq (y : Vec D L) : X.τ y = tm R.card_eq L (X.co y) := by rw [X.tm_eq, X.B_inv]

theorem τ_bv (a : S.Ix) : X.τ (X.bv a) = mq L (mdl S a) := by rw [bv, B_v, τ_lam]

theorem kil_bv (a : S.Ix) (y : Vec D L) :
    killing c (X.bv a) y = killing ((cq R.card_eq).map (Rat.castHom L)) (sv R a) (X.co y) := by
  rw [← X.cs_eq, ← X.kil_cs, X.B_inv]

theorem sum_bv (y : Vec D L) : ∑ a, X.co y (ixOf S R.card_eq a) • X.bv a = y := by
  conv_rhs => rw [← X.B_inv y, X.B_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [bv, B_v, smul_smul]


include X in
theorem kil_ks (j : Fin S.r) : killing c (eS R j) (fS R j) = (ks R.card_eq j : L) := by
  have := X.kil_cs (sv R (.inr (S.s j))) (sv R (.inr (S.neg (S.s j))))
  rw [B_v, B_v] at this
  have h1 : lam R (.inr (S.s j)) = 1 := X.lm_gr (j, true)
  have h2 : lam R (.inr (S.neg (S.s j))) = 1 := X.lm_gr (j, false)
  rw [h1, h2, one_smul, one_smul, X.cs_eq] at this
  refine this.trans ?_
  change _ = Rat.castHom L (killing _ _ _)
  rw [← kil_map, comp_single, comp_single]

variable (hf : Fx R.card_eq N K) (hN : Dv (N : L) M.val) (hΛ : LieL c Λ)
include hf hN hΛ

theorem lv_bv (hg : ∀ g, Lv M (il Λ) 2 (R.e (gr S g))) (a : S.Ix) : Lv M (il Λ) (e1 K) (X.bv a) := by
  rw [bv, B_v]
  rcases a with j | i
  · have h1 : ∀ l, Lv M (il Λ) 4 (hS R l) := fun l => by
      have := hΛ.lv_br (hg (l, true)) (hg (l, false))
      simp only [gr, if_true, Bool.false_eq_true, if_false] at this
      rwa [R.br_opp, RSys.cor, S.co_s] at this
    have h2 : Lv M (il Λ) 4 (hμ R (aj S j)) := Lv.sum _ fun l _ => by
      rw [Int.cast_smul_eq_zsmul]; exact (h1 l).zsmul _
    have h3 := (hf.det j).lv hN h2
    rw [aj, hμ_adj, smul_smul, Rat.cast_inv, Rat.cast_intCast,
      inv_mul_cancel₀ (Int.cast_ne_zero.2 S.det), one_smul] at h3
    rw [lam, one_smul]; exact h3.mono (by unfold e1; omega)
  · have h1 : ∀ g (l : List (Gn S.r)),
        Lv M (il Λ) (2 * l.length + 2) (chv (fun g => R.e (gr S g)) (br c) g l) := fun g l => by
      induction l with
      | nil => exact hg g
      | cons g' l ih =>
        rw [chv, show 2 * (g' :: l).length + 2 = 2 + (2 * l.length + 2) by simp; ring]
        exact hΛ.lv_br (hg g') ih
    change Lv M (il Λ) _ (lm R i • R.e i)
    rw [← X.nv_eq]
    refine ((hf.sc i).lv hN (h1 _ _)).mono ?_
    have := hf.len i; unfold e1; omega

omit hΛ in
theorem lv_of_co {y : Vec D L} (hb : ∀ a, Lv M (il Λ) e (X.bv a)) (hy : LvV M f (X.co y)) :
    Lv M (il Λ) (f + e) y := by
  rw [← X.sum_bv y, Lv, smul_sum]
  refine sum_mem fun a _ => ?_
  rw [smul_smul, pow_add, mul_right_comm, mul_smul]
  exact ism Λ (hy _).isInt (hb a)

theorem lv_co {y : Vec D L} (hb : ∀ a, Lv M (il Λ) e (X.bv a)) (hy : y ∈ Λ) : LvV M (1 + e) (X.co y) :=
  hf.lv_ki hN X.vld fun i => by
    obtain ⟨a, rfl⟩ := (ixOf S R.card_eq).surjective i
    rw [← X.kil_bv]; exact hΛ.lv_kil (hb a) hy


omit hf hN hΛ

/-- The comparisons of the canonical model with the lattice `Λ` up to the factor `b`. -/
structure Cmp (X : Can R) (Λ : Submodule (𝓞 L) (Vec D L)) (b : L) : Prop where
  /-- The columns of `B`, times `b`, lie in `Λ`. -/
  fwd : ∀ a, b • X.bv a ∈ Λ
  /-- The standard coordinates of vectors of `Λ`, times `b`, are integral. -/
  bwd : ∀ y ∈ Λ, ∀ i, IsIntegral ℤ (b * X.co y i)
  int : ∀ y ∈ Λ, b • X.τ y ∈ intMat L (nn S)
  back : ∀ y, X.τ y ∈ intMat L (nn S) → b • y ∈ Λ
  gen : ∀ p q, bk S p = bk S q →
    b • Matrix.single p q (1 : L) ∈ Algebra.adjoin (𝓞 L) (X.τ '' (Λ : Set (Vec D L)))
  /-- An operator over an extension acting on `τ Λ` by a map preserving `Λ` conjugates the
  matrix units inside blocks to matrices over `L` with denominator dividing `b`. -/
  ctl : ∀ {F : Type} [Field F] [Algebra L F] (u : (Mat (nn S) F)ˣ),
    (∀ y ∈ Λ, ∃ y' ∈ Λ, cju u ((X.τ y).map (algebraMap L F)) = (X.τ y').map (algebraMap L F)) →
    ∀ p q, bk S p = bk S q → ∃ A : Mat (nn S) L, cju u (Matrix.single p q 1) =
      A.map (algebraMap L F) ∧ b • A ∈ intMat L (nn S)

omit X in
theorem lv_cast {V : Type} [AddCommGroup V] [Module L V] {W : IL L V} {x : V}
    (hx : Lv M W e x) (he : e ≤ f) : M.val ^ f • x ∈ W := hx.mono he

omit X in
theorem lvM_cast {A : Mat (nn S) L} (hA : LvM M e A) (he : e ≤ f) :
    M.val ^ f • A ∈ intMat L (nn S) := mem_intMat.2 fun p q => (hA p q).mono he

omit X in
theorem lvM_of_mem {A : Mat (nn S) L} (hA : A ∈ intMat L (nn S)) : LvM M 0 A :=
  fun p q => Lv.int (mem_intMat.1 hA p q)

omit X in
/-- The matrices whose conjugate after base change comes from an integral matrix. -/
def ctlR {F : Type} [Field F] (φ : Mat (nn S) L →+* Mat (nn S) F) (u : (Mat (nn S) F)ˣ) :
    Subring (Mat (nn S) L) :=
  ((intMat L (nn S)).toSubring.map φ).comap ((cjuHom u).toRingHom.comp φ)

omit X in
theorem map_sm {F : Type} [Field F] (φ : L →+* F) (s : L) (A : Mat (nn S) L) :
    (s • A).map φ = φ s • A.map φ := Matrix.ext fun i j => map_mul φ s (A i j)

include hf hN hΛ in
theorem cmp (hM : M.val ≠ 0) (hg : ∀ g, Lv M (il Λ) 2 (R.e (gr S g))) :
    X.Cmp Λ (M.val ^ eA K) := by
  have hb := X.lv_bv hf hN hΛ hg
  have h2 : K * (e1 K + (1 + e1 K + 1)) + 1 ≤ eA K := by unfold eA; nlinarith
  have h1 : e1 K + (1 + e1 K + 1) ≤ eA K := by unfold eA; nlinarith
  have h3 : K * e1 K + 1 ≤ eA K := le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))) h2
  refine ⟨fun a => lv_cast (hb a) (by omega), fun y hy i => (X.lv_co hf hN hΛ hb hy i).mono
    (by omega), fun y hy => ?_, fun y hy => ?_, fun p q hpq => ?_, ?_⟩
  · rw [X.τ_eq]; exact lvM_cast (hf.tm_lv hN (X.lv_co hf hN hΛ hb hy)) (by omega)
  · rw [X.τ_eq] at hy
    exact lv_cast (X.lv_of_co hf hN hb (hf.lv_tm hN X.vld (lvM_of_mem hy))) (by omega)
  · let W := Algebra.adjoin (𝓞 L) (X.τ '' (Λ : Set (Vec D L)))
    have h4 := hf.lv_gen hN (W := il W.toSubmodule) W.mul_mem (one_mem W)
      (e := e1 K) (fun a => ?_) hpq
    · exact lv_cast h4 h3
    change M.val ^ e1 K • mq L (mdl S a) ∈ W
    rw [← X.τ_bv, ← map_smul]
    exact Algebra.subset_adjoin ⟨_, hb a, rfl⟩
  · intro F _ _ u hu p q hpq
    let φ := (algebraMap L F).mapMatrix (m := Fin (nn S))
    let W : IL L (Mat (nn S) L) := ⟨(ctlR φ u).toAddSubgroup, fun {s} hs {A} hA => by
      obtain ⟨B, hB, eB⟩ := hA
      refine ⟨s • B, ism (intMat L (nn S)).toSubmodule hs hB, ?_⟩
      change φ B = cju u (φ A) at eB
      change (s • B).map _ = cju u ((s • A).map _)
      rw [map_sm, map_sm, cju_smul]; exact congrArg _ eB⟩
    have h4 := hf.lv_gen hN (W := W) (ctlR φ u).mul_mem (one_mem (ctlR φ u))
      (e := e1 K + (1 + e1 K + 1)) (fun a => ?_) hpq
    · obtain ⟨A, hA, eA'⟩ := h4.mono h2
      have h0 : M.val ^ eA K ≠ 0 := pow_ne_zero _ hM
      refine ⟨(M.val ^ eA K)⁻¹ • A, ?_, by rwa [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
      change A.map (algebraMap L F) = cju u ((M.val ^ eA K • Matrix.single p q (1 : L)).map
        (algebraMap L F)) at eA'
      rw [map_sm, Matrix.map_single, map_one, cju_smul] at eA'
      rw [map_sm, eA', smul_smul, ← map_mul, inv_mul_cancel₀ h0, map_one, one_smul]
    · obtain ⟨y, hy, ey⟩ := hu _ (hb a)
      rw [map_smul, X.τ_bv] at ey
      have h5 := hf.tm_lv hN (X.lv_co hf hN hΛ hb hy)
      rw [← X.τ_eq] at h5
      change M.val ^ _ • mq L (mdl S a) ∈ ctlR φ u
      rw [pow_add, mul_comm, mul_smul]
      refine ⟨M.val ^ (1 + e1 K + 1) • X.τ y, mem_intMat.2 h5, ?_⟩
      change (M.val ^ (1 + e1 K + 1) • X.τ y).map (algebraMap L F) = cju u
        ((M.val ^ (1 + e1 K + 1) • M.val ^ e1 K • mq L (mdl S a)).map (algebraMap L F))
      rw [map_sm, map_sm, cju_smul, ey]

/-- **Choice of twist.** Given simple root vectors `E j`, `Fv j` in the lattice and a modulus
`M` divisible by their pairings and by the fixed denominator, some twist of the model compares
with the lattice up to `M ^ eA`. -/
theorem exists_twist (hΛ : LieL c Λ) {E Fv : Fin S.r → Vec D L} (hE : ∀ j, E j ∈ Λ)
    (hF : ∀ j, Fv j ∈ Λ) (hE' : ∀ j, ∃ t : L, E j = t • eS R j)
    (hF' : ∀ j, ∃ t : L, Fv j = t • fS R j) (hM : M.val ≠ 0)
    (hN : Dv ((fx S).1 : L) M.val) (hd : ∀ j, Dv (killing c (E j) (Fv j)) M.val) :
    ∃ z, (X.twist z).Cmp Λ (M.val ^ eA (fx S).2) := by
  have hf := X.vld.fx
  have h0 : ∀ j, killing c (E j) (Fv j) ≠ 0 := fun j h => by
    obtain ⟨d, -, e⟩ := hd j; exact hM (by rw [e, h, zero_mul])
  choose t ht using hE'
  choose t' ht' using hF'
  have hk : ∀ j, killing c (E j) (Fv j) = t j * t' j * ks R.card_eq j := fun j => by
    rw [ht, ht', kil_smul, X.kil_ks]
  have ht0 : ∀ j, t j ≠ 0 := fun j => left_ne_zero_of_mul (left_ne_zero_of_mul (hk j ▸ h0 j))
  let z : Fin S.r → Lˣ := fun j => Units.mk0 (t j) (ht0 j)
  refine ⟨z, (X.twist z).cmp hf hN hΛ hM ?_⟩
  rintro ⟨j, _ | _⟩
  · change Lv M (il Λ) 2 (fS (rsc R z) j)
    have h1 : Lv M (il Λ) 1 ((killing c (E j) (Fv j))⁻¹ • Fv j) :=
      Lv.of_dv (e := 0) (hd j) (by
        rw [smul_smul, mul_inv_cancel₀ (h0 j), one_smul]; exact Lv.of_mem (hF j))
    convert (hf.ks j).lv hN h1 using 1
    rw [rsc_fS, smul_smul, hk, ht' j, smul_smul]
    congr 1
    have h2 := h0 j
    rw [hk] at h2
    have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have h4 := right_ne_zero_of_mul h2
    have := ht0 j
    simp only [z, Units.val_mk0]; field_simp
  · change Lv M (il Λ) 2 (eS (rsc R z) j)
    rw [rsc_eS]; exact Lv.of_mem (by rw [show ((z j : Lˣ) : L) = t j from rfl, ← ht]; exact hE j)

end Can
end Lat

end

end WeightModel.HW
