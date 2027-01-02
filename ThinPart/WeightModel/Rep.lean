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

import all TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
import all TauCeti.Algebra.Lie.HighestWeight.Basic
public import ThinPart.WeightModel.Coord
public import ThinPart.LieArith.SplitC
public import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst)

noncomputable section

/-! # The sum of the fundamental modules -/

section Props
variable {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F} {R : RFr S c}

theorem Blk.mem {lam : Fin S.r → ℤ} (B : Blk R lam) (x : Vec B.n F) : x ∈ cyc R B.rep B.top :=
  B.gen ▸ Submodule.mem_top

theorem Blk.wt_top {lam : Fin S.r → ℤ} (B : Blk R lam) {a : Fin B.n} (ha : B.top a ≠ 0) :
    B.wt a = lam := funext fun j => by
  have := congrFun (B.isTop.wt j) a
  rw [B.diag, mulVec_diagonal] at this
  exact Int.cast_injective (α := F) (mul_right_cancel₀ ha this)

theorem Blk.exists_wt {lam : Fin S.r → ℤ} (B : Blk R lam) : ∃ a, B.wt a = lam :=
  let ⟨a, ha⟩ := Function.ne_iff.1 B.isTop.ne; ⟨a, B.wt_top ha⟩

theorem Blk.n_pos {lam : Fin S.r → ℤ} (B : Blk R lam) : 0 < B.n :=
  let ⟨a, _⟩ := B.exists_wt; a.pos

theorem Blk.hμ_top {lam : Fin S.r → ℤ} (B : Blk R lam) (μ : Fin S.r → ℤ) :
    B.rep.τ (hμ R μ) *ᵥ B.top = ((lam ⬝ᵥ μ : ℤ) : F) • B.top := hμ_apply B.isTop.wt

/-- An ideal containing no nonzero integral combination of simple coroots is zero. -/
theorem ideal_eq_bot (hc : IsSemisimple c) {I : Submodule F (Vec D F)} (hI : IsIdeal c I)
    (h : ∀ μ, hμ R μ ∈ I → μ = 0) : I = ⊥ := by
  let K : Submodule F (Vec D F) := LinearMap.range
    ({ toFun := R.cart, map_add' := R.cart_add, map_smul' := R.cart_smul } :
      (Fin S.r → F) →ₗ[F] Vec D F)
  have hK : Shared.Tor.Sub R (I ⊔ K) :=
    ⟨fun t => Submodule.mem_sup_right ⟨t, rfl⟩, fun x hx' y hy' => by
      obtain ⟨y, hy, _, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy'
      change br c x (y + R.cart t) ∈ _
      rw [br_add_right]
      refine add_mem (Submodule.mem_sup_left (hI x y hy)) ?_
      obtain ⟨x, hx, _, ⟨t', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx'
      change br c (x + R.cart t') (R.cart t) ∈ _
      rw [br_add_left, R.br_cart_cart, add_zero, br_swap hc]
      exact Submodule.mem_sup_left (neg_mem (hI _ x hx))⟩
  have hroot : ∀ x ∈ I, ∀ i, R.co (.inr i) x = 0 := fun x hx i => by
    by_contra hi
    obtain ⟨y, hy, _, ⟨t, rfl⟩, e⟩ := Submodule.mem_sup.1 (hK.comp (Submodule.mem_sup_left hx) hi)
    have h2 : ((2 : ℤ) : F) • R.e i ∈ I := by
      have := hI (R.cart (cst F (S.cor i))) y hy
      have e2 := congrArg (br c (R.cart (cst F (S.cor i)))) e
      change br c _ (y + R.cart t) = _ at e2
      rw [br_add_right, R.br_cart_cart, add_zero, R.br_cart_e, ev_cst, S.ev_cor] at e2
      rwa [e2] at this
    rw [Submodule.smul_mem_iff _ (by simp)] at h2
    have h3 := hI (R.e (S.neg i)) _ h2
    rw [br_swap hc, R.br_opp, neg_mem_iff, ← hμ_co] at h3
    have := S.two i
    rw [h _ h3] at this; simp at this
  refine eq_bot_iff.2 fun x hx => ?_
  rw [Submodule.mem_bot]
  have e := R.eq_cart (hroot x hx)
  rw [e] at hx ⊢
  have : (fun j => R.co (.inl j) x) = 0 := funext fun j => by
    have h1 := hI (R.e (S.s j)) _ hx
    rw [br_swap hc, R.br_cart_e, S.ev_s] at h1
    by_contra hj
    have := hroot _ h1 (S.s j)
    simp at this; exact hj this
  rw [this]; simp [RFr.cart]

namespace BRep
variable (X : BRep R)

/-- The assembled representation is faithful. -/
theorem inj (hc : IsSemisimple c) : Function.Injective X.τ := by
  rw [← LinearMap.ker_eq_bot]
  refine ideal_eq_bot (R := R) hc (fun x y hy => ?_) fun μ hm => funext fun j => ?_
  · rw [LinearMap.mem_ker] at *; simp [X.hom, hy]
  · have h0 : (X.B j).rep.τ (hμ R μ) = 0 := by
      have := congrArg (blk · j) (LinearMap.mem_ker.1 hm)
      rw [τ_apply, blk_asm] at this; exact this
    have := (X.B j).hμ_top μ
    rw [h0, zero_mulVec, single_dotProduct, one_mul] at this
    exact Int.cast_eq_zero.1 ((smul_eq_zero.1 this.symm).resolve_right (X.B j).isTop.ne)

theorem faithful (hc : IsSemisimple c) : IsFaithfulRep c X.τ := ⟨X.inj hc, X.hom⟩

/-- The weights span the whole weight lattice. -/
theorem span_wt : Submodule.span ℤ (Set.range X.wt) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℤ (Fin S.r)).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := (X.B i).exists_wt
  refine ⟨X.ix ⟨i, a⟩, ?_⟩
  have : ∀ p : Σ i, Fin (X.sz i), X.wt (X.ix p) = (X.B p.1).wt p.2 := fun p =>
    congrArg (fun p : Σ i, Fin (X.sz i) => (X.B p.1).wt p.2) (X.ix.symm_apply_apply p)
  rw [this, ha, Pi.basisFun_apply]

end BRep
end Props

/-! ### Existence -/

section Of
variable {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

theorem sgn_rsysOf : Sgn (rsysOf b) := fun i => by
  rcases (b.exists_root_eq_sum_int ((rIx b).symm i)).choose_spec.2.1 with h | h
  · exact Or.inl fun j => h.le _
  · exact Or.inr fun j => h.le _

theorem C_le (i j : Fin (rsysOf b).r) : |(rsysOf b).C i j| ≤ 4 := by
  have := P.pairingIn_pairingIn_mem_set_of_isCrystallographic ((sIx b).symm i) ((sIx b).symm j)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
  change |P.pairingIn ℤ ((sIx b).symm i) ((sIx b).symm j)| ≤ 4
  rw [abs_le]; omega

end Of

/-- The total dimension of the fundamental modules. -/
def dimOf {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) : ℕ := ∑ i, rk C (Pi.single i 1)

section Exist
open LieAlgebra LieAlgebra.IsKilling LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : ℕ} {F : Type} [Field F] [CharZero F] {B : SBr D F} (C : SplitC B)

theorem R_v (a : C.S.Ix) : C.R.v a = LieOf.vec B (rfrV C.b C.x a) :=
  congrArg (LieOf.vec B) (rfrB_apply C.hx _)

theorem hS_coroot (j : Fin C.S.r) :
    hS C.R j = LieOf.vec B (coroot ((sIx C.b).symm j).1.1 : LieOf B) := by
  rw [← br_eS_fS, eS, fS, RFr.e, RFr.e, R_v, R_v, ← LieOf.vec_lie]
  simp only [rfrV]
  rw [rfr_neg, C.hx.lie_neg _ (C.H.isNonZero_coe_root _)]
  congr 3
  exact congrArg Subtype.val ((rIx C.b).symm_apply_apply _)

/-- A finite-dimensional Lie module in coordinates. -/
def ofLie (V : Type) [AddCommGroup V] [Module F V] [LieRingModule (LieOf B) V]
    [LieModule F (LieOf B) V] [FiniteDimensional F V] : LRep B.c (finrank F V) where
  τ := (LinearMap.toMatrixAlgEquiv (finBasis F V)).toLinearMap ∘ₗ
    (toEnd F (LieOf B) V).toLinearMap ∘ₗ (LieOf.vec B).symm.toLinearMap
  hom x y := by
    change LinearMap.toMatrixAlgEquiv (finBasis F V)
      (toEnd F (LieOf B) V ⁅(LieOf.vec B).symm x, (LieOf.vec B).symm y⁆) = _
    rw [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, map_mul]; rfl

theorem ofLie_apply {V : Type} [AddCommGroup V] [Module F V] [LieRingModule (LieOf B) V]
    [LieModule F (LieOf B) V] [FiniteDimensional F V] (x : LieOf B) (v : V) :
    (ofLie (B := B) V).τ (LieOf.vec B x) *ᵥ (finBasis F V).repr v =
      (finBasis F V).repr ⁅x, v⁆ :=
  LinearMap.toMatrix_mulVec_repr (finBasis F V) (finBasis F V) (toEnd F (LieOf B) V x) v

/-- The fundamental weight. -/
def fwL (i : Fin C.S.r) : Dual F C.H := by
  classical exact C.b.toCoweightBasis.coord ((sIx C.b).symm i)

theorem fwL_apply (i : Fin C.S.r) (j : C.b.support) :
    fwL C i ((rootSystem C.H).coroot j) = ((Pi.single i 1 : Fin C.S.r → ℤ) (sIx C.b j) : ℤ) := by
  classical
  rw [fwL, ← C.b.toCoweightBasis_apply j, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  by_cases h : sIx C.b j = i
  · subst h; simp
  · rw [if_neg h, if_neg fun e => h (by rw [e]; simp)]; simp

theorem exists_blk (i : Fin C.S.r) :
    ∃ X : Blk C.R (Pi.single i 1), X.n = rk C.S.C (Pi.single i 1) := by
  have hdom : TauCeti.IsDominantIntegral C.b (fwL C i) := fun j hj => by
    rw [fwL_apply C i ⟨j, hj⟩]
    by_cases h : sIx C.b ⟨j, hj⟩ = i
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  haveI := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hdom
  let V := TauCeti.irreducibleQuotient C.b (fwL C i)
  let v : V := TauCeti.irreducibleQuotientGenerator C.b (fwL C i)
  have hv := TauCeti.isHighestWeightVector_irreducibleQuotientGenerator C.b (fwL C i)
  have htop : IsTop C.R (ofLie (B := B) V) (Pi.single i 1) ((finBasis F V).repr v) := by
    refine ⟨fun h => hv.ne_zero ((finBasis F V).repr.map_eq_zero_iff.1 (DFunLike.coe_injective h)), fun j => ?_, fun j => ?_⟩
    · rw [hS_coroot, ofLie_apply, hv.lie_eq_smul, map_smul]
      have := fwL_apply C i ((sIx C.b).symm j)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; rfl
    · rw [eS, RFr.e, R_v, ofLie_apply]
      simp only [rfrV]
      have e : (rIx C.b).symm (C.S.s j) = ((sIx C.b).symm j).1 := (rIx C.b).symm_apply_apply _
      rw [e, hv.lie_eq_zero_of_mem_rootSpace
        (TauCeti.support_subset_posRoots _ _ ((sIx C.b).symm j).2) (C.hx.mem_rootSpace _),
        map_zero]; rfl
  obtain ⟨T, -⟩ := htop.exists_top B.hc (sgn_rsysOf C.b)
  exact ⟨T.blk', rfl⟩

/-- The sum of the fundamental modules of a split Cartan subalgebra. -/
def brep : BRep C.R := ⟨fun i => (exists_blk C i).choose⟩

theorem brep_n : (brep C).n = dimOf C.S.C := sum_congr rfl fun i _ => (exists_blk C i).choose_spec

end Exist

/-- Every split Cartan subalgebra in dimension `D` has a faithful
block-diagonal representation, the sum of the fundamental modules, of dimension bounded in
terms of `D`. -/
theorem exists_brep (D : ℕ) : ∃ N, ∀ {F : Type} [Field F] [CharZero F] {B : SBr D F}
    (C : SplitC B), ∃ X : BRep C.R, X.n ≤ N ∧ Function.Injective X.τ ∧
      Submodule.span ℤ (Set.range X.wt) = ⊤ := by
  obtain ⟨N, hN⟩ := exists_bound D fun _ C => dimOf C
  refine ⟨N, fun {F} _ _ {B} C => ⟨brep C, ?_, (brep C).inj B.hc, (brep C).span_wt⟩⟩
  rw [brep_n]
  exact hN _ (by have := C.R.card_eq; omega) _ (C_le C.b)

end

end WeightModel.HW
