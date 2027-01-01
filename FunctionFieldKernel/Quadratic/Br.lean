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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Quadratic.QE
public import FunctionFieldKernel.Inputs.Defs
public import FunctionFieldKernel.Algebra.Split
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Adic
public import TauCeti.FieldTheory.FunctionField.AffineModel.Place

/-! Bridge between the places of `KernelCore` and the places of `ClassField`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

namespace Inputs.Quadratic

open ClassField
open KernelCore.Embed (IsNorm Rep nrms mem_nrms isNorm_sq isNorm_of_isSquare isNorm_neg_self)

noncomputable section

open KernelCore (FFld Fq OInt RatF Place Kv Kinf vinf toInf LocSq InfSq ResSq OrdGe Alg Aniso)
open scoped WithZero
open IsDedekindDomain

variable {k : Type} [Field k] [FFld k]
attribute [local instance] algC

theorem towFR : IsScalarTower (Fq k) (RatFunc (Fq k)) k := IsScalarTower.of_algebraMap_eq fun c => by
  rw [IsScalarTower.algebraMap_apply (Fq k) (Polynomial (Fq k)) k,
    IsScalarTower.algebraMap_apply (Polynomial (Fq k)) (RatFunc (Fq k)) k,
    ← IsScalarTower.algebraMap_apply (Fq k) (Polynomial (Fq k)) (RatFunc (Fq k))]

instance : FF (Fq k) k :=
  haveI := towFR (k := k)
  ⟨TauCeti.isFunctionField_iff_functionField.2 inferInstance⟩

variable (k) in
/-- All places of `k`. -/
abbrev PK := Pl (Fq k) k

theorem trivOn (w : Valuation k ℤᵐ⁰) : w.IsTrivialOn (Fq k) := ⟨fun c hc => by
  have := Fintype.ofFinite (Fq k)
  have h := congrArg (fun c => w (algebraMap (Fq k) k c))
    (FiniteField.pow_card_sub_one_eq_one c hc)
  simp only [map_pow, map_one] at h
  have hn : Fintype.card (Fq k) - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  exact (pow_eq_one_iff_of_nonneg zero_le hn).1 h⟩

/-- The place attached to a finite place. -/
def pl (v : Place k) : PK k := ⟨v.valuation k, v.valuation_surjective k, trivOn _⟩

theorem pl_val (v : Place k) : (pl v).valuation = v.valuation k := rfl
theorem pl_ord (v : Place k) (x : k) : (pl v).ord x = KernelCore.ordv v x := (rfl)
theorem pl_deep (v : Place k) (n : ℤ) (x : k) : Deep (pl v) n x ↔ OrdGe v n x := Iff.rfl

theorem deep_int0 (v : Place k) (x : OInt k) : Deep (pl v) 0 x :=
  deep_zero_iff.2 (v.valuation_le_one x)

theorem deep_int1 (v : Place k) (x : OInt k) : Deep (pl v) 1 x ↔ x ∈ v.asIdeal :=
  deep_one_iff.trans (v.valuation_lt_one_iff_mem x)

theorem pl_inj : Function.Injective (pl (k := k)) := fun v w h => by
  ext x
  rw [← deep_int1, ← deep_int1, h]

theorem ord_int0 {v : Place k} {x : OInt k} (h : x ∉ v.asIdeal) : (pl v).ord x = 0 := by
  rw [← deep_int1] at h
  have h0 : (x : k) ≠ 0 := fun h0 => h (h0 ▸ deep_zero)
  have := (deep_int0 v x).le h0
  rw [deep_iff h0] at h; omega

theorem notMem_iff {v : Place k} {x : OInt k} : x ∉ v.asIdeal ↔ (x : k) ≠ 0 ∧ (pl v).ord x = 0 :=
  ⟨fun h => ⟨fun h0 => h ((deep_int1 v x).1 (h0 ▸ deep_zero)), ord_int0 h⟩,
    fun ⟨h0, h⟩ h' => by have := ((deep_int1 v x).2 h').le h0; omega⟩

theorem oddRes (v : Place k) : KernelCore.OddRes v := fun h =>
  v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h KernelCore.two_unit_OInt)

/-- `-1` is a square. -/
theorem neg_one_sq : (-1 : kˣ) ∈ pws 2 kˣ := by
  have := Fintype.ofFinite (Fq k)
  obtain ⟨i, hi⟩ : IsSquare (-1 : Fq k) := FiniteField.isSquare_neg_one_iff.2 (by
    rw [← Nat.card_eq_fintype_card, FFld.mod4 (k := k)]; omega)
  exact mem_pws_two.2 ⟨algebraMap (Fq k) k i, by rw [← map_mul, ← hi]; simp⟩

/-! ### Completions -/

/-- The identification of the two completions. -/
def cE (v : Place k) : (pl v).Completion ≃+* Kv v :=
  (TauCeti.Place.completionEquivAdicCompletionOfValuationEq (Fq k) k v (pl v) rfl).toRingEquiv

theorem cE_alg (v : Place k) (x : k) : cE v (algebraMap k _ x) = algebraMap k (Kv v) x :=
  TauCeti.Place.completionEquivAdicCompletionOfValuationEq_completionEmbedding _ _ _ _ _ x

theorem cE_val (v : Place k) (x : (pl v).Completion) :
    Valued.v (cE v x) = (cp (pl v)).valuation x :=
  TauCeti.Place.valuation_completionEquivAdicCompletionOfValuationEq _ _ _ _ _ x

theorem cE_symm_alg (v : Place k) (x : k) : (cE v).symm (algebraMap k (Kv v) x) = algebraMap k _ x :=
  (cE v).symm_apply_eq.2 (cE_alg v x).symm

theorem cE_symm_val (v : Place k) (x : Kv v) :
    (cp (pl v)).valuation ((cE v).symm x) = Valued.v x := by
  rw [← cE_val, RingEquiv.apply_symm_apply]

theorem isSquare_equiv {A B : Type} [Field A] [Field B] (e : A ≃+* B) {x : A} :
    IsSquare (e x) ↔ IsSquare x :=
  ⟨fun ⟨y, h⟩ => ⟨e.symm y, e.injective (by simpa using h)⟩,
    fun ⟨y, h⟩ => ⟨e y, by rw [h, map_mul]⟩⟩

theorem isNorm_equiv {A B : Type} [Field A] [Field B] (e : A ≃+* B) {x y : A} :
    IsNorm (e x) (e y) ↔ IsNorm x y :=
  ⟨fun h => by simpa using h.map e.symm.toRingHom, fun h => h.map e.toRingHom⟩

theorem locSq_iff (v : Place k) (x : kˣ) : LocSq v x ↔ x ∈ lsq (pl v) := by
  rw [LocSq, ← cE_alg, isSquare_equiv, isSquare_C]

theorem isNorm_iff (v : Place k) (a : k) (b : kˣ) :
    IsNorm (algebraMap k (Kv v) a) (algebraMap k (Kv v) b) ↔ b ∈ lnm (pl v) a := by
  rw [← cE_alg, ← cE_alg, isNorm_equiv, isNorm_C]

theorem lnmF_eq (v : Place k) (a : k) : KernelCore.Embed.lnmF a v = lnm (pl v) a :=
  Subgroup.ext fun b => KernelCore.Embed.mem_lnmF.trans (isNorm_iff v a b)

/-! ### The place at infinity -/

section Inf
variable [RatF k]

theorem rat_alg (c : Fq k) : algebraMap (RatFunc (Fq k)) k (algebraMap (Fq k) _ c) =
    algebraMap (Fq k) k c := haveI := towFR (k := k); (IsScalarTower.algebraMap_apply (Fq k) _ k c).symm

theorem vinf_alg (f : RatFunc (Fq k)) : vinf k (algebraMap _ k f) = KernelCore.vinfR (Fq k) f := by
  rw [← RatF.rat_eq, RatF.vinf_eq]

theorem vinf_X : vinf k (algebraMap (RatFunc (Fq k)) k RatFunc.X) = WithZero.exp 1 := by
  classical
  rw [vinf_alg]; exact RatFunc.inftyValuation.X _

variable (k) in
/-- The place at infinity. -/
def pinf : PK k where
  valuation := vinf k
  valuation_surjective γ := by
    by_cases h : γ = 0
    · exact ⟨0, by rw [h, map_zero]⟩
    · exact ⟨algebraMap (RatFunc (Fq k)) k RatFunc.X ^ WithZero.log γ, by
        rw [map_zpow₀, vinf_X, ← WithZero.exp_zsmul, smul_eq_mul, mul_one, WithZero.exp_log h]⟩
  isTrivialOn := trivOn _

theorem isSquare_C' {F K : Type} [Field F] [Field K] [_root_.Algebra F K] [NeZero (2 : K)]
    (w : Valuation K ℤᵐ⁰) (h1 : Function.Surjective w) (h2 : w.IsTrivialOn F) (x : Kˣ) :
    IsSquare ((UniformSpace.Completion.coeRingHom : WithVal w →+* w.Completion)
      ((WithVal.equiv w).symm x)) ↔ x ∈ lsq (⟨w, h1, h2⟩ : Pl F K) :=
  isSquare_C (v := (⟨w, h1, h2⟩ : Pl F K)) x

theorem isNorm_C' {F K : Type} [Field F] [Field K] [_root_.Algebra F K] [NeZero (2 : K)]
    (w : Valuation K ℤᵐ⁰) (h1 : Function.Surjective w) (h2 : w.IsTrivialOn F) (a : K) (b : Kˣ) :
    IsNorm ((UniformSpace.Completion.coeRingHom : WithVal w →+* w.Completion)
      ((WithVal.equiv w).symm a))
      ((UniformSpace.Completion.coeRingHom : WithVal w →+* w.Completion)
      ((WithVal.equiv w).symm b)) ↔ b ∈ lnm (⟨w, h1, h2⟩ : Pl F K) a :=
  isNorm_C (v := (⟨w, h1, h2⟩ : Pl F K)) a b

theorem infSq_iff (x : kˣ) : InfSq (x : k) ↔ x ∈ lsq (pinf k) :=
  isSquare_C' (F := Fq k) (vinf k) _ _ x

theorem isNormI_iff (a : k) (b : kˣ) : IsNorm (toInf k a) (toInf k b) ↔ b ∈ lnm (pinf k) a :=
  isNorm_C' (F := Fq k) (vinf k) _ _ a b

theorem lnmI_eq (a : k) : KernelCore.Embed.lnmI a = lnm (pinf k) a :=
  Subgroup.ext fun b => KernelCore.Embed.mem_lnmI.trans (isNormI_iff a b)

theorem pl_ne_pinf (v : Place k) : pl v ≠ pinf k := fun h => by
  have h1 : (pl v).valuation (algebraMap (RatFunc (Fq k)) k RatFunc.X) ≤ 1 := by
    rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply _ (OInt k) k]
    exact v.valuation_le_one _
  rw [h] at h1
  change vinf k _ ≤ 1 at h1
  rw [vinf_X, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1; omega

/-- Every place is finite or `∞`. -/
theorem pl_cases (P : PK k) : P = pinf k ∨ ∃ v : Place k, pl v = P := by
  classical
  set w := P.valuation.comap (algebraMap (RatFunc (Fq k)) k) with hw
  have : w.IsTrivialOn (Fq k) := ⟨fun c hc => by
    rw [hw, Valuation.comap_apply, rat_alg]; exact P.isTrivialOn.eq_one c hc⟩
  rcases lt_or_ge 1 (w RatFunc.X) with h | h
  · left
    have he := RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X h
    refine TauCeti.Place.eq_of_isEquiv fun x y => ?_
    obtain ⟨x, rfl⟩ := (RatF.rat (k := k)).surjective x
    obtain ⟨y, rfl⟩ := (RatF.rat (k := k)).surjective y
    change _ ↔ vinf k _ ≤ vinf k _
    rw [RatF.vinf_eq, RatF.vinf_eq, RatF.rat_eq, RatF.rat_eq]
    exact he x y
  · right
    have hR : ∀ r : OInt k, algebraMap (OInt k) k r ∈ P.integers := fun r => by
      obtain ⟨f, rfl⟩ := (RatF.poly (k := k)).surjective r
      rw [RatF.poly_eq, ← IsScalarTower.algebraMap_apply]
      induction f using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add]; exact add_mem hf hg
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        refine mul_mem ?_ (pow_mem ?_ n)
        · rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
          exact P.algebraMap_mem_integers c
        · rw [IsScalarTower.algebraMap_apply _ (RatFunc (Fq k)) k, RatFunc.algebraMap_X]
          exact h
    exact ⟨P.center hR, TauCeti.Place.ext (P.valuation_center hR)⟩

theorem forall_pl {p : PK k → Prop} (hi : p (pinf k)) (hf : ∀ v, p (pl v)) (P : PK k) : p P :=
  (pl_cases P).elim (fun h => h ▸ hi) fun ⟨v, h⟩ => h ▸ hf v

/-! ### The principles in the vocabulary of `KernelCore` -/

theorem hasseNorm : KernelCore.Embed.HasseNorm k := fun a b ha hb hf hi =>
  mem_nrms.1 (hasse_nrms (F := Fq k) (Units.mk0 a ha) (Units.mk0 b hb) (forall_pl
    ((isNormI_iff a (Units.mk0 b hb)).1 hi) fun v => (isNorm_iff v a (Units.mk0 b hb)).1 (hf v)))

theorem repCrit : KernelCore.Embed.RepCrit k := fun a b f ha hb hf hfin hinf => by
  have hf0 := KernelCore.Embed.ne_zero_of_not_isSquare hf
  refine rep_crit (F := Fq k) neg_one_sq (Units.mk0 a ha) (Units.mk0 b hb) (Units.mk0 f hf0) hf
    (forall_pl (fun h h' => hinf (fun h'' => h ((isNormI_iff a (Units.mk0 b hb)).1 h''))
      ((infSq_iff (Units.mk0 f hf0)).2 h')) fun v h h' =>
      hfin v (fun h'' => h ((isNorm_iff v a (Units.mk0 b hb)).1 h''))
        ((locSq_iff v (Units.mk0 f hf0)).2 h'))

theorem binormK : KernelCore.Embed.Binorm k := fun a b ha hb c hf hi =>
  binorm (F := Fq k) neg_one_sq (Units.mk0 a ha) (Units.mk0 b hb) c (forall_pl
    (by rwa [lnmI_eq, lnmI_eq] at hi) fun v => by have := hf v; rw [lnmF_eq, lnmF_eq] at this; exact this)

theorem normApi : KernelCore.Embed.NormApi k := ⟨hasseNorm, repCrit, binormK⟩

end Inf

theorem ne_zero_of_aniso {K : Type} [Field K] {a b : K} (h : Aniso a b) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · rintro rfl
    simpa using congrArg QuaternionAlgebra.imI (h ⟨0, 1, 0, 0⟩ (by simp [KernelCore.nrd]))
  · rintro rfl
    simpa using congrArg QuaternionAlgebra.imJ (h ⟨0, 0, 1, 0⟩ (by simp [KernelCore.nrd]))

theorem aniso_iff {K : Type} [Field K] [NeZero (2 : K)] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Aniso a b ↔ ¬ IsNorm a b := by
  have := KernelCore.Algebra.splits_iff_isotropic ha hb
  rw [show IsNorm a b ↔ KernelCore.Algebra.Splits a b from
    exists_congr fun _ => exists_congr fun _ => eq_comm, this, Aniso]
  exact ⟨fun h ⟨x, hx, h0⟩ => hx (h x h0), fun h x h0 => by_contra fun hx => h ⟨x, hx, h0⟩⟩

theorem embedThm (Q : Alg) : KernelCore.EmbedThm Q := fun f ⟨hf, hfin, hinf⟩ => by
  obtain ⟨ha, hb⟩ := ne_zero_of_aniso Q.aniso
  obtain ⟨x, y, z, rfl⟩ := repCrit Q.a Q.b f ha hb hf
    (fun v h => hfin v ((aniso_iff ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)).2 h))
    fun h => hinf ((aniso_iff ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)).2 h)
  refine ⟨⟨0, x, y, z⟩, ?_⟩
  rw [KernelCore.IsRoot, QuaternionAlgebra.algebraMap_eq]
  ext <;> simp <;> ring

theorem embed : Inputs.Contract.Embed := ⟨fun _ _ _ _ => normApi, embedThm⟩

end

end Inputs.Quadratic
