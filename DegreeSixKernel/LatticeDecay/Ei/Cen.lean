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
public import DegreeSixKernel.LatticeDecay.Ei.Nrd
public import DegreeSixKernel.KernelCore.Ob.Api
public import DegreeSixKernel.KernelCore.AM.Filt
public import DegreeSixKernel.KernelCore.AM.Real
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The centralizer of `s` as a cubic division algebra over `k0`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField
open scoped Quaternion

noncomputable section
variable {Z : Setup}

section Inv
variable (I : Invol Z)

theorem r_ne : (I.r : ℚ) ≠ 0 := by exact_mod_cast I.neg.ne

theorem r_neg : (I.r : ℚ) < 0 := by exact_mod_cast I.neg

theorem s_ne : I.s ≠ 0 := fun h ↦ r_ne I (by
  have := I.sq
  rw [h, mul_zero] at this
  exact (algebraMap ℚ Z.D).injective (by rw [map_intCast, ← this, map_zero]))

theorem s_sq : I.s * I.s = (I.r : ℚ) • (1 : Z.D) := by
  rw [I.sq, Int.cast_smul_eq_zsmul, zsmul_one]

theorem s_notMem : I.s ∉ Set.range (algebraMap ℚ Z.D) := by
  rintro ⟨q, hq⟩
  have : q * q = I.r := (algebraMap ℚ Z.D).injective (by rw [map_mul, hq, I.sq, map_intCast])
  linarith [mul_self_nonneg q, r_neg I]

/-- `x ↦ s x s`. -/
def sxs : Z.D →ₗ[ℚ] Z.D := LinearMap.mulLeftRight ℚ (I.s, I.s)

/-- The map `x ↦ r x + s x s` onto the centralizer of `s`. -/
def fPlus : Z.D →ₗ[ℚ] Z.D := (I.r : ℚ) • LinearMap.id + sxs I

/-- The map `x ↦ r x - s x s` onto the anticentralizer of `s`. -/
def fMinus : Z.D →ₗ[ℚ] Z.D := (I.r : ℚ) • LinearMap.id - sxs I

theorem fPlus_apply (x : Z.D) : fPlus I x = (I.r : ℚ) • x + I.s * x * I.s := rfl
theorem fMinus_apply (x : Z.D) : fMinus I x = (I.r : ℚ) • x - I.s * x * I.s := rfl

theorem sxs_mul_s (x : Z.D) : I.s * x * I.s * I.s = (I.r : ℚ) • (I.s * x) := by
  rw [mul_assoc, s_sq, mul_smul_comm, mul_one]

theorem s_mul_sxs (x : Z.D) : I.s * (I.s * x * I.s) = (I.r : ℚ) • (x * I.s) := by
  rw [← mul_assoc, ← mul_assoc, s_sq, smul_mul_assoc, smul_mul_assoc, one_mul]

theorem comm_fPlus (x : Z.D) : Commute (fPlus I x) I.s := by
  change _ = _
  rw [fPlus_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sxs_mul_s, s_mul_sxs,
    add_comm]

theorem anti_fMinus (x : Z.D) : fMinus I x * I.s = -(I.s * fMinus I x) := by
  rw [fMinus_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, sxs_mul_s, s_mul_sxs,
    neg_sub]

theorem fPlus_of_comm {x : Z.D} (h : Commute x I.s) : fPlus I x = (2 * (I.r : ℚ)) • x := by
  rw [fPlus_apply, ← h.eq, mul_assoc, s_sq, mul_smul_comm, mul_one, two_mul, add_smul]

theorem fPlus_add_fMinus (x : Z.D) : fPlus I x + fMinus I x = (2 * (I.r : ℚ)) • x := by
  rw [fPlus_apply, fMinus_apply, two_mul, add_smul]; abel

theorem exists_anti : ∃ J : Z.D, J ≠ 0 ∧ J * I.s = -(I.s * J) := by
  by_contra! H
  have hc : I.s ∈ Subalgebra.center ℚ Z.D := Subalgebra.mem_center_iff.2 fun x ↦ by
    have h0 : fMinus I x = 0 := by_contra fun h ↦ H _ h (anti_fMinus I x)
    have := (comm_fPlus I x).eq
    rw [fMinus_apply, sub_eq_zero] at h0
    rw [fPlus_apply, ← h0, ← two_smul ℚ, smul_smul, smul_mul_assoc, mul_smul_comm] at this
    exact smul_right_injective _ (mul_ne_zero two_ne_zero (r_ne I)) this
  obtain ⟨q, hq⟩ := (Algebra.IsCentral.mem_center_iff ℚ).1 hc
  exact s_notMem I ⟨q, hq.symm⟩

/-- `kq` as an algebra map. -/
def kqH : K0 I →ₐ[ℚ] Z.D := QuadraticAlgebra.lift ⟨I.s, by rw [s_sq, zero_smul, add_zero]⟩

@[simp] theorem kqH_apply (z : K0 I) : kqH I z = kq I z := rfl

theorem kq_omega : kq I QuadraticAlgebra.omega = I.s := by simp [kq]

theorem kq_mul (z w : K0 I) : kq I (z * w) = kq I z * kq I w := map_mul (kqH I) z w

theorem kq_inj : Function.Injective (kq I) := by
  change Function.Injective (kqH I)
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  change z.re • (1 : Z.D) + z.im • I.s = 0 at hz
  by_cases h : z.im = 0
  · rw [h, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one] at hz
    exact QuadraticAlgebra.ext ((map_eq_zero _).1 hz) h
  · refine absurd ⟨-(z.im⁻¹ * z.re), ?_⟩ (s_notMem I)
    have e := congrArg (z.im⁻¹ • ·) (eq_neg_of_add_eq_zero_right hz)
    simp only [smul_smul, inv_mul_cancel₀ h, one_smul, smul_neg] at e
    rw [Algebra.algebraMap_eq_smul_one, e, neg_smul]

end Inv

/-- The centralizer `A` of `s`, a cubic division algebra over its centre `F ≅ k0`. -/
structure Cen (I : Invol Z) where
  F : Type
  [fF : Field F]
  [nF : NumberField F]
  A : Type
  [dA : DivisionRing A]
  [aA : Algebra F A]
  [cA : IsCub F A]
  /-- The embedding in `D`. -/
  ι : A →+* Z.D
  /-- The identification with `k0`. -/
  κ : K0 I ≃+* F
  rank : finrank ℚ F = 2
  comm : ∀ x, Commute (ι x) I.s
  surj : ∀ y, Commute y I.s → ∃ x, ι x = y
  ι_κ : ∀ z, ι (algebraMap F A (κ z)) = kq I z

attribute [instance] Cen.fF Cen.nF Cen.dA Cen.aA Cen.cA

variable {I : Invol Z}

open scoped IsMulCommutative in
theorem exists_cen_gen {k D : Type} [Field k] [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D] (hD : finrank k D = 36) (s : D)
    {Q : Type} [CommRing Q] [Algebra k Q]
    (g : Q →ₐ[k] D) (hg : Function.Injective g) (hQ : finrank k Q = 2)
    (hgs : ∀ z, g z ∈ Algebra.adjoin k ({s} : Set D)) (hsg : s ∈ g.range) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (A : Type) (_ : DivisionRing A)
      (_ : Algebra F A) (_ : IsCub F A) (ι : A →+* D) (κ : Q ≃+* F),
      finrank k F = 2 ∧ (∀ x, Commute (ι x) s) ∧ (∀ y, Commute y s → ∃ x, ι x = y) ∧
        ∀ z, ι (algebraMap F A (κ z)) = g z := by
  have hs : finrank k (Algebra.adjoin k ({s} : Set D)) = 2 := by
    rw [show Algebra.adjoin k ({s} : Set D) = g.range from le_antisymm
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hsg)) (by rintro _ ⟨z, rfl⟩; exact hgs z),
      ← (AlgEquiv.ofInjective g hg).toLinearEquiv.finrank_eq, hQ]
  let L : Subalgebra k D := Algebra.adjoin k {s}
  let : Field L := (IsField.of_isDomain_of_finite k L).toField
  let C := Subalgebra.centralizer k (L : Set D)
  let : DivisionRing C := divisionRingOfFiniteDimensional k C
  let : Algebra.IsCentral L C := L.isCentral_centralizer
  let : Module.Finite L C := Module.Finite.of_restrictScalars_finite k L C
  have hsL : s ∈ L := Algebra.self_mem_adjoin_singleton k _
  have : IsCub L C := ⟨inferInstance, by
    have hC := TauCeti.finrank_mul_finrank_centralizer_of_isField L (Field.toIsField L)
    rw [← Module.finrank_mul_finrank k L C, hs, hD] at hC
    omega⟩
  have : FiniteDimensional k Q := Module.finite_of_finrank_pos (by omega)
  let κ : Q →ₐ[k] L := g.codRestrict L hgs
  have hinj : Function.Injective κ := fun z w h ↦ hg (congrArg Subtype.val h)
  have hbij : Function.Bijective κ := ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := κ.toLinearMap) (by rw [hQ, hs])).1 hinj⟩
  refine ⟨L, inferInstance, inferInstance, C, inferInstance, inferInstance, inferInstance,
    C.val.toRingHom, (AlgEquiv.ofBijective κ hbij).toRingEquiv, hs, fun x ↦ ?_,
    fun y hy ↦ ⟨⟨y, ?_⟩, rfl⟩, fun z ↦ rfl⟩
  · exact ((Subalgebra.mem_centralizer_iff k).1 x.2 s hsL).symm
  · rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    have : L ≤ Subalgebra.centralizer k {y} := Algebra.adjoin_le (Set.singleton_subset_iff.2
      ((Subalgebra.mem_centralizer_iff k).2 fun h hh ↦ by
        rw [Set.mem_singleton_iff.1 hh]; exact hy.eq))
    exact ((Subalgebra.mem_centralizer_iff k).1 (this hg) y rfl).symm

theorem nonempty_cen_aux (I : Invol Z) {F A : Type} [Field F] [CharZero F] [iF : Algebra ℚ F]
    [DivisionRing A] [Algebra F A] [IsCub F A] (ι : A →+* Z.D)
    (κ : K0 I ≃+* F) (hr : finrank ℚ F = 2) (hc : ∀ x, Commute (ι x) I.s)
    (hs : ∀ y, Commute y I.s → ∃ x, ι x = y) (hκ : ∀ z, ι (algebraMap F A (κ z)) = kq I z) :
    Nonempty (Cen I) := by
  obtain rfl : iF = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by omega)
  have : NumberField F := ⟨⟩
  exact ⟨⟨F, A, ι, κ, hr, hc, hs, hκ⟩⟩

theorem nonempty_cen (I : Invol Z) : Nonempty (Cen I) := by
  obtain ⟨F, _, _, A, _, _, _, ι, κ, hr, hc, hs, hκ⟩ := exists_cen_gen (k := ℚ)
    (by rw [Z.rank, Z.six]; rfl) I.s (kqH I) (kq_inj I)
    (QuadraticAlgebra.finrank_eq_two _ _) (fun z ↦
      add_mem (Subalgebra.smul_mem _ (one_mem _) _)
        (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ I.s) _))
    ⟨QuadraticAlgebra.omega, kq_omega I⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  exact nonempty_cen_aux I ι κ hr hc hs hκ

namespace Cen

variable (E : Cen I)

/-- The reduced norm. -/
def N : E.A →* E.F := nr E.F

theorem N_apply (x : E.A) : E.N x = nr E.F x := rfl

/-- The image of the centre in `D`. -/
def ιF : E.F →+* Z.D := E.ι.comp (algebraMap E.F E.A)

theorem ιF_apply (c : E.F) : E.ιF c = E.ι (algebraMap E.F E.A c) := rfl

@[simp] theorem ιF_κ (z : K0 I) : E.ιF (E.κ z) = kq I z := E.ι_κ z

theorem inj : Function.Injective E.ι := E.ι.injective

theorem ι_ne {x : E.A} (h : x ≠ 0) : E.ι x ≠ 0 := (map_ne_zero E.ι).2 h

theorem unC {x : E.A} (h : x ≠ 0) : UnC I (E.ι x) := ⟨E.comm x, E.ι_ne h⟩

theorem exists_of_unC {y : Z.D} (h : UnC I y) : ∃ x, x ≠ 0 ∧ E.ι x = y := by
  obtain ⟨x, rfl⟩ := E.surj y h.1
  exact ⟨x, fun e ↦ h.2 (by rw [e, map_zero]), rfl⟩

open Classical in
/-- A preimage under `ι`. -/
def pre (y : Z.D) : E.A := if h : Commute y I.s then (E.surj y h).choose else 0

theorem ι_pre {y : Z.D} (h : Commute y I.s) : E.ι (E.pre y) = y := by
  rw [pre, dif_pos h]; exact (E.surj y h).choose_spec

@[simp] theorem pre_ι (x : E.A) : E.pre (E.ι x) = x := E.inj (E.ι_pre (E.comm x))

theorem pre_ne {y : Z.D} (h : UnC I y) : E.pre y ≠ 0 := fun e ↦ h.2 (by
  rw [← E.ι_pre h.1, e, map_zero])

theorem ι_smul_rat (q : ℚ) (x : E.A) : E.ι ((q : E.F) • x) = q • E.ι x := by
  rw [Algebra.smul_def, map_mul, ← E.ιF_apply, map_ratCast, ← eq_ratCast (algebraMap ℚ Z.D),
    ← Algebra.smul_def]

/-- The generator `√r` of `F`. -/
def ω : E.F := E.κ QuadraticAlgebra.omega

@[simp] theorem ιF_ω : E.ιF E.ω = I.s := by rw [ω, ιF_κ, kq_omega]

theorem ω_sq : E.ω * E.ω = (I.r : E.F) := by
  apply E.ιF.injective
  rw [map_mul, ιF_ω, I.sq, map_intCast]

theorem no_real : IsEmpty (E.F →+* ℝ) := ⟨fun σ ↦ by
  have := congrArg σ E.ω_sq
  rw [map_mul, map_intCast] at this
  have hr : (I.r : ℝ) < 0 := by exact_mod_cast I.neg
  linarith [mul_self_nonneg (σ E.ω)]⟩

theorem κ_rat (q : ℚ) : E.κ (algebraMap ℚ (K0 I) q) = q := by
  exact RingHom.congr_fun (RingHom.ext_rat (E.κ.toRingHom.comp (algebraMap ℚ (K0 I)))
    (Rat.castHom E.F)) q

theorem κ_eq (z : K0 I) : E.κ z = z.re + z.im * E.ω := by
  conv_lhs => rw [show z = ⟨z.re, z.im⟩ from rfl, QuadraticAlgebra.mk_eq_add_smul_omega,
    Algebra.smul_def]
  rw [map_add, map_mul, κ_rat, κ_rat, ω]

/-- Conjugation on `F`. -/
def cjF : E.F ≃+* E.F := (E.κ.symm.trans starRingAut).trans E.κ

@[simp] theorem cjF_κ (z : K0 I) : E.cjF (E.κ z) = E.κ (star z) := by
  change E.κ (star (E.κ.symm (E.κ z))) = _
  rw [RingEquiv.symm_apply_apply]

@[simp] theorem cjF_cjF (c : E.F) : E.cjF (E.cjF c) = c := by
  obtain ⟨z, rfl⟩ := E.κ.surjective c
  simp

@[simp] theorem cjF_ω : E.cjF E.ω = -E.ω := by
  rw [ω, cjF_κ, κ_eq]; simp [ω]

theorem κ_norm (z : K0 I) :
    ((QuadraticAlgebra.norm z : ℚ) : E.F) = E.κ z * E.cjF (E.κ z) := by
  rw [cjF_κ, ← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, κ_rat]

theorem norm_κ (z : K0 I) : Algebra.norm ℚ (E.κ z) = QuadraticAlgebra.norm z := by
  let e : K0 I ≃ₐ[ℚ] E.F := AlgEquiv.ofRingEquiv (f := E.κ) fun q ↦ E.κ_rat q
  change Algebra.norm ℚ (e z) = _
  rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_apply]
  exact QuadraticAlgebra.det_toLinearMap_eq_norm z

theorem norm_eq_aux (c : E.F) : ((Algebra.norm ℚ c : ℚ) : E.F) = c * E.cjF c := by
  obtain ⟨z, rfl⟩ := E.κ.surjective c
  rw [norm_κ, κ_norm]

@[simp] theorem norm_cjF (c : E.F) : Algebra.norm ℚ (E.cjF c) = Algebra.norm ℚ c :=
  Rat.cast_injective (α := E.F) (by rw [norm_eq_aux, norm_eq_aux, cjF_cjF, mul_comm])

theorem norm_pos {c : E.F} (hc : c ≠ 0) : 0 < Algebra.norm ℚ c := by
  obtain ⟨z, rfl⟩ := E.κ.surjective c
  rw [norm_κ, QuadraticAlgebra.norm_def]
  have hz : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! h
    exact hc (by rw [show z = 0 from QuadraticAlgebra.ext h.1 h.2, map_zero])
  have := r_neg I
  rcases hz with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg z.im]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg z.re]

theorem norm_ne {c : E.F} (hc : c ≠ 0) : Algebra.norm ℚ c ≠ 0 := (E.norm_pos hc).ne'

/-! ### Cubic subfields -/

theorem with_sub_aux {L : Type} [Field L] [CharZero L] [iL : Algebra ℚ L] [Algebra E.F L]
    [IsScalarTower ℚ E.F L] [FiniteDimensional E.F L] {x : E.A} {P : Prop}
    (hL : finrank E.F L = 3) (f : L →ₐ[E.F] E.A) (y : L) (hy : f y = x)
    (H : ∀ (L : Type) [Field L] [NumberField L] [Algebra E.F L] (f : L →ₐ[E.F] E.A) (y : L),
      finrank E.F L = 3 → f y = x → P) : P := by
  obtain rfl : iL = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : FiniteDimensional ℚ L := Module.Finite.trans E.F L
  have : NumberField L := ⟨⟩
  exact H L f y hL hy

/-- Every element of `A` lies in a cubic subfield. -/
theorem with_sub (x : E.A) {P : Prop}
    (H : ∀ (L : Type) [Field L] [NumberField L] [Algebra E.F L] (f : L →ₐ[E.F] E.A) (y : L),
      finrank E.F L = 3 → f y = x → P) : P := by
  obtain ⟨L, _, _, f, y, _, hL, hy⟩ := exists_sub (F := E.F) x
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E.F L).injective
  exact E.with_sub_aux hL f y hy H

section Sub
variable {L : Type} [Field L] [NumberField L] [Algebra E.F L]

/-- The embedding of a subfield in `D`. -/
def emb (f : L →ₐ[E.F] E.A) : L →ₐ[ℚ] Z.D := (E.ι.comp f.toRingHom).toRatAlgHom

@[simp] theorem emb_apply (f : L →ₐ[E.F] E.A) (y : L) : E.emb f y = E.ι (f y) := rfl

theorem rank_sub (hL : finrank E.F L = 3) : finrank ℚ L = Z.n := by
  rw [← Module.finrank_mul_finrank ℚ E.F L, E.rank, hL, Z.six]

theorem N_emb (f : L →ₐ[E.F] E.A) (hL : finrank E.F L = 3) (y : L) :
    E.N (f y) = Algebra.norm E.F y := nr_emb f hL y

theorem no_real_sub (L : Type) [Field L] [Algebra E.F L] : IsEmpty (L →+* ℝ) :=
  ⟨fun σ ↦ E.no_real.elim (σ.comp (algebraMap E.F L))⟩

end Sub

/-- The reduced norm of `D` on the centralizer. -/
theorem nrdQ_ι (x : E.A) : nrdQ (E.ι x) = Algebra.norm ℚ (E.N x) :=
  E.with_sub x fun L _ _ _ f y hL hy ↦ by
    subst hy
    rw [← emb_apply, nrdQ_emb (E.rank_sub hL), E.N_emb f hL, Algebra.norm_norm]

theorem N_ne {x : E.A} (h : x ≠ 0) : E.N x ≠ 0 := nr_ne h
theorem ne_of_N {x : E.A} (h : E.N x ≠ 0) : x ≠ 0 := ne_of_nr h
theorem ne_of_N1 {x : E.A} (h : E.N x = 1) : x ≠ 0 := E.ne_of_N (by rw [h]; exact one_ne_zero)
@[simp] theorem N_inv (x : E.A) : E.N x⁻¹ = (E.N x)⁻¹ := nr_inv x
@[simp] theorem N_alg (c : E.F) : E.N (algebraMap E.F E.A c) = c ^ 3 := nr_algebraMap c

/-! ### `SL₁(A)` inside `G` -/

/-- `SL₁(A)` as a subgroup of `G`. -/
def SL : Subgroup Z.G where
  carrier := {g | ∃ x, E.ι x = val g ∧ E.N x = 1}
  one_mem' := ⟨1, map_one _, map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, hx1⟩ ⟨y, hy, hy1⟩
    exact ⟨x * y, by rw [map_mul, hx, hy, val_mul], by rw [map_mul, hx1, hy1, one_mul]⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hx1⟩
    exact ⟨x⁻¹, by rw [map_inv₀, hx, val_inv], by rw [N_inv, hx1, inv_one]⟩

/-- An element of norm one as an element of `G`. -/
def toG (x : E.A) (h : E.N x = 1) : Z.G := mkG (E.ι x) (by rw [nrdQ_ι, h, map_one])

@[simp] theorem val_toG (x : E.A) (h : E.N x = 1) : val (E.toG x h) = E.ι x := rfl

theorem toG_mem (x : E.A) (h : E.N x = 1) : E.toG x h ∈ E.SL := ⟨x, rfl, h⟩

theorem mem_SL {g : Z.G} : g ∈ E.SL ↔ E.ι (E.pre (val g)) = val g ∧ E.N (E.pre (val g)) = 1 :=
  ⟨fun ⟨x, hx, h⟩ ↦ by rw [← hx, pre_ι]; exact ⟨rfl, h⟩, fun h ↦ ⟨_, h⟩⟩

end Cen

end

end LatticeDecay.Ei
end
