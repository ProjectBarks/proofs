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

public import HomologyGrowth.FormTheory.Core
public import HomologyGrowth.Shared.Torus

@[expose] public section

/-!
# Quadratic tori attached to skew-adjoint endomorphisms
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField
open scoped TensorProduct

noncomputable section

/-! ### Local squares -/

section Local

variable {F : Type} [Field F] [NumberField F]

/-- `c` is a square in `F_v`. -/
def LocSq (c : F) : Place F → Prop
  | .inl v => IsSquare (algebraMap F v.Completion c)
  | .inr v => IsSquare (algebraMap F (v.adicCompletion F) c)

theorem real_algebraMap {v : InfinitePlace F} (hv : v.IsReal) (a : F) :
    InfinitePlace.Completion.ringEquivRealOfIsReal hv (algebraMap F v.Completion a) =
      InfinitePlace.embedding_of_isReal hv a := by
  simp only [InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
    AbsoluteValue.Completion.algebraMap_def,
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
  rfl

theorem locSq_real {v : InfinitePlace F} (hv : v.IsReal) {c : F}
    (hc : 0 ≤ InfinitePlace.embedding_of_isReal hv c) : LocSq c (.inl v) := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  refine ⟨e.symm (Real.sqrt (InfinitePlace.embedding_of_isReal hv c)), e.injective ?_⟩
  rw [map_mul, real_algebraMap, RingEquiv.apply_symm_apply, Real.mul_self_sqrt hc]

theorem locSq_complex {v : InfinitePlace F} (hv : ¬ v.IsReal) (c : F) : LocSq c (.inl v) := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (InfinitePlace.not_isReal_iff_isComplex.mp hv)
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (e (algebraMap F v.Completion c))
  exact ⟨e.symm r, e.injective (by rw [map_mul, RingEquiv.apply_symm_apply, hr])⟩

theorem exists_zeroDiv {L : Type} [Field L] [Algebra F L] {c : F} [Fact (¬ IsSquare c)]
    (h : IsSquare (algebraMap F L c)) :
    ∃ x : L ⊗[F] QuadraticAlgebra F c 0, x ≠ 0 ∧ ¬ IsUnit x := by
  obtain ⟨r, hr⟩ := h
  let e := QuadraticAlgebra.baseChangeEquiv (R := F) L c 0
  let x : QuadraticAlgebra L (algebraMap F L c) (algebraMap F L 0) := ⟨r, 1⟩
  refine ⟨e.symm x, fun h0 ↦ ?_, fun hu ↦ ?_⟩
  · have : x = 0 := (e.apply_symm_apply x).symm.trans ((congrArg e h0).trans (map_zero e))
    exact one_ne_zero (congrArg QuadraticAlgebra.im this)
  · have := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp (hu.map e)
    rw [e.apply_symm_apply, QuadraticAlgebra.norm_def] at this
    apply this.ne_zero
    simp only [x, hr, map_zero]; ring

theorem splits_quad {c : F} [Fact (¬ IsSquare c)] {v : Place F} (h : LocSq c v) :
    Splits (QuadraticAlgebra F c 0) v := by
  rcases v with v | v
  · exact exists_zeroDiv (L := v.Completion) h
  · exact exists_zeroDiv (L := v.adicCompletion F) h

end Local

/-! ### Adjoints -/

variable {X : Sp} [Eps X]

/-- `C` is the adjoint of `B`. -/
def Adj (B C : EndV X.D X.m) : Prop := ∀ x y, (fm X).h (B x) y = (fm X).h x (C y)

theorem f_smul_eq (c : X.F) (x : X.V) : c • x = rmul x (algebraMap X.F X.D c) := by
  ext i
  rw [Pi.smul_apply, rmul, Algebra.smul_def, Algebra.commutes]

theorem h_f_left (c : X.F) (x y : X.V) : (fm X).h (c • x) y = c • (fm X).h x y := by
  apply MulOpposite.unop_injective
  change X.h.h y (c • x) = c • X.h.h y x
  rw [f_smul_eq, X.h.smul_right, Algebra.smul_def, Algebra.commutes]

theorem h_f_right (c : X.F) (x y : X.V) : (fm X).h x (c • y) = c • (fm X).h x y := by
  apply MulOpposite.unop_injective
  change X.h.h (c • y) x = c • X.h.h y x
  rw [f_smul_eq, form_smul_left, X.ι.map_algebraMap, Algebra.smul_def]

namespace Adj

variable {B C B' C' : EndV X.D X.m}

theorem mul (h : Adj B C) (h' : Adj B' C') : Adj (B * B') (C' * C) := fun x y ↦ by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h, h']

theorem add (h : Adj B C) (h' : Adj B' C') : Adj (B + B') (C + C') := fun x y ↦ by
  rw [LinearMap.add_apply, LinearMap.add_apply, Form.add_left, Form.add_right, h, h']

theorem neg (h : Adj B C) : Adj (-B) (-C) := fun x y ↦ by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, Form.neg_left, Form.neg_right, h]

theorem sub (h : Adj B C) (h' : Adj B' C') : Adj (B - B') (C - C') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

theorem smul (c : X.F) (h : Adj B C) : Adj (c • B) (c • C) := fun x y ↦ by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h_f_left, h_f_right, h]

theorem one : Adj (1 : EndV X.D X.m) 1 := fun _ _ ↦ rfl

theorem zero : Adj (0 : EndV X.D X.m) 0 := fun _ _ ↦
  ((fm X).zero_left _).trans ((fm X).zero_right _).symm

theorem eq_zero (ha : (fm X).Aniso) (h : Adj B C) (h0 : C * B = 0) : B = 0 :=
  LinearMap.ext fun x ↦ ha _ (by
    rw [h, ← mul_apply_eq_comp, h0, LinearMap.zero_apply]; exact (fm X).zero_right _)

end Adj

theorem negmul (B C : EndV X.D X.m) : -B * C = -(B * C) := LinearMap.ext fun _ ↦ rfl
theorem mulneg (B C : EndV X.D X.m) : B * -C = -(B * C) := LinearMap.ext fun x ↦ map_neg B (C x)
theorem negsmul (c : X.F) (B : EndV X.D X.m) : (-c) • B = -(c • B) :=
  LinearMap.ext fun x ↦ neg_smul c (B x)

/-! ### The quadratic torus -/

/-- A skew-adjoint endomorphism with image in `U`, square `c` on its image, and an
invertible anticommuting endomorphism. -/
structure Skew (U : X.Sub) (c : X.F) where
  A : EndV X.D X.m
  J : EndV X.D X.m
  ne : A ≠ 0
  c_ne : c ≠ 0
  adj : Adj A (-A)
  supp : ∀ x, A x ∈ U
  cube : A * A * A = c • A
  J_unit : IsUnit J
  J_comm : J * A = -(A * J)

namespace Skew

variable {U : X.Sub} {c : X.F} (T : Skew U c)

/-- The projection onto the image. -/
def e : EndV X.D X.m := c⁻¹ • (T.A * T.A)

theorem e_mul_A : T.e * T.A = T.A := by
  rw [e, smul_mul_assoc, T.cube, smul_smul, inv_mul_cancel₀ T.c_ne, one_smul]

theorem A_mul_e : T.A * T.e = T.A := by
  rw [e, mul_smul_comm, ← mul_assoc, T.cube, smul_smul, inv_mul_cancel₀ T.c_ne, one_smul]

theorem A_mul_A : T.A * T.A = c • T.e := by
  rw [e, smul_smul, mul_inv_cancel₀ T.c_ne, one_smul]

theorem e_mul_e : T.e * T.e = T.e := by
  change c⁻¹ • (T.A * T.A) * T.e = _
  rw [smul_mul_assoc, mul_assoc, T.A_mul_e]; rfl

theorem adj_e : Adj T.e T.e := by
  have := (T.adj.mul T.adj).smul c⁻¹
  rwa [negmul, mulneg, neg_neg] at this

theorem J_e : T.J * T.e = T.e * T.J := by
  rw [e, mul_smul_comm, smul_mul_assoc, ← mul_assoc, T.J_comm, negmul, mul_assoc, T.J_comm,
    mulneg, neg_neg, mul_assoc]

/-- The action of `s + t √c`. -/
def act (s t : X.F) : EndV X.D X.m := s • T.e + t • T.A

theorem act_mul (s t s' t' : X.F) :
    T.act s t * T.act s' t' = T.act (s * s' + c * t * t') (s * t' + t * s') := by
  simp only [act, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, T.e_mul_e, T.e_mul_A,
    T.A_mul_e, T.A_mul_A, smul_smul, add_smul]
  module

theorem adj_act (s t : X.F) : Adj (T.act s t) (T.act s (-t)) := by
  have := (T.adj_e.smul s).add (T.adj.smul t)
  rw [smul_neg, ← negsmul] at this
  exact this

theorem not_isSquare (T : Skew U c) (ha : (fm X).Aniso) : ¬ IsSquare c := by
  rintro ⟨r, hr⟩
  have key : ∀ r : X.F, c = r * r → T.act r 1 = 0 := fun r hr ↦ by
    refine (T.adj_act r 1).eq_zero ha ?_
    rw [act_mul, act, show r * r + c * -1 * 1 = 0 by rw [hr]; ring,
      show r * 1 + -1 * r = 0 by ring]
    simp
  have h1 := key r hr
  have h2 := key (-r) (by rw [hr]; ring)
  have h3 : (2 : X.F) • T.A = 0 := by
    rw [act] at h1 h2
    have : (2 : X.F) • T.A = (r • T.e + (1 : X.F) • T.A) + ((-r) • T.e + (1 : X.F) • T.A) := by
      module
    rw [this, h1, h2, add_zero]
  exact T.ne ((smul_eq_zero.mp h3).resolve_left two_ne_zero)

/-- The embedding of `F(√c)`. -/
def emb [Fact (¬ IsSquare c)] : Emb X U (QuadraticAlgebra X.F c 0) where
  σ := QuadraticAlgebra.starAlgEquiv.toRingEquiv
  σ_σ z := star_star z
  ρ :=
    { toFun := fun z ↦ T.act z.re z.im
      map_add' := fun z w ↦ by
        change (z.re + w.re) • T.e + (z.im + w.im) • T.A =
          (z.re • T.e + z.im • T.A) + (w.re • T.e + w.im • T.A)
        rw [add_smul, add_smul]; abel
      map_smul' := fun k z ↦ by
        change (k * z.re) • T.e + (k * z.im) • T.A = k • (z.re • T.e + z.im • T.A)
        rw [smul_add, smul_smul, smul_smul] }
  ρ_mul z w := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, act_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, zero_mul, add_zero]
  ne h := T.ne (by
    have : T.act 1 0 = 0 := h
    rw [act, one_smul, zero_smul, add_zero] at this
    rw [← T.e_mul_A, this, zero_mul])
  adj z := by
    change Adj (T.act z.re z.im) (T.act (z.re + 0 * z.im) (-z.im))
    rw [zero_mul, add_zero]; exact T.adj_act _ _
  supp x := by
    change (T.act 1 0) x ∈ U
    rw [act, one_smul, zero_smul, add_zero, e, LinearMap.smul_apply]
    exact U.smul_of_tower_mem _ (T.supp _)
  J := T.J
  J_unit := T.J_unit
  J_comm z := by
    change T.J * T.act z.re z.im = T.act (z.re + 0 * z.im) (-z.im) * T.J
    rw [zero_mul, add_zero, act, act, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, T.J_e, T.J_comm, smul_neg, negsmul]

/-- A skew-adjoint endomorphism whose square is a local square at a place of `S` gives an
element of infinite order in `Γ_U`. -/
theorem exists_inU (T : Skew U c) (ha : X.h.Aniso) {S : Finset (FinPlace X.F)} {Γ : Subgroup X.Grp}
    (hΓ : X.Arith S Γ) {v : Place X.F} (hv : InS S v) (hc : LocSq c v) :
    ∃ g, X.InU Γ U g ∧ ¬ IsOfFinOrder g := by
  have : Fact (¬ IsSquare c) := ⟨T.not_isSquare (toForm_aniso X.h _ ha)⟩
  have h2 : finrank X.F (QuadraticAlgebra X.F c 0) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : NumberField (QuadraticAlgebra X.F c 0) := NumberField.of_module_finite X.F _
  obtain ⟨τ, -, hall, -⟩ := exists_gal h2
  let σ : QuadraticAlgebra X.F c 0 ≃ₐ[X.F] QuadraticAlgebra X.F c 0 :=
    QuadraticAlgebra.starAlgEquiv
  have hσ : σ = τ := (hall σ).resolve_left fun h ↦ by
    have : (-1 : X.F) = 1 := congrArg (fun ρ : _ ≃ₐ[X.F] _ ↦ (ρ ⟨0, 1⟩).im) h
    have : (2 : X.F) = 0 := by linear_combination -this
    exact two_ne_zero this
  subst hσ
  obtain ⟨z, s, hs, hz, hinf, ⟨k, hk⟩, ⟨l, hl⟩⟩ :=
    exists_sUnit h2 hall (fun z ↦ star_star z) S ⟨v, hv, splits_quad hc⟩
  have hsi : IsIntegral ℤ (algebraMap X.F (QuadraticAlgebra X.F c 0) (oi s)) :=
    (isIntegral_oi s).algebraMap
  have hpow : algebraMap X.F (QuadraticAlgebra X.F c 0) (oi (s ^ (k + l))) =
      algebraMap X.F _ (oi s) ^ (k + l) := by simp only [oi, map_pow]
  have hα : IsIntegral ℤ (algebraMap X.F _ (oi (s ^ (k + l))) * z) := by
    convert (hsi.pow l).mul hk using 1
    rw [hpow]; ring
  have hβ : IsIntegral ℤ (algebraMap X.F _ (oi (s ^ (k + l))) * σ z) := by
    convert (hsi.pow k).mul hl using 1
    rw [hpow]; ring
  refine T.emb.exists_inU ha hΓ (Emb.suppIn_pow hs (k + l)) (α := ⟨_, hα⟩) (β := ⟨_, hβ⟩)
    hz hinf rfl ?_
  change algebraMap X.F _ (oi (s ^ (k + l))) * σ z * z = _
  rw [mul_assoc, mul_comm (σ z), hz, mul_one]

end Skew

end

end FormTheory
