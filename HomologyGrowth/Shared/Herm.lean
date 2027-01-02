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

public import HomologyGrowth.Shared.Shift
public import HomologyGrowth.Shared.Dual
public import HomologyGrowth.Shared.Torus
public import HomologyGrowth.Shared.Blocks

@[expose] public section

/-!
# The trace form of a hermitian space over `E`
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open NumberField HomologyGrowth
open ReductionTheory (IsI)
open scoped Matrix

namespace Shared

noncomputable section

instance (X : Sp) : CharZero X.D := charZero_of_injective_algebraMap (algebraMap X.F X.D).injective

/-- The identification of `D` with `E` and the conjugation, for a hermitian space. -/
structure Herm (X : Sp) where
  φ : X.E ≃ₐ[X.E] X.D
  τ : X.E ≃ₐ[X.F] X.E
  hτ : ∀ e, X.ι.toFun (algebraMap X.E X.D e) = algebraMap X.E X.D (τ e)
  hε : X.ε = 1
  nd : X.h.Nondeg

theorem nonempty_herm {X : Sp} (hX : X.IsA) (hiso : ¬ X.h.Aniso) : Nonempty (Herm X) := by
  obtain ⟨hE, -, hD, hmv, hε, -, hnd, hd⟩ := hX
  obtain ⟨τ, -, hall, -⟩ := exists_gal hE
  have hd1 : X.d = 1 := hd.resolve_left hiso
  exact ⟨⟨AlgEquiv.ofBijective (Algebra.ofId X.E X.D)
    (Module.Free.bijective_algebraMap_of_finrank_eq_one (by rw [hD, hd1]; rfl)), τ,
    inv_eq_gal X hmv hall, hε, hnd⟩⟩

/-- `g` as an `F`-linear automorphism. -/
def autF (X : Sp) : X.GLV →* (X.V ≃ₗ[X.F] X.V) where
  toFun g := (FormTheory.toAut g).restrictScalars X.F
  map_one' := by ext x i; simp
  map_mul' g k := by ext x i; simp [Matrix.mulVec_mulVec]

@[simp] theorem autF_apply (X : Sp) (g : X.GLV) (x : X.V) : autF X g x = X.act g x := rfl

theorem autF_smul (X : Sp) (g : X.GLV) (e : X.E) (x : X.V) : X.act g (e • x) = e • X.act g x :=
  (FormTheory.toAut g).toLinearMap.map_smul_of_tower e x

namespace Herm

variable {X : Sp} (H : Herm X)

theorem φ_apply (e : X.E) : H.φ e = algebraMap X.E X.D e := by
  rw [← H.φ.commutes]; rfl

theorem finq (H : Herm X) : FiniteDimensional ℚ X.V :=
  have : Module.Finite X.E X.D := .equiv H.φ.toLinearEquiv
  Module.Finite.trans X.E X.V

/-- The form with values in `E`. -/
def hE (x y : X.V) : X.E := H.φ.symm (X.h.h x y)

theorem φ_hE (x y : X.V) : algebraMap X.E X.D (H.hE x y) = X.h.h x y := by
  rw [← H.φ_apply, hE, AlgEquiv.apply_symm_apply]

theorem hE_eq {x y : X.V} {e : X.E} (h : X.h.h x y = algebraMap X.E X.D e) : H.hE x y = e :=
  (algebraMap X.E X.D).injective ((H.φ_hE x y).trans h)

theorem hE_add (x x' y : X.V) : H.hE (x + x') y = H.hE x y + H.hE x' y := by
  rw [hE, X.h.add_left, map_add]; rfl

theorem rmul_eq (e : X.E) (y : X.V) : rmul y (algebraMap X.E X.D e) = e • y := by
  ext i; rw [rmul, Pi.smul_apply, Algebra.smul_def, Algebra.commutes]

theorem hE_smul_r (e : X.E) (x y : X.V) : H.hE x (e • y) = H.hE x y * e :=
  H.hE_eq (by rw [← rmul_eq, X.h.smul_right, map_mul, φ_hE])

theorem hE_comm (x y : X.V) : H.hE y x = H.τ (H.hE x y) :=
  H.hE_eq (by rw [X.h.symm x y, ← H.φ_hE, H.hτ, H.hε, one_smul])

theorem hE_smul_l (e : X.E) (x y : X.V) : H.hE (e • x) y = H.τ e * H.hE x y :=
  H.hE_eq (by rw [← rmul_eq, FormTheory.form_smul_left, H.hτ, map_mul, φ_hE])

theorem int_iff (n : ℕ) (x y : X.V) :
    IsIntegral ℤ ((n : X.D) * X.h.h x y) ↔ IsIntegral ℤ ((n : X.E) * H.hE x y) := by
  rw [← H.φ_hE, ← map_natCast (algebraMap X.E X.D), ← map_mul, isIntegral_algebraMap_iff]

theorem int_iff' (x y : X.V) : IsIntegral ℤ (X.h.h x y) ↔ IsIntegral ℤ (H.hE x y) := by
  simpa using H.int_iff 1 x y

/-- The trace form. -/
def tr (x y : X.V) : ℚ := Algebra.trace ℚ X.E (H.hE x y)

theorem tr_add (x x' y : X.V) : H.tr (x + x') y = H.tr x y + H.tr x' y := by
  rw [tr, hE_add, map_add]; rfl

theorem tr_comm (x y : X.V) : H.tr x y = H.tr y x := by
  rw [tr, tr, H.hE_comm x y, eq_comm]
  exact Algebra.trace_eq_of_algEquiv (H.τ.restrictScalars ℚ) _

theorem tr_smul (a : X.F) (x y : X.V) : H.tr (a • x) y = H.tr x (a • y) := by
  rw [tr, tr, ← algebraMap_smul X.E a x, ← algebraMap_smul X.E a y, hE_smul_l, hE_smul_r,
    AlgEquiv.commutes, mul_comm]

theorem tr_nd (x : X.V) (h : ∀ y, H.tr x y = 0) : x = 0 := by
  refine H.nd x fun y => ?_
  have : H.hE x y = 0 := (traceForm_nondegenerate ℚ X.E).1 _ fun e => by
    rw [Algebra.traceForm_apply, ← hE_smul_r]; exact h _
  rw [← H.φ_hE, this, map_zero]

theorem tr_nsmul (n : ℕ) (e : X.E) (x y : X.V) :
    H.tr x (((n : X.E) * e) • y) = n * Algebra.trace ℚ X.E (H.hE x y * e) := by
  rw [tr, hE_smul_r, mul_left_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

include H in
/-- The system of lattices attached to `L`, with the translation to `NearDual`. -/
theorem exists_sys [FormTheory.Eps X] {L : X.Lat} (hL : X.IsLat L) {π : 𝓞 X.F} (hπ : π ≠ 0)
    {B : Set X.Sub} (hB : X.Blocks B ⊥) :
    ∃ (D : LSys X.F X.V) (n : ℕ), D.o = L ∧ D.π = π ∧ n ≠ 0 ∧
      (∀ A B, D.Cm A → D.Cm B → D.d (A ⊓ B) = D.d A ⊔ D.d B) ∧
      (∀ g ∈ X.h.isom, ∀ x y, D.b (X.act g x) (X.act g y) = D.b x y) ∧
      (∀ f ∈ D.op, ∀ g ∈ X.ugrp B, ∀ x, X.act g (f x) = f (X.act g x)) ∧
      ∀ A, D.Good A → X.NearDual n A ∧ X.NearSplit B n A := by
  have := H.finq
  obtain ⟨n2, hn2, hop⟩ := exists_nsmul_smul_map_mem (E := X.E) hL.2 hL.1 LinearMap.id
  obtain ⟨δ, hδ, hbd⟩ := exists_traceDual_bound (E := X.E)
  let f : 𝓞 X.E → X.V →+ X.V := fun w => DistribSMul.toAddMonoidHom X.V ((n2 : X.E) * oi w)
  have hf : ∀ w x, f w x = ((n2 : X.E) * oi w) • x := fun _ _ => rfl
  obtain ⟨n3, hn3, hop3⟩ := exists_oprj_den hB hL
  let f3 : X.Sub → X.V →+ X.V := fun W => n3 • (oprj W).toAddMonoidHom
  have hf3 : ∀ W x, f3 W x = n3 • oprj W x := fun _ _ => rfl
  obtain ⟨D, c, ho, hp, hops, hc, hN, hb, hinf⟩ := exists_lsys (mkB H.tr H.tr_add H.tr_comm)
    H.tr_comm H.tr_nd H.tr_smul hL.1 hL.2 hπ (Set.range f ∪ f3 '' B)
    (by
      rintro _ (⟨w, rfl⟩ | ⟨W, -, rfl⟩) a x
      · rw [hf, hf, smul_comm]
      · rw [hf3, hf3, LinearMap.map_smul_of_tower, smul_comm])
    (by
      rintro _ (⟨w, rfl⟩ | ⟨W, hW, rfl⟩) x hx
      · rw [hf, mul_smul, Nat.cast_smul_eq_nsmul]; exact hop w x hx
      · exact hop3 W hW x hx)
  have hb' : ∀ x y, D.b x y = c * H.tr x y := hb
  refine ⟨D, n3 * (δ * c * n2 * D.N), ho, hp, by positivity, hinf, fun g hg x y => ?_, ?_,
    fun A hA => ⟨⟨?_, ?_⟩, nearSplit_of hB fun W hW x hx => ?_⟩⟩
  · have : X.h.h (X.act g x) (X.act g y) = X.h.h x y := hg x y
    rw [hb', hb', tr, tr, hE, hE, this]
  · rintro _ hf' g hg x
    rw [hops] at hf'
    rcases hf' with ⟨w, rfl⟩ | ⟨W, hW, rfl⟩
    · exact autF_smul X g _ x
    · rw [hf3, hf3, ← autF_apply, ← autF_apply, map_nsmul, autF_apply, autF_apply,
        oprj_comm (FormTheory.nd_iff.1 (hB.2.1 W hW).1) hg.1 fun y => (hg.2 ⟨W, hW⟩ y).2]
  · intro x hx y hy
    rw [int_iff]
    have key : IsIntegral ℤ ((δ : X.E) * ((c * n2 : ℕ) * H.hE x y)) := hbd _ fun w => by
      have hw : f w y ∈ A := hA.op _ (hops ▸ .inl ⟨w, rfl⟩) y hy
      have := hA.int hx _ hw
      rw [hb', hf, tr_nsmul] at this
      rwa [mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    convert key.mul (isIntegral_natCast (R := ℤ) (B := X.E) (n3 * D.N)) using 1
    push_cast; ring
  · intro x hx
    have := hA.idx x fun y hy => by
      rw [hb']; exact IsI.nat_mul (isI_trace ((H.int_iff' x y).1 (hx y hy))) c
    rw [mul_smul, mul_smul]; exact nsmul_mem (nsmul_mem this _) _
  · have := hA.op (f3 W) (hops ▸ Or.inr ⟨W, hW, rfl⟩) x hx
    rw [mul_comm, mul_smul]; exact nsmul_mem this _

end Herm

end

end Shared
