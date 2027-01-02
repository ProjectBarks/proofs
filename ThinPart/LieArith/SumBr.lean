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

public import ThinPart.Library
import all ThinPart.Library
import all TauCeti.Algebra.Lie.SemiDirect.Basic
import all TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import all TauCeti.CategoryTheory.Exact.Equivalence
import all TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Discrete
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RepresentationTheory.Induction.Conjugate
import all TauCeti.Topology.Algebra.Group.Profinite.Generation
public import ThinPart.LieArith.Rational
public import ThinPart.GapTheory.ExpGen

@[expose] public section

set_option linter.all false

/-!
# The direct sum of two real Lie algebras
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Matrix ThinPart Filter Topology
open NormedSpace (exp)

noncomputable section

variable {n n' : ℕ}

/-- Splitting `ℝ^(n+n')` into two blocks. -/
def spl (n n' : ℕ) : Vec (n + n') ℝ ≃ₗ[ℝ] Vec n ℝ × Vec n' ℝ :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv (m := n) (n := n'))).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n') ℝ ℝ)

/-- The projection to the first block. -/
def fstB (n n' : ℕ) : Vec (n + n') ℝ →ₗ[ℝ] Vec n ℝ :=
  LinearMap.fst ℝ _ _ ∘ₗ (spl n n').toLinearMap

theorem fstB_apply (v : Vec (n + n') ℝ) : fstB n n' v = (spl n n' v).1 := rfl

theorem fstB_surj : Function.Surjective (fstB n n') := fun x =>
  ⟨(spl n n').symm (x, 0), by simp [fstB_apply]⟩

/-- Block diagonal matrices. -/
def bdg (n n' : ℕ) : Mat n ℝ × Mat n' ℝ →+* Mat (n + n') ℝ :=
  ((toLinAlgEquiv' (R := ℝ) (n := Fin (n + n'))).symm.toRingEquiv.toRingHom).comp
    (((spl n n').symm.conjAlgEquiv ℝ).toRingEquiv.toRingHom.comp
      ((LinearMap.prodMapRingHom ℝ (Vec n ℝ) (Vec n' ℝ)).comp
        ((toLinAlgEquiv' (R := ℝ) (n := Fin n)).toRingEquiv.toRingHom.prodMap
          (toLinAlgEquiv' (R := ℝ) (n := Fin n')).toRingEquiv.toRingHom)))

theorem spl_bdg (A : Mat n ℝ) (B : Mat n' ℝ) (v : Vec (n + n') ℝ) :
    spl n n' (bdg n n' (A, B) *ᵥ v) = (A *ᵥ (spl n n' v).1, B *ᵥ (spl n n' v).2) := by
  change spl n n' (toLin' (LinearMap.toMatrix' _) v) = _
  rw [toLin'_toMatrix']
  exact (spl n n').apply_symm_apply _

theorem mat_ext_spl {A B : Mat (n + n') ℝ}
    (h : ∀ v, spl n n' (A *ᵥ v) = spl n n' (B *ᵥ v)) : A = B :=
  toLin'.injective (LinearMap.ext fun v => (spl n n').injective (h v))

/-- The direct sum bracket. -/
def sumBrL (c : Bracket n ℝ) (c' : Bracket n' ℝ) :
    Vec (n + n') ℝ →ₗ[ℝ] Vec (n + n') ℝ →ₗ[ℝ] Vec (n + n') ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (spl n n').symm
      (br c (spl n n' x).1 (spl n n' y).1, br c' (spl n n' x).2 (spl n n' y).2))
    (fun x x' y => by simp only [map_add, Prod.fst_add, Prod.snd_add, br_add_left]; rw [← map_add]; rfl)
    (fun r x y => by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, br_smul_left]; rw [← map_smul]; rfl)
    (fun x y y' => by simp only [map_add, Prod.fst_add, Prod.snd_add, br_add_right]; rw [← map_add]; rfl)
    (fun r x y => by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, br_smul_right]; rw [← map_smul]; rfl)

/-- The direct sum of two brackets. -/
def sumBr (c : Bracket n ℝ) (c' : Bracket n' ℝ) : Bracket (n + n') ℝ :=
  GapTheory.ofBil fun x y => sumBrL c c' x y

variable {c : Bracket n ℝ} {c' : Bracket n' ℝ}

theorem spl_br (x y : Vec (n + n') ℝ) : spl n n' (br (sumBr c c') x y) =
    (br c (spl n n' x).1 (spl n n' y).1, br c' (spl n n' x).2 (spl n n' y).2) := by
  rw [sumBr, GapTheory.br_ofBil (sumBrL c c')]
  exact (spl n n').apply_symm_apply _

theorem ad_sumBr (x : Vec (n + n') ℝ) :
    ad (sumBr c c') x = bdg n n' (ad c (spl n n' x).1, ad c' (spl n n' x).2) :=
  mat_ext_spl fun y => by rw [ad_mulVec, spl_br, spl_bdg, ad_mulVec, ad_mulVec]

theorem trace_bdg (A : Mat n ℝ) (B : Mat n' ℝ) : (bdg n n' (A, B)).trace = A.trace + B.trace := by
  rw [← trace_toLin'_eq, ← trace_toLin'_eq, ← trace_toLin'_eq, ← LinearMap.trace_prodMap']
  change LinearMap.trace ℝ _ (toLin' (LinearMap.toMatrix' _)) = _
  rw [toLin'_toMatrix']
  exact LinearMap.trace_conj' _ (spl n n').symm

theorem killing_sumBr (x y : Vec (n + n') ℝ) : killing (sumBr c c') x y =
    killing c (spl n n' x).1 (spl n n' y).1 + killing c' (spl n n' x).2 (spl n n' y).2 := by
  rw [killing, ad_sumBr, ad_sumBr, ← map_mul, Prod.mk_mul_mk, trace_bdg]; rfl

theorem isUnit_det_killingMat {m : ℕ} {d : Bracket m ℝ}
    (h : ∀ x, (∀ y, killing d x y = 0) → x = 0) : IsUnit (killingMat d).det := by
  rw [← isUnit_iff_isUnit_det, ← vecMul_injective_iff_isUnit]
  change Function.Injective (killingMat d).vecMulLinear
  refine (injective_iff_map_eq_zero _).2 fun x hx => h x fun y => ?_
  change x ᵥ* killingMat d = 0 at hx
  rw [killing_eq, dotProduct_mulVec, hx, zero_dotProduct]

theorem isSemisimple_sumBr (hc : IsSemisimple c) (hc' : IsSemisimple c') :
    IsSemisimple (sumBr c c') where
  alt x := (spl n n').injective (by rw [spl_br, hc.alt, hc'.alt, map_zero]; rfl)
  jacobi x y z := (spl n n').injective (by
    simp only [spl_br, map_add, Prod.mk_add_mk, hc.jacobi _ (spl n n' y).1,
      hc'.jacobi _ (spl n n' y).2])
  nondeg := isUnit_det_killingMat fun x hx => (spl n n').injective (by
    rw [map_zero]
    refine Prod.ext (eq_zero_of_killing hc fun y => ?_) (eq_zero_of_killing hc' fun y => ?_)
    · have := hx ((spl n n').symm (y, 0))
      rw [killing_sumBr, LinearEquiv.apply_symm_apply, ← kilL_apply c', map_zero, add_zero] at this
      exact this
    · have := hx ((spl n n').symm (0, y))
      rw [killing_sumBr, LinearEquiv.apply_symm_apply, ← kilL_apply c, map_zero, zero_add] at this
      exact this)

theorem preserves_bdg {A : Mat n ℝ} {B : Mat n' ℝ} (hA : PreservesBracket c A)
    (hB : PreservesBracket c' B) : PreservesBracket (sumBr c c') (bdg n n' (A, B)) :=
  fun x y => (spl n n').injective (by simp only [spl_bdg, spl_br, hA _ _, hB _ _])

/-- `X` lies over `A` along the projection to the first block. -/
def Over (X : Mat (n + n') ℝ) (A : Mat n ℝ) : Prop := ∀ v, fstB n n' (X *ᵥ v) = A *ᵥ fstB n n' v

theorem over_bdg (A : Mat n ℝ) (B : Mat n' ℝ) : Over (bdg n n' (A, B)) A := fun v => by
  rw [fstB_apply, fstB_apply, spl_bdg]

theorem Over.mul {X Y : Mat (n + n') ℝ} {A B : Mat n ℝ} (h : Over X A) (h' : Over Y B) :
    Over (X * Y) (A * B) := fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, h, h']

theorem Over.unique {X : Mat (n + n') ℝ} {A B : Mat n ℝ} (h : Over X A) (h' : Over X B) :
    A = B := toLin'.injective (LinearMap.ext fun x => by
  obtain ⟨v, rfl⟩ := fstB_surj (n' := n') x
  exact (h v).symm.trans (h' v))

theorem Over.inv {X : GL (Fin (n + n')) ℝ} {A : GL (Fin n) ℝ}
    (h : Over (X : Mat (n + n') ℝ) (A : Mat n ℝ)) :
    Over ((X⁻¹ : GL (Fin (n + n')) ℝ) : Mat (n + n') ℝ) ((A⁻¹ : GL (Fin n) ℝ) : Mat n ℝ) :=
  fun v => by
    have := h (((X⁻¹ : GL (Fin (n + n')) ℝ) : Mat (n + n') ℝ) *ᵥ v)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    rw [this, mulVec_mulVec, Units.inv_mul, one_mulVec]

theorem Over.mexp {X : Mat (n + n') ℝ} {A : Mat n ℝ} (h : Over X A) :
    Over (exp X) (exp A) := fun v => by
  have hp : ∀ k : ℕ, Over (X ^ k) (A ^ k) := fun k => by
    induction k with
    | zero => intro w; simp
    | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h
  have h1' := (GapTheory.hasSum_mexp X).map (fstB n n' ∘ₗ GapTheory.evAt v)
    (fstB n n' ∘ₗ GapTheory.evAt v).continuous_of_finiteDimensional
  have h2 := (GapTheory.hasSum_mexp A).map (GapTheory.evAt (fstB n n' v))
    (GapTheory.evAt (fstB n n' v)).continuous_of_finiteDimensional
  refine h1'.unique ?_
  convert h2 using 1
  swap; · rfl
  funext k
  simp only [Function.comp_apply, LinearMap.comp_apply, GapTheory.evAt_apply, smul_mulVec,
    map_smul, hp k v]

end

end LieArith
