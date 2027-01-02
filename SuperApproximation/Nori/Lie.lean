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

public import SuperApproximation.Nori.Base
public import SuperApproximation.Product.Lie

/-!
# The Lie algebra of a model over a field of characteristic zero

The bracket, the retraction `pr` of `ad` given by the Killing form, and the fact that
derivations are inner.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix
open Shared (QMat QVec LieModel killing)
open Calculus.Ad (vec_eq_sum mat_eq_sum mat_ext)

noncomputable section

variable (𝔤 : LieModel) (K : Type) [Field K] [CharZero K]

/-- The adjoint representation over `K`. -/
def ad : Vec 𝔤.D K →ₗ[K] Mat 𝔤.D K := bcVM K 𝔤.ad

/-- The bracket. -/
def br : Vec 𝔤.D K →ₗ[K] Vec 𝔤.D K →ₗ[K] Vec 𝔤.D K := mulVecBilin K K ∘ₗ ad 𝔤 K

/-- The traces against the adjoint operators of the basis. -/
def ktr : Mat 𝔤.D K →ₗ[K] Vec 𝔤.D K where
  toFun Y i := (ad 𝔤 K (Pi.single i 1) * Y).trace
  map_add' Y Z := by ext; simp [mul_add]
  map_smul' r Y := by ext; simp

/-- The retraction of `ad` given by the Killing form. -/
def pr : Mat 𝔤.D K →ₗ[K] Vec 𝔤.D K := (rm K (killing 𝔤.ad)⁻¹).mulVecLin ∘ₗ ktr 𝔤 K

variable {𝔤 K}

@[simp] theorem ad_rv (x : QVec 𝔤.D) : ad 𝔤 K (rv K x) = rm K (𝔤.ad x) := bcVM_rv _ _
theorem ad_single (i : Fin 𝔤.D) : ad 𝔤 K (Pi.single i 1) = rm K (𝔤.ad (Pi.single i 1)) := by
  rw [← rv_single, ad_rv]
theorem ad_apply (x : Vec 𝔤.D K) : ad 𝔤 K x = ∑ i, x i • rm K (𝔤.ad (Pi.single i 1)) := rfl
@[simp] theorem br_apply (x y : Vec 𝔤.D K) : br 𝔤 K x y = ad 𝔤 K x *ᵥ y := rfl

theorem ad_skew (x y : Vec 𝔤.D K) : ad 𝔤 K x *ᵥ y = -(ad 𝔤 K y *ᵥ x) :=
  extV_eq₂ (f := br 𝔤 K) (g := -(br 𝔤 K).flip) (fun x y => by
    simp only [LinearMap.neg_apply, LinearMap.flip_apply, br_apply, ad_rv, rm_mulVec, ← rv_neg]
    rw [Calculus.Ad.ad_skew]) x y

@[simp] theorem ad_self (x : Vec 𝔤.D K) : ad 𝔤 K x *ᵥ x = 0 := by
  have h : (2 : K) • (ad 𝔤 K x *ᵥ x) = 0 := by
    rw [two_smul]; nth_rw 2 [ad_skew]; simp
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

theorem jacobi (x y : Vec 𝔤.D K) :
    ad 𝔤 K (ad 𝔤 K x *ᵥ y) = ad 𝔤 K x * ad 𝔤 K y - ad 𝔤 K y * ad 𝔤 K x :=
  extV_eq₂ (f := (br 𝔤 K).compr₂ (ad 𝔤 K))
    (g := ((LinearMap.mul K (Mat 𝔤.D K) - (LinearMap.mul K (Mat 𝔤.D K)).flip).compl₂ (ad 𝔤 K)) ∘ₗ
        ad 𝔤 K)
    (fun x y => by simp [𝔤.jacobi, rm_mulVec]) x y

/-! ### The Killing retraction -/

theorem ktr_apply (Y : Mat 𝔤.D K) (i : Fin 𝔤.D) :
    ktr 𝔤 K Y i = (ad 𝔤 K (Pi.single i 1) * Y).trace := rfl

theorem trace_ad (x : Vec 𝔤.D K) (Y : Mat 𝔤.D K) : (ad 𝔤 K x * Y).trace = x ⬝ᵥ ktr 𝔤 K Y := by
  conv_lhs => rw [vec_eq_sum x]
  simp [map_sum, sum_mul, trace_sum, dotProduct, ktr_apply]

theorem ktr_ad (x : Vec 𝔤.D K) : ktr 𝔤 K (ad 𝔤 K x) = rm K (killing 𝔤.ad) *ᵥ x :=
  extV_eq (f := ktr 𝔤 K ∘ₗ ad 𝔤 K) (g := (rm K (killing 𝔤.ad)).mulVecLin) (fun x => by
    ext i
    simp only [LinearMap.comp_apply, ktr_apply, ad_single, ad_rv, ← map_mul, rm_trace,
      mulVecLin_apply, rm_mulVec, rv_apply]
    congr 1
    conv_lhs => rw [vec_eq_sum x]
    simp [killing, mulVec, dotProduct, map_sum, mul_sum, trace_sum, mul_comm]) x

theorem kill_unit : IsUnit (killing 𝔤.ad).det := isUnit_iff_ne_zero.2 𝔤.kill

theorem pr_apply (Y : Mat 𝔤.D K) : pr 𝔤 K Y = rm K (killing 𝔤.ad)⁻¹ *ᵥ ktr 𝔤 K Y := rfl

@[simp] theorem pr_ad (x : Vec 𝔤.D K) : pr 𝔤 K (ad 𝔤 K x) = x := by
  rw [pr_apply, ktr_ad, mulVec_mulVec, ← map_mul, nonsing_inv_mul _ kill_unit, map_one,
    one_mulVec]

theorem ktr_ad_pr (Y : Mat 𝔤.D K) : ktr 𝔤 K (ad 𝔤 K (pr 𝔤 K Y)) = ktr 𝔤 K Y := by
  rw [ktr_ad, pr_apply, mulVec_mulVec, ← map_mul, mul_nonsing_inv _ kill_unit, map_one,
    one_mulVec]

theorem ad_inj : Function.Injective (ad 𝔤 K) := Function.LeftInverse.injective pr_ad

theorem ext_trace {x y : Vec 𝔤.D K}
    (h : ∀ z, (ad 𝔤 K z * ad 𝔤 K x).trace = (ad 𝔤 K z * ad 𝔤 K y).trace) : x = y := by
  rw [← pr_ad x, ← pr_ad y, pr_apply, pr_apply]
  exact congrArg _ (funext fun i => h _)

/-- `pr Y` is characterized by traces against `ad 𝔤`. -/
theorem pr_eq {Y : Mat 𝔤.D K} {x : Vec 𝔤.D K}
    (h : ∀ z, (ad 𝔤 K z * ad 𝔤 K x).trace = (ad 𝔤 K z * Y).trace) : pr 𝔤 K Y = x :=
  ext_trace fun z => by rw [h, trace_ad, trace_ad, ktr_ad_pr]

theorem trace_ad_pr (z : Vec 𝔤.D K) (Y : Mat 𝔤.D K) :
    (ad 𝔤 K z * ad 𝔤 K (pr 𝔤 K Y)).trace = (ad 𝔤 K z * Y).trace := by
  rw [trace_ad, trace_ad, ktr_ad_pr]

theorem pr_mul_ad (x : Vec 𝔤.D K) (Y : Mat 𝔤.D K) :
    pr 𝔤 K (ad 𝔤 K x * Y - Y * ad 𝔤 K x) = ad 𝔤 K x *ᵥ pr 𝔤 K Y := pr_eq fun z => by
  have key : ∀ Y : Mat 𝔤.D K, (ad 𝔤 K z * (ad 𝔤 K x * Y - Y * ad 𝔤 K x)).trace =
      (ad 𝔤 K (ad 𝔤 K z *ᵥ x) * Y).trace := fun Y => by
    rw [jacobi, mul_sub, sub_mul, trace_sub, trace_sub, mul_assoc, ← mul_assoc _ Y,
      trace_mul_comm _ (ad 𝔤 K x), mul_assoc]
  rw [jacobi, key, key, trace_ad_pr]

/-! ### Derivations are inner -/

/-- `Y` is a derivation. -/
def IsDer (Y : Mat 𝔤.D K) : Prop := ∀ x, ad 𝔤 K (Y *ᵥ x) = Y * ad 𝔤 K x - ad 𝔤 K x * Y

theorem isDer_ad (x : Vec 𝔤.D K) : IsDer (ad 𝔤 K x) := jacobi x

theorem IsDer.eq {Y : Mat 𝔤.D K} (h : IsDer Y) : ad 𝔤 K (pr 𝔤 K Y) = Y := by
  refine (mat_ext fun x => ?_).symm
  rw [ad_skew, ← pr_mul_ad, ← map_neg, neg_sub, ← h, pr_ad]

theorem IsDer.mem_range {Y : Mat 𝔤.D K} (h : IsDer Y) : Y ∈ LinearMap.range (ad 𝔤 K) :=
  ⟨_, h.eq⟩

theorem isDer_of_single {Y : Mat 𝔤.D K}
    (h : ∀ i, ad 𝔤 K (Y *ᵥ Pi.single i 1) =
      Y * ad 𝔤 K (Pi.single i 1) - ad 𝔤 K (Pi.single i 1) * Y) : IsDer Y := fun x => by
  rw [vec_eq_sum x]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, h, mul_sum, sum_mul, mul_smul_comm,
    smul_mul_assoc, smul_sub, sum_sub_distrib]

/-! ### Automorphisms -/

/-- `g` is an invertible endomorphism of the Lie algebra. -/
structure IsHom (g : Mat 𝔤.D K) : Prop where
  unit : IsUnit g
  hom : ∀ x, g * ad 𝔤 K x = ad 𝔤 K (g *ᵥ x) * g

theorem isHom_of_single {g : Mat 𝔤.D K} (hu : IsUnit g)
    (h : ∀ i, g * ad 𝔤 K (Pi.single i 1) = ad 𝔤 K (g *ᵥ Pi.single i 1) * g) : IsHom g :=
  ⟨hu, fun x => by
    rw [vec_eq_sum x]
    simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, h, mul_sum, sum_mul, mul_smul_comm,
      smul_mul_assoc]⟩

theorem isHom_one : IsHom (𝔤 := 𝔤) (K := K) 1 := ⟨isUnit_one, fun x => by simp⟩

namespace IsHom
variable {g h g' : Mat 𝔤.D K}

theorem mul (hg : IsHom g) (hh : IsHom h) : IsHom (g * h) :=
  ⟨hg.unit.mul hh.unit, fun x => by
    rw [mul_assoc, hh.hom, ← mul_assoc, hg.hom, mul_assoc, mulVec_mulVec]⟩

theorem pow (hg : IsHom g) (n : ℕ) : IsHom (g ^ n) := by
  induction n with
  | zero => exact isHom_one
  | succ n ih => rw [pow_succ]; exact ih.mul hg

theorem br (hg : IsHom g) (x y : Vec 𝔤.D K) : g *ᵥ (ad 𝔤 K x *ᵥ y) = ad 𝔤 K (g *ᵥ x) *ᵥ (g *ᵥ y) := by
  rw [mulVec_mulVec, mulVec_mulVec, hg.hom]

theorem inv (hg : IsHom g) (h1 : g * g' = 1) : IsHom g' := by
  have h2 : g' * g = 1 := mul_eq_one_comm.1 h1
  refine ⟨⟨⟨g', g, h2, h1⟩, rfl⟩, fun x => ?_⟩
  have := hg.hom (g' *ᵥ x)
  rw [mulVec_mulVec, h1, one_mulVec] at this
  calc g' * ad 𝔤 K x = g' * (ad 𝔤 K x * g) * g' := by rw [mul_assoc _ _ g', mul_assoc _ g, h1]; simp
    _ = ad 𝔤 K (g' *ᵥ x) * g' := by rw [← this, ← mul_assoc, h2, one_mul]

theorem conj (hg : IsHom g) (h1 : g * g' = 1) (x : Vec 𝔤.D K) :
    g * ad 𝔤 K x * g' = ad 𝔤 K (g *ᵥ x) := by rw [hg.hom, mul_assoc, h1, mul_one]

theorem pr_conj (hg : IsHom g) (h1 : g * g' = 1) (Y : Mat 𝔤.D K) :
    pr 𝔤 K (g * Y * g') = g *ᵥ pr 𝔤 K Y := pr_eq fun z => by
  have h2 : g' * g = 1 := mul_eq_one_comm.1 h1
  have key : ∀ Y : Mat 𝔤.D K, (ad 𝔤 K z * (g * Y * g')).trace =
      (ad 𝔤 K (g' *ᵥ z) * Y).trace := fun Y => by
    rw [← (hg.inv h1).conj h2, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc]
  rw [← hg.conj h1, key, key, trace_ad_pr]

end IsHom

end

end StrongApprox
