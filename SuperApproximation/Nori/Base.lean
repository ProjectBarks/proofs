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

public import SuperApproximation.Nori.Ultraproduct
public import SuperApproximation.Adjoint.Algebra

/-!
# Extension of scalars from `ℚ` to a field of characteristic zero
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix
open Shared (QMat QVec)
open Calculus.Ad (vec_eq_sum mat_eq_sum mat_ext)

noncomputable section

variable (K : Type) [Field K] [CharZero K] {D : ℕ}

/-- A rational matrix read over `K`. -/
def rm : QMat D →+* Mat D K := (Rat.castHom K).mapMatrix

/-- A rational vector read over `K`. -/
def rv (x : QVec D) : Vec D K := fun i => x i

variable {K}

@[simp] theorem rm_apply (x : QMat D) (i j : Fin D) : rm K x i j = x i j := rfl
@[simp] theorem rv_apply (x : QVec D) (i : Fin D) : rv K x i = x i := rfl
@[simp] theorem rv_add (x y : QVec D) : rv K (x + y) = rv K x + rv K y := by ext; simp
@[simp] theorem rv_sub (x y : QVec D) : rv K (x - y) = rv K x - rv K y := by ext; simp
@[simp] theorem rv_neg (x : QVec D) : rv K (-x) = -rv K x := by ext; simp
@[simp] theorem rv_zero : rv K (0 : QVec D) = 0 := by ext; simp
theorem rv_smul (r : ℚ) (x : QVec D) : rv K (r • x) = (r : K) • rv K x := by ext; simp
theorem rm_smul (r : ℚ) (x : QMat D) : rm K (r • x) = (r : K) • rm K x := by ext; simp
theorem rv_sum {ι : Type*} (s : Finset ι) (f : ι → QVec D) :
    rv K (∑ i ∈ s, f i) = ∑ i ∈ s, rv K (f i) := by ext; simp [Finset.sum_apply]
theorem rm_mulVec (x : QMat D) (v : QVec D) : rm K x *ᵥ rv K v = rv K (x *ᵥ v) := by
  ext i; simp [mulVec, dotProduct]
@[simp] theorem rv_single (i : Fin D) : rv K (Pi.single i 1 : QVec D) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]
theorem rm_single (i j : Fin D) : rm K (single i j 1 : QMat D) = single i j 1 := by
  ext a b; simp only [rm_apply, single_apply]; split_ifs <;> simp
theorem rm_trace (x : QMat D) : (rm K x).trace = x.trace := by simp [Matrix.trace]
theorem rm_inj : Function.Injective (rm K (D := D)) := fun x y h => by
  ext i j; exact Rat.cast_injective (α := K) (congrFun (congrFun h i) j)

section Ext
variable {W : Type*} [AddCommGroup W] [Module K W]

variable (K) in
/-- The linear map with prescribed values on the standard basis. -/
def extV (f : QVec D → W) : Vec D K →ₗ[K] W :=
  Fintype.linearCombination K fun i => f (Pi.single i 1)

theorem extV_apply (f : QVec D → W) (x : Vec D K) :
    extV K f x = ∑ i, x i • f (Pi.single i 1) := rfl

variable (K) in
/-- The linear map with prescribed values on the matrix units. -/
def extM (f : QMat D → W) : Mat D K →ₗ[K] W where
  toFun x := ∑ i, ∑ j, x i j • f (single i j 1)
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' r x := by simp [smul_sum, mul_smul]

theorem extM_apply (f : QMat D → W) (x : Mat D K) :
    extM K f x = ∑ i, ∑ j, x i j • f (single i j 1) := rfl


end Ext

variable (K D) in
/-- `rv` as an additive map. -/
def rvH : QVec D →+ Vec D K := ⟨⟨rv K, rv_zero⟩, rv_add⟩

variable (K) in
/-- Base change of maps between vectors and matrices. -/
def bcVM (f : QVec D →ₗ[ℚ] QMat D) : Vec D K →ₗ[K] Mat D K := extV K fun y => rm K (f y)
variable (K) in
def bcMV (f : QMat D →ₗ[ℚ] QVec D) : Mat D K →ₗ[K] Vec D K := extM K fun y => rv K (f y)
variable (K) in
def bcMM (f : QMat D →ₗ[ℚ] QMat D) : Mat D K →ₗ[K] Mat D K := extM K fun y => rm K (f y)

@[simp] theorem bcVM_rv (f : QVec D →ₗ[ℚ] QMat D) (x : QVec D) : bcVM K f (rv K x) = rm K (f x) := by
  conv_rhs => rw [vec_eq_sum x]
  simp [bcVM, extV_apply, map_sum, rm_smul]
@[simp] theorem bcMV_rm (f : QMat D →ₗ[ℚ] QVec D) (x : QMat D) : bcMV K f (rm K x) = rv K (f x) := by
  conv_rhs => rw [mat_eq_sum x]
  simp only [bcMV, extM_apply, map_sum, map_smul, rv_sum, rv_smul, rm_apply]
@[simp] theorem bcMM_rm (f : QMat D →ₗ[ℚ] QMat D) (x : QMat D) : bcMM K f (rm K x) = rm K (f x) := by
  conv_rhs => rw [mat_eq_sum x]
  simp only [bcMM, extM_apply, map_sum, map_smul, rm_smul, rm_apply]

section Ind
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- A submodule containing all rational vectors is everything. -/
theorem mem_of_rv {S : Submodule K (Vec D K)} (h : ∀ x, rv K x ∈ S) (x : Vec D K) : x ∈ S := by
  rw [vec_eq_sum x]
  exact S.sum_mem fun i _ => S.smul_mem _ (rv_single (K := K) i ▸ h _)

theorem mem_of_rm {S : Submodule K (Mat D K)} (h : ∀ x, rm K x ∈ S) (x : Mat D K) : x ∈ S := by
  rw [mat_eq_sum x]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (rm_single (K := K) i j ▸ h _)

theorem extV_eq {f g : Vec D K →ₗ[K] W} (h : ∀ x, f (rv K x) = g (rv K x)) (x : Vec D K) :
    f x = g x := mem_of_rv (S := LinearMap.eqLocus f g) h x

theorem extM_eq {f g : Mat D K →ₗ[K] W} (h : ∀ x, f (rm K x) = g (rm K x)) (x : Mat D K) :
    f x = g x := mem_of_rm (S := LinearMap.eqLocus f g) h x

theorem extV_eq₂ {f g : Vec D K →ₗ[K] Vec D K →ₗ[K] W}
    (h : ∀ x y, f (rv K x) (rv K y) = g (rv K x) (rv K y)) (x y : Vec D K) : f x y = g x y :=
  extV_eq (f := f.flip y) (g := g.flip y) (fun x => extV_eq (h x) y) x

end Ind

variable (K) in
/-- The `K`-span of a set of rational matrices. -/
def spanK (S : Set (QMat D)) : Submodule K (Mat D K) := Submodule.span K (rm K '' S)

theorem rm_mem_spanK {S : Set (QMat D)} {x : QMat D} (hx : x ∈ S) : rm K x ∈ spanK K S :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem rm_mem_spanK' {S : Set (QMat D)} {x : QMat D} (hx : x ∈ Submodule.span ℚ S) :
    rm K x ∈ spanK K S := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact rm_mem_spanK hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [rm_smul]; exact Submodule.smul_mem _ _ hx

theorem spanK_le {S : Set (QMat D)} {T : Submodule K (Mat D K)}
    (h : ∀ x ∈ S, rm K x ∈ T) : spanK K S ≤ T :=
  Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- Bilinear maps send spans into a subspace. -/
theorem bilin_mem_span {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (B : U →ₗ[R] V →ₗ[R] W)
    {S : Set U} {T : Set V} {Q : Submodule R W} (h : ∀ x ∈ S, ∀ y ∈ T, B x y ∈ Q)
    {x : U} {y : V} (hx : x ∈ Submodule.span R S) (hy : y ∈ Submodule.span R T) :
    B x y ∈ Q := by
  have h1 : ∀ x ∈ S, y ∈ (Q.comap (B x)) := fun x hx =>
    (Submodule.span_le.2 fun y hy => h x hx y hy : Submodule.span R T ≤ Q.comap (B x)) hy
  exact (Submodule.span_le.2 fun x hx => h1 x hx :
    Submodule.span R S ≤ Q.comap (B.flip y)) hx

/-- The centralizer of a set of matrices as a subspace. -/
def cent (S : Set (Mat D K)) : Submodule K (Mat D K) where
  carrier := {y | ∀ z ∈ S, y * z = z * y}
  add_mem' ha hb z hz := by rw [add_mul, mul_add, ha z hz, hb z hz]
  zero_mem' z _ := by simp
  smul_mem' r x hx z hz := by rw [smul_mul_assoc, mul_smul_comm, hx z hz]

theorem comm_of_span {S : Set (Mat D K)} {y z : Mat D K} (h : ∀ z ∈ S, y * z = z * y)
    (hz : z ∈ Submodule.span K S) : y * z = z * y :=
  ((Submodule.span_le.2 fun z hz _ (e : _ = y) => e ▸ (h z hz).symm : _ ≤ cent {y}) hz y rfl).symm

end

end StrongApprox
