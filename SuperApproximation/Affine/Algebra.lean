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

public import SuperApproximation.Adjoint.Algebra

/-!
# Algebra of the affine model: Casimir element and fixed decompositions
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix
open Calculus.Ad (exists_comb mat_ext ad_skew exists_decomp vec_eq_sum)

set_option linter.unusedSectionVars false

noncomputable section

/-- The standard basis vector. -/
abbrev eb {D : ℕ} (i : Fin D) : QVec D := Pi.single i 1

theorem intV_eb {D : ℕ} (i : Fin D) : IntV (eb i) := fun j => by
  rw [eb, Pi.single_apply]; split_ifs <;> rfl

theorem lin_expand {D : ℕ} {W : Type*} [AddCommGroup W] [Module ℚ W] (f : QVec D →ₗ[ℚ] W)
    (x : QVec D) : f x = ∑ i, x i • f (eb i) := by
  conv_lhs => rw [vec_eq_sum x]
  simp [map_sum]

theorem mulVec_eb {D : ℕ} (A : QMat D) (i k : Fin D) : (A *ᵥ eb i) k = A k i := by simp

section Cas
variable (𝔤 : LieModel)

/-- The Killing form of `x` and `y`. -/
theorem kill_apply (x y : QVec 𝔤.D) : x ⬝ᵥ killing 𝔤.ad *ᵥ y = (𝔤.ad x * 𝔤.ad y).trace := by
  rw [lin_expand 𝔤.ad x, lin_expand 𝔤.ad y]
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, dotProduct,
    mulVec, killing, of_apply, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem kill_inv_ad (z : QVec 𝔤.D) :
    (𝔤.ad z)ᵀ * killing 𝔤.ad + killing 𝔤.ad * 𝔤.ad z = 0 := by
  ext i j
  have h1 : ((𝔤.ad z)ᵀ * killing 𝔤.ad) i j = (𝔤.ad z *ᵥ eb i) ⬝ᵥ killing 𝔤.ad *ᵥ eb j := by
    rw [mulVec_single_one, mulVec_single_one]; rfl
  have h2 : (killing 𝔤.ad * 𝔤.ad z) i j = eb i ⬝ᵥ killing 𝔤.ad *ᵥ (𝔤.ad z *ᵥ eb j) := by
    rw [single_one_dotProduct, mulVec_single_one]; rfl
  rw [Matrix.add_apply, h1, h2, kill_apply, kill_apply, 𝔤.jacobi, 𝔤.jacobi]
  simp only [sub_mul, mul_sub, trace_sub, Matrix.zero_apply, mul_assoc]
  rw [trace_mul_comm (𝔤.ad z)]; simp only [mul_assoc]; ring

/-- The inverse Killing matrix. -/
def kinv : QMat 𝔤.D := (killing 𝔤.ad)⁻¹

theorem ad_kinv (z : QVec 𝔤.D) : 𝔤.ad z * kinv 𝔤 + kinv 𝔤 * (𝔤.ad z)ᵀ = 0 := by
  have hu : IsUnit (killing 𝔤.ad).det := isUnit_iff_ne_zero.2 𝔤.kill
  have := congrArg (fun A => kinv 𝔤 * A * kinv 𝔤) (kill_inv_ad 𝔤 z)
  simp only [mul_add, add_mul, mul_zero, zero_mul, kinv, mul_assoc] at this
  rw [mul_nonsing_inv _ hu, mul_one, nonsing_inv_mul_cancel_left _ _ hu, add_comm] at this
  exact this

/-- The dual basis. -/
def yb (i : Fin 𝔤.D) : QVec 𝔤.D := ∑ j, kinv 𝔤 i j • eb j

variable {𝔤} {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- The Casimir tensor contracted with a bilinear map. -/
def casB (B : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] W) : W := ∑ i, B (eb i) (yb 𝔤 i)

theorem casB_eq (B : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] W) :
    casB B = ∑ i, ∑ j, kinv 𝔤 i j • B (eb i) (eb j) := by
  simp [casB, yb, map_sum]

theorem bil_expand_left (B : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] W) (x y : QVec 𝔤.D) :
    B x y = ∑ i, x i • B (eb i) y := by
  rw [lin_expand B x]; simp

/-- Invariance of the Casimir tensor. -/
theorem casB_inv (B : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] W) (z : QVec 𝔤.D) :
    ∑ i, B (𝔤.ad z *ᵥ eb i) (yb 𝔤 i) + ∑ i, B (eb i) (𝔤.ad z *ᵥ yb 𝔤 i) = 0 := by
  have h1 : ∑ i, B (𝔤.ad z *ᵥ eb i) (yb 𝔤 i) =
      ∑ k, ∑ j, (𝔤.ad z * kinv 𝔤) k j • B (eb k) (eb j) := by
    have : ∀ i, B (𝔤.ad z *ᵥ eb i) (yb 𝔤 i) =
        ∑ k, ∑ j, (𝔤.ad z k i * kinv 𝔤 i j) • B (eb k) (eb j) := fun i => by
      rw [bil_expand_left]
      simp [yb, map_sum, smul_sum, mul_smul]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, sum_smul]
  have h2 : ∑ i, B (eb i) (𝔤.ad z *ᵥ yb 𝔤 i) =
      ∑ k, ∑ j, (kinv 𝔤 * (𝔤.ad z)ᵀ) k j • B (eb k) (eb j) := by
    refine sum_congr rfl fun i _ => ?_
    rw [lin_expand (B (eb i))]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    rw [Matrix.mul_apply]
    simp [yb, mulVec_sum, mulVec_smul, Finset.sum_apply]
  rw [h1, h2, ← sum_add_distrib]
  refine sum_eq_zero fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  rw [← add_smul, ← Matrix.add_apply, ad_kinv, Matrix.zero_apply, zero_smul]

end Cas

/-- The product of the operators `f (t i)`. -/
def wprod {D n R : ℕ} (f : QVec D →ₗ[ℚ] QMat n) (t : Fin R → QVec D) : QMat n :=
  (List.ofFn fun i => f (t i)).prod

theorem wprod_mem {D n R : ℕ} (f : QVec D →ₗ[ℚ] QMat n) (h1 : (1 : QMat n) ∈ envF f)
    (t : Fin R → QVec D) : wprod f t ∈ envF f := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simpa [wprod] using h1
  · exact Submodule.subset_span ⟨R, hR, t, rfl⟩

/-- Flattening matrices. -/
def flat (n : ℕ) : QMat n ≃ₗ[ℚ] (Fin n × Fin n → ℚ) where
  toFun x ij := x ij.1 ij.2
  invFun x := Matrix.of fun i j => x (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- A finite family of words spanning `envF f`, with a right inverse. -/
theorem exists_words {D n : ℕ} (f : QVec D →ₗ[ℚ] QMat n)
    (hf : ∃ R : ℕ, 1 ≤ R ∧ (1 : QMat n) ∈ envF f ∧ envF f ≤ Submodule.span ℚ (fWords f R)) :
    ∃ (R J : ℕ) (t : Fin J → Fin R → QVec D) (ρ : Fin J → QMat n →ₗ[ℚ] QVec D),
      ∀ y ∈ envF f, ∑ j, f (ρ j y) * wprod f (t j) = y := by
  obtain ⟨R, hR, -, hsp⟩ := hf
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  let C := coord ((envF f).map (flat n).toLinearMap)
  have hb : ∀ k : Fin C.n, (flat n).symm (C.emb (eb k)) ∈ envF f := fun k => by
    obtain ⟨y, hy, e⟩ := C.emb_mem (eb k)
    rw [← e]; exact hy
  choose J c v hv hs using fun k => exists_comb (hsp (hb k))
  choose x hx using hv
  let e := (Fintype.equivFin (Σ k, Fin (J k))).symm
  refine ⟨R, _, fun j l => x (e j).1 (e j).2 l.succ, fun j =>
    ((c (e j).1 (e j).2) • (LinearMap.proj (e j).1 ∘ₗ C.co ∘ₗ (flat n).toLinearMap)).smulRight
      (x (e j).1 (e j).2 0), fun y hy => ?_⟩
  rw [e.sum_comp fun a : Σ k, Fin (J k) => f (((c a.1 a.2) •
    (LinearMap.proj a.1 ∘ₗ C.co ∘ₗ (flat n).toLinearMap)).smulRight (x a.1 a.2 0) y) *
      wprod f fun l => x a.1 a.2 l.succ, Fintype.sum_sigma]
  have hy' : y = ∑ k, C.co (flat n y) k • (flat n).symm (C.emb (eb k)) := by
    have h0 : C.emb (C.co (flat n y)) = flat n y := C.emb_co _ ⟨y, hy, rfl⟩
    have := congrArg (flat n).symm (h0.symm.trans (C.emb_eq_sum (C.co (flat n y))))
    simpa using this
  conv_rhs => rw [hy']
  refine sum_congr rfl fun k _ => ?_
  rw [← hs k, smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [hx, List.ofFn_succ, List.prod_cons]
  simp [wprod, mul_smul, mul_comm (c k l)]

/-- The inverse of an invertible element of `envF f` lies in `envF f`. -/
theorem inv_mem_envF {D n : ℕ} {f : QVec D →ₗ[ℚ] QMat n} (h1 : (1 : QMat n) ∈ envF f)
    {y : QMat n} (hy : y ∈ envF f) (hd : y.det ≠ 0) : y⁻¹ ∈ envF f := by
  have hu : IsUnit y.det := isUnit_iff_ne_zero.2 hd
  let L : envF f →ₗ[ℚ] envF f :=
    (LinearMap.mulLeft ℚ y).restrict fun z hz => mul_mem_envF hy hz
  have hinj : Function.Injective L := fun a b h => Subtype.ext (by
    have h' : y * a = y * b := congrArg Subtype.val h
    have := congrArg (y⁻¹ * ·) h'
    simpa [← mul_assoc, nonsing_inv_mul _ hu] using this)
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨1, h1⟩
  have : y * z = 1 := congrArg Subtype.val hz
  rw [inv_eq_right_inv this]; exact z.2

/-- The bilinear map `(x, y) ↦ f x * f y`. -/
def fmul {D n : ℕ} (f : QVec D →ₗ[ℚ] QMat n) : QVec D →ₗ[ℚ] QVec D →ₗ[ℚ] QMat n :=
  (LinearMap.mul ℚ (QMat n)).compl₁₂ f f

theorem casB_fmul (𝔤 : LieModel) {n : ℕ} (f : QVec 𝔤.D →ₗ[ℚ] QMat n) :
    casB (fmul f) = casimir 𝔤 f := casB_eq _

theorem casimir_mem (𝔤 : LieModel) {n : ℕ} (f : QVec 𝔤.D →ₗ[ℚ] QMat n) :
    casimir 𝔤 f ∈ envF f :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (mul_mem_envF (mem_envF _) (mem_envF _))

/-- The contraction identity for the Casimir element. -/
theorem cas_contract (𝔤 : LieModel) {n : ℕ} (f : QVec 𝔤.D →ₗ[ℚ] QMat n)
    (hf : ∀ x y, f (𝔤.ad x *ᵥ y) = f x * f y - f y * f x) (Δ : QVec 𝔤.D →ₗ[ℚ] QVec n)
    (z : QVec 𝔤.D) :
    casimir 𝔤 f *ᵥ Δ z - f z *ᵥ ∑ i, f (eb i) *ᵥ Δ (yb 𝔤 i) =
      ∑ i, f (eb i) *ᵥ (Δ (𝔤.ad z *ᵥ yb 𝔤 i) - f z *ᵥ Δ (yb 𝔤 i) + f (yb 𝔤 i) *ᵥ Δ z) := by
  let B : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] QVec n :=
    LinearMap.mk₂ ℚ (fun x y => f x *ᵥ Δ y) (fun _ _ _ => by simp [add_mulVec])
      (fun _ _ _ => by simp [smul_mulVec]) (fun _ _ _ => by simp [mulVec_add])
      (fun _ _ _ => by simp [mulVec_smul])
  have h := casB_inv B z
  change ∑ i, f (𝔤.ad z *ᵥ eb i) *ᵥ Δ (yb 𝔤 i) + ∑ i, f (eb i) *ᵥ Δ (𝔤.ad z *ᵥ yb 𝔤 i) = 0 at h
  have hc : casimir 𝔤 f *ᵥ Δ z = ∑ i, f (eb i) *ᵥ f (yb 𝔤 i) *ᵥ Δ z := by
    rw [← casB_fmul, casB, sum_mulVec]; simp [fmul]
  simp only [hf, sub_mulVec, ← mulVec_mulVec, sum_sub_distrib] at h
  simp only [hc, mulVec_add, mulVec_sub, mulVec_sum, sum_add_distrib, sum_sub_distrib]
  rw [eq_neg_of_add_eq_zero_right h]; abel

end

end Shared
