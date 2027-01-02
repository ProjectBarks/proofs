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

public import SuperApproximation.Escape.Local
public import SuperApproximation.Setup.Cmp
public import SuperApproximation.AffineBuild.Flag
public import SuperApproximation.AffineBuild.Interface

@[expose] public section

set_option linter.all false

open Shared Finset Matrix
open Calculus.Ad (mat_ext)
open Expansion.Alg
open ModelSetup (wsp envE algE wpr)
open ModelSetup.PO
open ModelSetup.AB (VecIn)

namespace SumProduct.AA

noncomputable section

/-!
# Representations of a `LieModel` without invariants

For a matrix representation `f` of `𝔤` with no nonzero invariant vector we prove the fields
`cas`, `gen_f` and `trace` of `AffModel`.
-/

variable {𝔤 : LieModel} {n : ℕ} {f : QVec 𝔤.D →ₗ[ℚ] QMat n}

/-- A matrix representation as a representation by endomorphisms. -/
def fE {D : ℕ} (f : QVec D →ₗ[ℚ] QMat n) : QVec D →ₗ[ℚ] Module.End ℚ (QVec n) :=
  Matrix.toLinAlgEquiv'.toLinearMap ∘ₗ f

@[simp] theorem fE_apply {D : ℕ} (f : QVec D →ₗ[ℚ] QMat n) (x : QVec D) (w : QVec n) :
    fE f x w = f x *ᵥ w := rfl

theorem fE_eq {D : ℕ} (f : QVec D →ₗ[ℚ] QMat n) (x : QVec D) :
    fE f x = Matrix.toLinAlgEquiv' (f x) := rfl

theorem isRep_fE (hf : IsRep 𝔤 f) : IsRep 𝔤 (fE f) := fun x y => by
  rw [fE_eq, fE_eq, fE_eq, hf x y, map_sub, map_mul, map_mul]

theorem casimir_eq : casimir 𝔤 f = casE f := (casB_fmul 𝔤 f).symm

theorem toLin_casimir : Matrix.toLinAlgEquiv' (casimir 𝔤 f) = casE (fE f) := by
  rw [casimir_eq]; simp only [casE, map_sum, map_mul, fE_eq]

theorem casE_fE (w : QVec n) : casE (fE f) w = casimir 𝔤 f *ᵥ w := by
  rw [← toLin_casimir]; rfl

/-- No nonzero vector is killed by `f`. -/
def NoInv {D : ℕ} (f : QVec D →ₗ[ℚ] QMat n) : Prop := ∀ w, (∀ x, f x *ᵥ w = 0) → w = 0

/-- The images of the operators `f x` span. -/
def Gen {D : ℕ} (f : QVec D →ₗ[ℚ] QMat n) : Prop :=
  ∀ W : Submodule ℚ (QVec n), (∀ x w, f x *ᵥ w ∈ W) → W = ⊤

theorem noInv_of_gen (hf : IsRep 𝔤 f) (hg : Gen f) : NoInv f := fun w hw => by
  obtain ⟨R, -, -, hR, hi, -⟩ := exists_split (isRep_fE hf) stab_top
  refine hi w (hg R (fun x w => hR x w trivial) ▸ trivial) ?_
  rw [casE_app]; exact sum_eq_zero fun i _ => by rw [fE_apply, fE_apply, hw, mulVec_zero]

theorem gen_of_noInv (hf : IsRep 𝔤 f) (h0 : NoInv f) : Gen f := fun W hW => by
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 (casE_inj (isRep_fE hf) h0) w
  rw [casE_app]; exact W.sum_mem fun i _ => hW _ _

theorem cas_det_ne (hf : IsRep 𝔤 f) (h0 : NoInv f) : (casimir 𝔤 f).det ≠ 0 := fun h => by
  obtain ⟨w, hw, e⟩ := exists_mulVec_eq_zero_iff.2 h
  exact hw (casE_inj (isRep_fE hf) h0 (by rw [casE_fE, e, map_zero]))

theorem isUnit_cas (hf : IsRep 𝔤 f) (h0 : NoInv f) : IsUnit (casimir 𝔤 f).det :=
  isUnit_iff_ne_zero.2 (cas_det_ne hf h0)

theorem cas_comm (hf : IsRep 𝔤 f) (x : QVec 𝔤.D) : f x * casimir 𝔤 f = casimir 𝔤 f * f x := by
  rw [casimir_eq]; exact casE_comm hf x

theorem cas_inv_comm (hf : IsRep 𝔤 f) (h0 : NoInv f) (x : QVec 𝔤.D) (w : QVec n) :
    (casimir 𝔤 f)⁻¹ *ᵥ f x *ᵥ w = f x *ᵥ (casimir 𝔤 f)⁻¹ *ᵥ w := by
  have hu := isUnit_cas hf h0
  have : (casimir 𝔤 f)⁻¹ * f x = f x * (casimir 𝔤 f)⁻¹ := by
    calc (casimir 𝔤 f)⁻¹ * f x
        = (casimir 𝔤 f)⁻¹ * (f x * casimir 𝔤 f) * (casimir 𝔤 f)⁻¹ := by
          rw [mul_assoc _ _ (casimir 𝔤 f)⁻¹, mul_assoc (f x), mul_nonsing_inv _ hu, mul_one]
      _ = _ := by rw [cas_comm hf, ← mul_assoc, nonsing_inv_mul _ hu, one_mul]
  rw [mulVec_mulVec, mulVec_mulVec, this]

theorem cas_inv_cancel (hf : IsRep 𝔤 f) (h0 : NoInv f) (w : QVec n) :
    (casimir 𝔤 f)⁻¹ *ᵥ casimir 𝔤 f *ᵥ w = w := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_cas hf h0), one_mulVec]

/-- The explicit solution of a `1`-cocycle. -/
theorem coc1_eq (hf : IsRep 𝔤 f) (h0 : NoInv f) {Δ : QVec 𝔤.D →ₗ[ℚ] QVec n}
    (hΔ : ∀ x y, Δ (bk x y) = f x *ᵥ Δ y - f y *ᵥ Δ x) (z : QVec 𝔤.D) :
    Δ z = f z *ᵥ (casimir 𝔤 f)⁻¹ *ᵥ ∑ i, f (eb i) *ᵥ Δ (yb 𝔤 i) := by
  rw [← cas_inv_comm hf h0, ← cas_inv_cancel hf h0 (Δ z), ← casE_fE, casE_coc1 (isRep_fE hf) hΔ]
  rfl

/-! ### The enveloping algebra -/

section Env
variable {D : ℕ} {f : QVec D →ₗ[ℚ] QMat n}

theorem wpr_fE {R : ℕ} (t : Fin R → QVec D) :
    wpr (fE f) t = Matrix.toLinAlgEquiv' (wprod f t) := by
  rw [wpr, wprod, map_list_prod, List.map_ofFn]; rfl

/-- The preimage of a space of endomorphisms. -/
def pre (W : Submodule ℚ (Module.End ℚ (QVec n))) : Submodule ℚ (QMat n) :=
  W.comap Matrix.toLinAlgEquiv'.toLinearMap

theorem mem_pre {W : Submodule ℚ (Module.End ℚ (QVec n))} {y : QMat n} :
    y ∈ pre W ↔ Matrix.toLinAlgEquiv' y ∈ W := Iff.rfl

theorem wsp_le_map (R : ℕ) :
    wsp (fE f) R ≤ (Submodule.span ℚ (fWords f R)).map Matrix.toLinAlgEquiv'.toLinearMap :=
  Submodule.span_le.2 (by
    rintro _ ⟨t, rfl⟩; exact ⟨wprod f t, Submodule.subset_span ⟨t, rfl⟩, (wpr_fE t).symm⟩)

theorem le_of_wsp_le {R : ℕ} {W : Submodule ℚ (QMat n)}
    (h : wsp (fE f) R ≤ W.map Matrix.toLinAlgEquiv'.toLinearMap) : pre (wsp (fE f) R) ≤ W := by
  intro y hy
  obtain ⟨z, hz, e⟩ := h hy
  rwa [← Matrix.toLinAlgEquiv'.injective e]

theorem fWords_le (R : ℕ) : Submodule.span ℚ (fWords f R) ≤ pre (wsp (fE f) R) :=
  Submodule.span_le.2 (by
    rintro _ ⟨t, rfl⟩
    change Matrix.toLinAlgEquiv' (wprod f t) ∈ wsp (fE f) R
    rw [← wpr_fE]; exact ModelSetup.wpr_mem t)

theorem envF_le : envF f ≤ pre (envE (fE f)) :=
  Submodule.span_le.2 (by
    rintro _ ⟨R, hR, hy⟩
    exact ModelSetup.wsp_le_envE hR (fWords_le R (Submodule.subset_span hy)))

theorem pre_envE_le : pre (envE (fE f)) ≤ envF f := by
  have : envE (fE f) ≤ (envF f).map Matrix.toLinAlgEquiv'.toLinearMap :=
    iSup_le fun R => (wsp_le_map _).trans (Submodule.map_mono
      (Submodule.span_mono fun y hy => ⟨R + 1, by omega, hy⟩))
  intro y hy
  obtain ⟨z, hz, e⟩ := this hy
  rwa [← Matrix.toLinAlgEquiv'.injective e]

end Env

theorem gen_f_of (hf : IsRep 𝔤 f) (h0 : NoInv f) :
    ∃ R : ℕ, 1 ≤ R ∧ (1 : QMat n) ∈ envF f ∧ envF f ≤ Submodule.span ℚ (fWords f R) := by
  obtain ⟨R, hR, h⟩ := ModelSetup.exists_wsp_eq (mem_wsp_two (isRep_fE hf))
  refine ⟨R, by omega, pre_envE_le ?_, envF_le.trans ((Submodule.comap_mono h).trans
    (le_of_wsp_le (wsp_le_map R)))⟩
  rw [mem_pre, map_one]; exact ModelSetup.one_mem_envE (complRed (isRep_fE hf)) h0

theorem trace_of (hf : IsRep 𝔤 f) (h0 : NoInv f) :
    ∀ y ∈ envF f, (∀ z ∈ envF f, (y * z).trace = 0) → y = 0 := fun y hy h => by
  obtain ⟨R, -, h1, -⟩ := gen_f_of hf h0
  refine Matrix.toLinAlgEquiv'.injective ((trace_nondeg (isRep_fE hf)
    (ModelSetup.envE_le_algE (envF_le hy)) fun z hz => ?_).trans (map_zero _).symm)
  obtain ⟨z, rfl⟩ := Matrix.toLinAlgEquiv'.surjective z
  obtain ⟨c, hc⟩ := ModelSetup.exists_sub_mem_envE hz
  have hz' : z ∈ envF f := by
    have : z - c • 1 ∈ envF f := pre_envE_le (by rw [mem_pre]; simpa using hc)
    simpa using add_mem this (Submodule.smul_mem _ c h1)
  rw [← h z hz', ← Matrix.trace_toLin'_eq, Matrix.toLin'_mul]; rfl
 

end

end SumProduct.AA
