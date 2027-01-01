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
public import DegreeSixKernel.LatticeDecay.Rl.Cpt
public import DegreeSixKernel.LatticeDecay.Hq.Stab
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The involution over `ℝ` and cocompactness of `Γ_Z` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Rl

open KernelCore LatticeDecay.Ord LatticeDecay.Sh LatticeDecay.Hq DegreeSixKernel TensorProduct TauCeti
open scoped Quaternion

noncomputable section
/-! ### Normalizing the identification -/

/-- Two square roots of `-1` in `M₃(ℍ)` are conjugate. -/
theorem exists_conj_I {A B : MH} (hA : A * A = -1) (hB : B * B = -1) :
    ∃ u : MHˣ, (u : MH) * A = B * u := by
  let f := Complex.liftAux A hA
  let g := Complex.liftAux B hB
  have : FiniteDimensional ℝ MHᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv ℝ)
  have : IsSimpleRing MHᵐᵒᵖ := inferInstance
  have hrank : Module.finrank ℝ (Bimodule f) = Module.finrank ℝ (Bimodule g) :=
    ((Bimodule.of f).symm.trans (Bimodule.of g)).finrank_eq
  obtain ⟨φ⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := ℂ ⊗[ℝ] MHᵐᵒᵖ) ℝ hrank
  obtain ⟨v, huv⟩ := Bimodule.exists_symm_apply_one_mul_eq_one φ.toLinearMap (φ.surjective _)
  have : IsArtinianRing MH := IsArtinianRing.of_finite ℝ MH
  refine ⟨Units.mkOfMulEqOne _ v huv, ?_⟩
  have := Bimodule.symm_apply_one_mul_eq_mul_symm_apply_one φ.toLinearMap Complex.I
  simpa [f, g] using this

/-- Conjugation by a unit. -/
def conjE (u : MHˣ) : MH ≃ₐ[ℝ] MH where
  toFun x := u * x * ↑u⁻¹
  invFun x := ↑u⁻¹ * x * u
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by
    change (u : MH) * algebraMap ℝ MH r * ↑u⁻¹ = _
    rw [← Algebra.commutes, Units.mul_inv_cancel_right]

variable {Z : Setup} (I : Invol Z)

/-- `√|r|`. -/
def kap : ℝ := √(-(I.r : ℝ))

theorem kap_pos : 0 < kap I := Real.sqrt_pos.2 (by exact_mod_cast neg_pos.2 I.neg)

theorem kap_sq : kap I * kap I = -(I.r : ℝ) :=
  Real.mul_self_sqrt (by exact_mod_cast (neg_pos.2 I.neg).le)

theorem toR_s_sq (E : RM Z) : toR E I.s * toR E I.s = (I.r : ℝ) • (1 : MH) := by
  rw [← map_mul, I.sq, map_intCast, Int.cast_smul_eq_zsmul, zsmul_one]

/-- An identification carrying `s` to `√|r| i`. -/
theorem exists_RM : ∃ E : RM Z, toR E I.s = kap I • sM := by
  let E : RM Z := Z.quat.some
  have hk := (kap_pos I).ne'
  have hA : ((kap I)⁻¹ • toR E I.s) * ((kap I)⁻¹ • toR E I.s) = -1 := by
    rw [smul_mul_smul_comm, toR_s_sq, smul_smul, ← neg_neg (I.r : ℝ), ← kap_sq]
    rw [show (kap I)⁻¹ * (kap I)⁻¹ * -(kap I * kap I) = -1 by field_simp, neg_one_smul]
  obtain ⟨u, hu⟩ := exists_conj_I hA sM_sq
  refine ⟨E.trans (conjE u), ?_⟩
  change (u : MH) * toR E I.s * ↑u⁻¹ = _
  rw [mul_smul_comm, inv_smul_eq_iff₀ hk] at hu
  rw [hu, smul_mul_assoc, Units.mul_inv_cancel_right]

theorem r_ne : (I.r : ℚ) ≠ 0 := by exact_mod_cast I.neg.ne

theorem s_ne : I.s ≠ 0 := fun h ↦ r_ne I (by
  have := I.sq
  rw [h, mul_zero] at this
  exact (algebraMap ℚ Z.D).injective (by rw [map_intCast, ← this, map_zero]))

theorem s_sq : I.s * I.s = (I.r : ℚ) • (1 : Z.D) := by
  rw [I.sq, Int.cast_smul_eq_zsmul, zsmul_one]

theorem s_inv : I.s⁻¹ = (I.r : ℚ)⁻¹ • I.s :=
  inv_eq_of_mul_eq_one_right (by rw [mul_smul_comm, s_sq, smul_smul, inv_mul_cancel₀ (r_ne I),
    one_smul])

/-- `x ↦ s x s`. -/
def sxs : Z.D →ₗ[ℚ] Z.D := LinearMap.mulLeftRight ℚ (I.s, I.s)

theorem sxs_apply (x : Z.D) : sxs I x = I.s * x * I.s := rfl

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

theorem exists_anti : ∃ J : Z.D, J ≠ 0 ∧ J * I.s = -(I.s * J) := by
  by_contra! H
  have hc : I.s ∈ Subalgebra.center ℚ Z.D := Subalgebra.mem_center_iff.2 fun x ↦ by
    have h0 : fMinus I x = 0 := by_contra fun h ↦ H _ h (anti_fMinus I x)
    have := (comm_fPlus I x).eq
    rw [fMinus_apply, sub_eq_zero] at h0
    rw [fPlus_apply, ← h0, ← two_smul ℚ, smul_smul, smul_mul_assoc, mul_smul_comm] at this
    exact smul_right_injective _ (mul_ne_zero two_ne_zero (r_ne I)) this
  obtain ⟨q, hq⟩ := (Algebra.IsCentral.mem_center_iff ℚ).1 hc
  have : q * q = I.r := (algebraMap ℚ Z.D).injective (by rw [map_mul, ← hq, I.sq, map_intCast])
  have hr : (I.r : ℚ) < 0 := by exact_mod_cast I.neg
  linarith [mul_self_nonneg q]

/-- `Γ_Z`, the centralizer of `s` in `Γ`. -/
def gz : Subgroup Z.Gamma where
  carrier := {g | Commute (Z.elt g) I.s}
  mul_mem' ha hb := Commute.mul_left ha hb
  one_mem' := Commute.one_left _
  inv_mem' {g} h := by
    change Commute (Z.elt g⁻¹) I.s
    rw [elt_inv]; exact Commute.inv_left₀ h

variable {I} {E : RM Z}

theorem comm_iff (hE : toR E I.s = kap I • sM) (x : Z.D) :
    Commute x I.s ↔ toR E x * sM = sM * toR E x := by
  rw [Commute, SemiconjBy, ← (toR_inj E).eq_iff, map_mul, map_mul, hE, mul_smul_comm,
    smul_mul_assoc, (smul_right_injective MH (kap_pos I).ne').eq_iff]

theorem toSL_mem_cenS (hE : toR E I.s = kap I • sM) (g : Z.Gamma) :
    toSL E g ∈ cenS ↔ g ∈ gz I := (comm_iff hE _).symm

/-- The extension of `x ↦ a • (x * p) + b • (s x q)` commutes with left multiplication by
elements centralizing `s`. -/
theorem extR_comm (hE : toR E I.s = kap I • sM) {g : SLH} (hg : g ∈ cenS)
    (f : Z.D →ₗ[ℚ] Z.D) (a b : ℚ) (p q : Z.D)
    (hf : ∀ x, f x = a • (x * p) + b • (I.s * x * q)) (A : MH) :
    extR E f (mt g * A) = mt g * extR E f A := by
  let F : MH →ₗ[ℝ] MH := (a : ℝ) • LinearMap.mulRight ℝ (toR E p) +
    (b : ℝ) • LinearMap.mulLeftRight ℝ (toR E I.s, toR E q)
  have hF : ∀ A, extR E f A = F A := extR_ext E fun x ↦ by
    rw [extR_toR, hf]
    simp only [F, map_add, map_mul, map_rat_smul, Rat.cast_smul_eq_qsmul]; rfl
  have hs : Commute (mt g) (toR E I.s) := by rw [hE]; exact Commute.smul_right hg _
  rw [hF, hF]
  change (a : ℝ) • (mt g * A * toR E p) + (b : ℝ) • (toR E I.s * (mt g * A) * toR E q) =
    mt g * ((a : ℝ) • (A * toR E p) + (b : ℝ) • (toR E I.s * A * toR E q))
  rw [mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← hs.eq]
  simp only [mul_assoc]

/-- `Γ_Z` is cocompact in the centralizer of `i`. -/
theorem exists_cov (hE : toR E I.s = kap I • sM) :
    ∃ C : ℝ, ∀ g ∈ cenS, ∃ γ ∈ gz I, toSL E γ * g ∈ ball C := by
  obtain ⟨J, hJ, hJa⟩ := exists_anti I
  let f₂ : Z.D →ₗ[ℚ] Z.D := LinearMap.mulRight ℚ J ∘ₗ fMinus I
  have hf₂ : ∀ x, f₂ x = fMinus I x * J := fun _ ↦ rfl
  obtain ⟨m₁, g₁, hm₁, hg₁, d₁⟩ := exists_int_map (fPlus I)
  obtain ⟨m₂, g₂, hm₂, hg₂, d₂⟩ := exists_int_map f₂
  have c₂ : ∀ x, Commute (f₂ x) I.s := fun x ↦ by
    change _ = _
    rw [hf₂, mul_assoc, hJa, mul_neg, ← mul_assoc, anti_fMinus, neg_mul, neg_neg, mul_assoc]
  obtain ⟨B, hB⟩ := exists_short_two (E := E) (fun x ↦ Commute x I.s) g₁ g₂
    (fun x ↦ by rw [hg₁]; exact (comm_fPlus I x).smul_left _)
    (fun x ↦ by rw [hg₂]; exact (c₂ x).smul_left _)
    (fun x h1 h2 ↦ by
      rw [hg₁, smul_eq_zero, or_iff_right hm₁, fPlus_apply] at h1
      rw [hg₂, smul_eq_zero, or_iff_right hm₂, hf₂, mul_eq_zero, or_iff_left hJ, fMinus_apply] at h2
      have : (2 * (I.r : ℚ)) • x = 0 := by
        rw [mul_smul, two_smul]
        convert congrArg₂ (· + ·) h1 h2 using 1 <;> abel
      exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero (r_ne I))) d₁ d₂
  exact exists_cobounded (fun x ↦ Commute x I.s) (fun x y hx hy ↦ hx.mul_left hy.inv_left₀)
    cenS B fun g hg ↦ hB g⁻¹
      (extR_comm hE (cenS_inv hg) g₁ (m₁ * I.r) m₁ 1 I.s fun x ↦ by
        rw [hg₁, fPlus_apply, smul_add, smul_smul, mul_one])
      (extR_comm hE (cenS_inv hg) g₂ (m₂ * I.r) (-m₂) J (I.s * J) fun x ↦ by
        rw [hg₂, hf₂, fMinus_apply, sub_mul, smul_sub, smul_mul_assoc, smul_smul, neg_smul,
          sub_eq_add_neg, mul_assoc])

end

end LatticeDecay.Rl
end
