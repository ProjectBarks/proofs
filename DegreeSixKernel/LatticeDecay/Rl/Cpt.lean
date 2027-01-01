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
public import DegreeSixKernel.LatticeDecay.Rl.Base
public import DegreeSixKernel.LatticeDecay.Hq.Model
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # `Γ` and `Γ_Z` as cocompact lattices -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Rl

open KernelCore LatticeDecay.Ord LatticeDecay.Sh LatticeDecay.Hq DegreeSixKernel TensorProduct
open scoped Quaternion

noncomputable section
/-- Columns of a quaternionic matrix. -/
def colsH : MH ≃ₗ[ℝ] (Fin 3 → Fin 3 → ℍ) where
  toFun A j i := A i j
  invFun c := Matrix.of fun i j ↦ c j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem det_lmul_H (A : MH) : LinearMap.det (Algebra.lmul ℝ MH A) = rdet A ^ 3 := by
  rw [det_eq_of_conj colsH (g := LinearMap.pi fun j ↦ act A ∘ₗ LinearMap.proj j) fun _ ↦ rfl,
    LinearMap.det_pi]
  simp [rdet]

/-- An identification `ℝ ⊗ D ≅ M₃(ℍ)`. -/
abbrev RM (Z : Setup) : Type := ℝ ⊗[ℚ] Z.D ≃ₐ[ℝ] MH

/-- Lattice coordinates. -/
abbrev VR (Z : Setup) := Jx Z → ℝ

variable {Z : Setup} (E : RM Z)

/-- The embedding into quaternionic matrices. -/
def toR : Z.D →ₐ[ℚ] MH := (E.toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight

theorem toR_apply (x : Z.D) : toR E x = E (1 ⊗ₜ x) := rfl

theorem toR_inj : Function.Injective (toR E) := (toR E).toRingHom.injective

theorem rdet_toR (x : Z.D) : rdet (toR E x) ^ 3 = (nrdQ x : ℝ) ^ 6 := by
  rw [← det_lmul_H, toR_apply, det_lmul_algEquiv, ← Algebra.baseChange_lmul,
    LinearMap.det_baseChange, det_lmul, Z.six]
  simp

/-- The real extension of a rational linear map. -/
def extR (f : Z.D →ₗ[ℚ] Z.D) : MH →ₗ[ℝ] MH :=
  E.toLinearMap ∘ₗ f.baseChange ℝ ∘ₗ E.symm.toLinearMap

theorem extR_toR (f : Z.D →ₗ[ℚ] Z.D) (x : Z.D) : extR E f (toR E x) = toR E (f x) := by
  simp [extR, toR_apply]

/-- Real linear maps agreeing on `D` agree. -/
theorem extR_ext {f g : MH →ₗ[ℝ] MH} (h : ∀ x, f (toR E x) = g (toR E x)) (A : MH) :
    f A = g A := by
  have : f ∘ₗ E.toLinearMap = g ∘ₗ E.toLinearMap :=
    ((zb Z).baseChange ℝ).ext fun i ↦ by simpa [toR_apply] using h (zb Z i)
  simpa using LinearMap.congr_fun this (E.symm A)

/-- Lattice coordinates on quaternionic matrices. -/
def cR : MH ≃ₗ[ℝ] VR Z := E.toLinearEquiv.symm.trans ((zb Z).baseChange ℝ).equivFun

variable {E}

theorem cR_toR (x : Z.D) (i : Jx Z) : cR E (toR E x) i = (zb Z).repr x i := by
  simp [cR, toR_apply]

theorem cR_lat (w : Jx Z → ℤ) : cR E (toR E (lat Z w)) = castV w := by
  ext i; rw [cR_toR, repr_lat]; simp [castV]

theorem cont_cR : Continuous (cR E) := (cR E).toLinearMap.continuous_of_finiteDimensional

theorem cont_cR' : Continuous (cR E).symm :=
  (cR E).symm.toLinearMap.continuous_of_finiteDimensional

theorem bd_cR {W : Type} [NormedAddCommGroup W] (f : MH → W) (hf : Continuous f) (C : ℝ) :
    ∃ C', ∀ A, ‖cR E A‖ ≤ C → ‖f A‖ ≤ C' := by
  obtain ⟨C', h⟩ := (isCompact_closedBall (0 : VR Z) C).exists_bound_of_continuousOn
    (hf.comp (cont_cR' (E := E))).continuousOn
  exact ⟨C', fun A hA ↦ by simpa using h (cR E A) (mem_closedBall_zero_iff.2 hA)⟩

theorem bd_cR' (f : MH → MH) (hf : Continuous f) (C : ℝ) :
    ∃ C', ∀ A, ‖cR E A‖ ≤ C → ‖cR E (f A)‖ ≤ C' := bd_cR (fun A ↦ cR E (f A)) (cont_cR.comp hf) C

theorem rdet_one {x : Z.D} (h : nrdQ x = 1) : rdet (toR E x) = 1 :=
  (Odd.pow_inj (by decide : Odd 3)).1 (by rw [rdet_toR, h]; simp)

variable (E) in
/-- `Γ → SL₃(ℍ)`. -/
def toSL : Z.Gamma →* SLH :=
  (((Units.map (toR E).toMonoidHom).comp (DegreeSixKernel.G Z.φ).subtype).comp
    (arith Z.φ Z.maxO.1 ∅).subtype).codRestrict slH fun g ↦ mem_slH.2 (rdet_one (nrdQ_val g.1))

theorem mt_toSL (g : Z.Gamma) : mt (toSL E g) = toR E (Z.elt g) := rfl

theorem finite_ball (r : ℝ) : {γ : Z.Gamma | toSL E γ ∈ ball r}.Finite := by
  obtain ⟨C, hC⟩ := (isCompact_ball (G := SLH) r).exists_bound_of_continuousOn
    (f := fun g : SLH ↦ cR E (mt g)) (cont_cR.comp cont_mt).continuousOn
  refine Set.Finite.of_finite_image (f := Z.elt) (((finite_castV_le C).image (lat Z)).subset ?_)
    elt_inj.injOn
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨w, hw⟩ := exists_lat (elt_mem g)
  refine ⟨w, ?_, hw⟩
  have := hC _ hg
  rwa [mt_toSL, ← hw, cR_lat] at this

variable (E) in
/-- Left multiplication in lattice coordinates. -/
def lm : SLH →* (VR Z →ₗ[ℝ] VR Z) where
  toFun g := (cR E).toLinearMap ∘ₗ LinearMap.mulLeft ℝ (mt g) ∘ₗ (cR E).symm.toLinearMap
  map_one' := LinearMap.ext fun v ↦ by simp
  map_mul' g h := LinearMap.ext fun v ↦ by simp [mul_assoc]

theorem exists_short_lat (g : SLH) :
    ∃ y ∈ Z.O, y ≠ 0 ∧ ‖cR E (mt g * toR E y)‖ ≤ 2 := by
  have := nonempty_jx Z
  obtain ⟨w, hw, h⟩ := exists_short (lm E g) (hom_eq_one (LinearMap.det.comp (lm E)) g)
  refine ⟨lat Z w, lat_mem w, fun e ↦ hw (lat_inj (e.trans (map_zero _).symm)), ?_⟩
  simpa [lm, ← cR_lat (E := E)] using h

/-- A multiple of a linear map preserving the order. -/
theorem exists_int_map (f : Z.D →ₗ[ℚ] Z.D) : ∃ (m : ℚ) (f' : Z.D →ₗ[ℚ] Z.D), m ≠ 0 ∧
    (∀ x, f' x = m • f x) ∧ ∀ x ∈ Z.O, f' x ∈ Z.O := by
  obtain ⟨m, hm, h⟩ := exists_den_map f
  exact ⟨m, (m : ℚ) • f, by exact_mod_cast hm, fun x ↦ rfl, fun x hx ↦ by
    simpa [Nat.cast_smul_eq_nsmul] using h x hx⟩

/-- A short vector in the range of two linear maps. -/
theorem exists_short_two (P : Z.D → Prop) (f₁ f₂ : Z.D →ₗ[ℚ] Z.D)
    (h₁ : ∀ x, P (f₁ x)) (h₂ : ∀ x, P (f₂ x)) (h0 : ∀ x, f₁ x = 0 → f₂ x = 0 → x = 0)
    (d₁ : ∀ x ∈ Z.O, f₁ x ∈ Z.O) (d₂ : ∀ x ∈ Z.O, f₂ x ∈ Z.O) :
    ∃ B : ℝ, ∀ g : SLH, (∀ A, extR E f₁ (mt g * A) = mt g * extR E f₁ A) →
      (∀ A, extR E f₂ (mt g * A) = mt g * extR E f₂ A) →
      ∃ y ∈ Z.O, y ≠ 0 ∧ P y ∧ ‖cR E (mt g * toR E y)‖ ≤ B := by
  obtain ⟨B₁, b₁⟩ := bd_cR' (E := E) (extR E f₁) (extR E f₁).continuous_of_finiteDimensional 2
  obtain ⟨B₂, b₂⟩ := bd_cR' (E := E) (extR E f₂) (extR E f₂).continuous_of_finiteDimensional 2
  refine ⟨max B₁ B₂, fun g c₁ c₂ ↦ ?_⟩
  obtain ⟨y, hy, hy0, hs⟩ := exists_short_lat (E := E) g
  by_cases e : f₁ y = 0
  · refine ⟨_, d₂ y hy, fun e' ↦ hy0 (h0 y e e'), h₂ y, ?_⟩
    have := b₂ _ hs
    rw [c₂, extR_toR] at this
    exact this.trans (le_max_right _ _)
  · refine ⟨_, d₁ y hy, e, h₁ y, ?_⟩
    have := b₁ _ hs
    rw [c₁, extR_toR] at this
    exact this.trans (le_max_left _ _)

/-- Coboundedness for the elements of `Γ` in a multiplicatively closed set `P`. -/
theorem exists_cobounded (P : Z.D → Prop) (hP : ∀ x y, P x → P y → P (x * y⁻¹))
    (S : Set SLH) (B : ℝ)
    (hS : ∀ g ∈ S, ∃ y ∈ Z.O, y ≠ 0 ∧ P y ∧ ‖cR E (mt g⁻¹ * toR E y)‖ ≤ B) :
    ∃ C : ℝ, ∀ g ∈ S, ∃ γ : Z.Gamma, P (Z.elt γ) ∧ toSL E γ * g ∈ ball C := by
  obtain ⟨B', hB⟩ := bd_cR (E := E) rdet cont_rdet B
  obtain ⟨C, hC⟩ := exists_nat_ge (B' + 1)
  obtain ⟨R, hR, hR0, h⟩ := exists_orbits P C
  have := hR.fintype
  choose b hb using fun r : R ↦ bd_cR (E := E) (fun A : MH ↦ ent (A * toR E r.1⁻¹ - 1))
    (cont_ent ((continuous_id.matrix_mul continuous_const).sub continuous_const)) B
  obtain ⟨B₁, hB₁⟩ := Finite.exists_le b
  obtain ⟨B₂, hB₂⟩ := exists_ball_inv (G := SLH) B₁
  refine ⟨B₂, fun g hg ↦ ?_⟩
  obtain ⟨y, hy, hy0, hyP, hs⟩ := hS g hg
  have hn : |nrdQ y| ≤ C := by
    have h3 := hB _ hs
    rw [map_mul, rdet_mt, one_mul, Real.norm_eq_abs] at h3
    have h4 : ((|nrdQ y| : ℚ) : ℝ) ^ 6 = |rdet (toR E y)| ^ 3 := by
      rw [← abs_pow, rdet_toR E, Rat.cast_abs, ← abs_pow]
    have h5 : ((|nrdQ y| : ℚ) : ℝ) ≤ C := by
      by_contra! hlt
      have hC1 : (1 : ℝ) ≤ C := by linarith [abs_nonneg (rdet (toR E y))]
      have a1 : |rdet (toR E y)| ^ 3 ≤ (C : ℝ) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (by linarith) 3
      have a2 : (C : ℝ) ^ 3 ≤ (C : ℝ) ^ 6 := pow_le_pow_right₀ hC1 (by norm_num)
      have a3 : (C : ℝ) ^ 6 < ((|nrdQ y| : ℚ) : ℝ) ^ 6 :=
        pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      linarith
    exact_mod_cast h5
  obtain ⟨r, hr, γ, hγ⟩ := h y hy hy0 hyP hn
  have eγ : Z.elt γ = y * r⁻¹ := by rw [← hγ, mul_inv_cancel_right₀ (hR0 r hr).1]
  refine ⟨γ⁻¹, ?_, ?_⟩
  · rw [elt_inv, eγ, mul_inv_rev, inv_inv]; exact hP _ _ (hR0 r hr).2 hyP
  · have h1 : sz (g⁻¹ * toSL E γ) ≤ B₁ := by
      have := (hb ⟨r, hr⟩ _ hs).trans (hB₁ _)
      rwa [mul_assoc, ← map_mul, ← eγ] at this
    have := hB₂ _ h1
    rwa [mul_inv_rev, inv_inv, ← map_inv] at this

/-- `Γ` as a cocompact lattice in `SL₃(ℍ)`. -/
theorem exists_Lat (E : RM Z) : ∃ Λ : Lat SLH Z.Gamma, Λ.ι = toSL E := by
  obtain ⟨C, hC⟩ := exists_cobounded (E := E) (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    Set.univ 2 fun g _ ↦ (exists_short_lat g⁻¹).imp fun y h ↦ ⟨h.1, h.2.1, trivial, h.2.2⟩
  exact ⟨⟨toSL E, finite_ball, C, fun g ↦ (hC g trivial).imp fun γ h ↦ h.2⟩, rfl⟩

end

end LatticeDecay.Rl
end
