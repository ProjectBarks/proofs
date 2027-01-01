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
public import DegreeSixKernel.LatticeDecay.Rl.Fld
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Placing an element over a cubic in the double coset of the model -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Rl

open KernelCore LatticeDecay.Ord LatticeDecay.Sh LatticeDecay.Hq DegreeSixKernel NumberField Module
open scoped Quaternion

noncomputable section
variable {Z : Setup} {I : Invol Z} {E : RM Z}

theorem toR_smul (q : ℚ) (x : Z.D) : toR E (q • x) = (q : ℝ) • toR E x := by
  rw [map_rat_smul, Rat.cast_smul_eq_qsmul]

theorem elt_ne (g : Z.Gamma) : Z.elt g ≠ 0 := ((g : Z.G) : Z.Dˣ).ne_zero

theorem toR_conj (hE : toR E I.s = kap I • sM) (x : Z.D) :
    toR E (I.s * x * I.s⁻¹) = cM (toR E x) := by
  have : toR E I.s * toR E x = cM (toR E x) * toR E I.s := by
    rw [hE, smul_mul_assoc, mul_smul_comm, sM_mul]
  rw [map_mul, map_mul, this, mul_assoc, ← map_mul, mul_inv_cancel₀ (s_ne I), map_one, mul_one]

theorem hM_toSL (hE : toR E I.s = kap I • sM) (g : Z.Gamma) :
    hM (mt (toSL E g)) (mt (toSL E g)⁻¹) = toR E (I.hOf g) := by
  have t1 : I.tOf g = Z.elt g * (I.s * Z.elt g⁻¹ * I.s⁻¹) := by
    simp only [Invol.tOf, mul_assoc]; rfl
  have t2 : (I.tOf g)⁻¹ = I.s * Z.elt g * I.s⁻¹ * Z.elt g⁻¹ := by
    rw [t1]; simp only [mul_inv_rev, inv_inv, elt_inv, mul_assoc]
  rw [← map_inv, mt_toSL, mt_toSL, hM, Invol.hOf, t2, t1, toR_smul, map_add, map_add, map_mul,
    map_mul (toR E) _ (Z.elt g⁻¹), toR_conj hE, toR_conj hE, map_ofNat, two_smul, one_add_one_eq_two]
  norm_num

variable (E) in
/-- `G → SL₃(ℍ)`. -/
def gSL : Z.G →* SLH :=
  ((Units.map (toR E).toMonoidHom).comp (DegreeSixKernel.G Z.φ).subtype).codRestrict slH
    fun g ↦ mem_slH.2 (rdet_one (nrdQ_val g))

theorem hM_mul_cenS (g : SLH) {y : SLH} (hy : y ∈ cenS) :
    hM (mt (g * y)) (mt (g * y)⁻¹) = hM (mt g) (mt g⁻¹) := by
  rw [_root_.mul_inv_rev, hM, hM, mt_mul, mt_mul, cM_mul, cM_mul, cM_of_cenS hy,
    cM_of_cenS (cenS_inv hy)]
  simp only [mul_assoc]
  rw [← mul_assoc (mt y), mt_mul_inv, one_mul, ← mul_assoc (mt y), mt_mul_inv, one_mul]

theorem toR_cub {f : Cub} {x : Z.D} (h : x ^ 3 - f.a * x ^ 2 + f.b * x - f.c = 0) :
    cubM f.a f.b f.c (toR E x) = 0 := by
  have := congrArg (toR E) h
  simp only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero] at this
  rw [← this, cubM, pow_three, sq]
  simp only [Int.cast_smul_eq_zsmul, zsmul_eq_mul, mul_one]

theorem toR_quad (x : Z.D) (a b c : ℚ) : toR E (quad x a b c) = quad (toR E x) (a : ℝ) b c := by
  simp only [quad, map_add, map_mul, map_one, toR_smul]

/-- Real linear independence of `1, x, x²` descends from `ℚ`. -/
theorem indep_toR {x : Z.D} (hli : LinearIndependent ℚ fun i : Fin 3 ↦ x ^ (i : ℕ))
    (a b c : ℝ) (h : quad (toR E x) a b c = 0) : c = 0 := by
  obtain ⟨π, hπ⟩ := (Fintype.linearCombination ℚ fun i : Fin 3 ↦ x ^ (i : ℕ)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hli.fintypeLinearCombination_injective)
  let l : Z.D →ₗ[ℚ] Z.D := (LinearMap.toSpanSingleton ℚ Z.D 1) ∘ₗ LinearMap.proj 2 ∘ₗ π
  have hl : ∀ i : Fin 3, l (x ^ (i : ℕ)) = if i = 2 then 1 else 0 := fun i ↦ by
    have := LinearMap.congr_fun hπ (Pi.single i 1)
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.id_apply] at this
    simp only [l, LinearMap.comp_apply, this, LinearMap.proj_apply,
      LinearMap.toSpanSingleton_apply]
    by_cases e : i = 2
    · subst e; simp
    · simp [e, Ne.symm e]
  have l0 : extR E l 1 = 0 := by
    rw [← map_one (toR E), extR_toR]; simpa using congrArg (toR E) (hl 0)
  have l1 : extR E l (toR E x) = 0 := by simpa [extR_toR] using hl 1
  have l2 : extR E l (toR E x * toR E x) = 1 := by
    rw [← map_mul, extR_toR, ← sq]; simpa using congrArg (toR E) (hl 2)
  have := congrArg (extR E l) h
  simp only [quad, map_add, map_smul, l0, l1, l2, smul_zero, zero_add, map_zero,
    smul_eq_zero, one_ne_zero, or_false] at this
  exact this

section Field

variable {L : Type} [Field L] [NumberField L] (ψ : L →ₐ[ℚ] Z.D)

theorem psi_quad (x : L) (a b c : ℚ) : ψ (quad x a b c) = quad (ψ x) a b c := by
  simp only [quad, map_add, map_mul, map_one, map_rat_smul]

/-- Descent of the real span of `ψ(L)`. -/
theorem mem_range_of_quad (w : L) {x : Z.D} {a b c : ℝ}
    (h : toR E x = quad (toR E (ψ w)) a b c) : ∃ y, ψ y = x := by
  obtain ⟨ρ, hρ⟩ := ψ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ψ.toRingHom.injective)
  let π : Z.D →ₗ[ℚ] Z.D := ψ.toLinearMap ∘ₗ ρ
  have hπ : ∀ y, extR E π (toR E (ψ y)) = toR E (ψ y) := fun y ↦ by
    rw [extR_toR]; exact congrArg (fun y ↦ toR E (ψ y)) (LinearMap.congr_fun hρ y)
  have h0 : extR E π 1 = 1 := by simpa using hπ 1
  have h2 : extR E π (toR E (ψ w) * toR E (ψ w)) = toR E (ψ w) * toR E (ψ w) := by
    rw [← map_mul, ← map_mul, hπ]
  have : extR E π (toR E x) = toR E x := by
    rw [h]; simp only [quad, map_add, map_smul, h0, hπ, h2]
  rw [extR_toR] at this
  exact ⟨ρ x, toR_inj E this⟩

theorem isIntegral_of_psi {y : L} (h : ψ y ∈ Z.O) : IsIntegral ℤ y :=
  (isIntegral_algHom_iff (ψ.restrictScalars ℤ) ψ.toRingHom.injective).1
    (isIntegral_of_mem Z.maxO.1 h)

theorem tri_quad {r : ℝ} {z : ℂ} (a b c : ℚ) :
    ((a : ℝ) : ℂ) • (1 : T3) + ((b : ℝ) : ℂ) • tri r z + ((c : ℝ) : ℂ) • (tri r z * tri r z) =
      tri (quad r a b c) (quad z a b c) := by
  rw [← tri_one_one, tri_mul, tri_smul, tri_smul, tri_smul, tri_add, tri_add]
  simp [quad, Rat.smul_def]

theorem map_quad {K : Type} [Field K] [Algebra ℚ K] (φ : L →+* K) (x : L) (a b c : ℚ) :
    φ (quad x a b c) = quad (φ x) a b c := by
  simp only [quad]
  simp only [Algebra.smul_def, map_add, map_mul, map_one, eq_ratCast, map_ratCast]

theorem coords {F : Fr} {w : L} {σ : L →+* ℝ} {τ : L →+* ℂ} (h3 : finrank ℚ L = 3)
    (hw : (minpoly ℚ w).natDegree = 3) (hF : toR E (ψ w) = F.rep (tri (σ w) (τ w)) 0) (y : L) :
    toR E (ψ y) = F.rep (tri (σ y) (τ y)) 0 := by
  obtain ⟨a, b, c, rfl⟩ := exists_quadQ h3 hw y
  rw [psi_quad, toR_quad, hF, F.rep_quad, tri_quad, map_quad, map_quad]

end Field

theorem vieta {f : Cub} {H r α β : ℝ} (R : CubicSupply.Box.Roots H f.a f.b f.c r α β) :
    ((f.a : ℝ) : ℂ) = r + (⟨α, β⟩ + starRingEnd ℂ ⟨α, β⟩) ∧
    ((f.b : ℝ) : ℂ) = r * (⟨α, β⟩ + starRingEnd ℂ ⟨α, β⟩) + ⟨α, β⟩ * starRingEnd ℂ ⟨α, β⟩ ∧
    ((f.c : ℝ) : ℂ) = r * (⟨α, β⟩ * starRingEnd ℂ ⟨α, β⟩) := by
  rw [Complex.add_conj, Complex.mul_conj, R.hA, R.hB, R.hC]
  simp only [Complex.normSq_mk]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- The hypotheses of `exists_measure_dbl` for an element over a cubic in the box. -/
theorem exists_place : ∃ R₁ : ℝ, ∀ {Z : Setup} {I : Invol Z} {E : RM Z},
    toR E I.s = kap I • sM → ∀ X : ℝ, 400 ≤ X → ∀ f : Cub, f.InBox X →
    ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L), IsField L f w → IsCC L →
    ∀ (ψ : L →ₐ[ℚ] Z.D) (g : Z.Gamma), I.Over ψ w g →
    ∃ x₀ g₀ y₀ : SLH, toSL E g = x₀ * g₀ * y₀ ∧ (∀ l, g₀ * line.at' l = line.at' l * g₀) ∧
      (∀ l, x₀ * line.at' l ∈ cenS ∧ y₀⁻¹ * line.at' l ∈ cenS) ∧
      (∃ c₁ ∈ ball R₁, ∃ c₂ ∈ ball R₁, g₀ = c₁ * dX X * c₂) ∧
      ∀ u ∈ gz I, g⁻¹ * u * g ∈ gz I → ∃ (n : ℤ), ∃ k ∈ kset,
        toSL E u = x₀ * (line.at' (n * (Units.regulator L / 2)) * k) * x₀⁻¹ := by
  obtain ⟨R₁, hM₁⟩ := exists_model
  refine ⟨R₁, fun {Z I E} hE X hX f hf L _ _ w hw hL ψ g ⟨hh, hws, z₀, hzs, hgw⟩ ↦ ?_⟩
  have hH : 1000 ≤ X ^ 2 := by nlinarith
  obtain ⟨r, α, β, R⟩ := (CubicSupply.Box.InBox.bds hH hf).exists_roots
  have hroot := cub_root hw
  have hdeg := deg_three hw.1 (not_rat hH R hroot)
  obtain ⟨σ, τ, hσ, hτ, hunit⟩ := exists_units hH R hroot hL
  have r0 : 0 < 1 + r := by linarith [R.w1]
  have r1 : r < 0 := by linarith [R.w2]
  have him : (⟨α, β⟩ : ℂ).im ≠ 0 := (R.beta_pos hH).ne'
  obtain ⟨g₀, z, z', hz, hz', hg₀, hg₁, hcomm, hnear⟩ :=
    hM₁ X hX (1 + r) ⟨α, β⟩ r0.le (by linarith) (R.norm_sub_lt hH)
  set W := toR E (ψ w) with hWdef
  have hzc : gSL E z₀ ∈ cenS := (comm_iff hE _).1 hzs
  have hh' : hM (mt (toSL E g * gSL E z₀)) (mt (toSL E g * gSL E z₀)⁻¹) = 1 + W := by
    rw [hM_mul_cenS _ hzc, hM_toSL hE, hh, map_add, map_add, map_one, map_one]
  have hW : W * sM = sM * W := (comm_iff hE _).1 hws
  have hGW : mt (toSL E g * gSL E z₀) * W = W * mt (toSL E g * gSL E z₀) := by
    have := (hgw.map (toR E)).eq
    rwa [map_mul] at this
  have hw0 : ψ w ≠ 0 := fun e ↦ not_rat hH R hroot 0 (by
    rw [Rat.cast_zero]; exact ((map_eq_zero ψ).1 e).symm)
  have hW' : W * toR E (ψ w)⁻¹ = 1 := by rw [hWdef, ← map_mul, mul_inv_cancel₀ hw0, map_one]
  obtain ⟨va, vb, vc⟩ := vieta R
  have hcub : cubM f.a f.b f.c W = 0 := toR_cub (by
    have := congrArg ψ hroot
    simpa only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero] using this)
  obtain ⟨P, hPW⟩ := exists_pr hW
  have hP := cubM_pr va vb vc (hPW ▸ hcub)
  have hli : LinearIndependent ℚ fun i : Fin 3 ↦ ψ w ^ (i : ℕ) := by
    have := linearIndependent_pow (K := ℚ) (ψ w)
    rwa [minpoly.algHom_eq ψ ψ.toRingHom.injective, hdeg] at this
  obtain ⟨x₀, y₀, F, hF, hg, hx₀, hy₀, hc⟩ := exists_decomp (toSL E g * gSL E z₀) g₀ him r0 r1 hh' hW hGW
    hW' (by rw [hPW, pa_pr]; exact hP) (indep_toR hli) hz hz' hg₀
  rw [hF] at hh'
  refine ⟨x₀, g₀, y₀ * (gSL E z₀)⁻¹, by rw [← mul_assoc, ← hg, mul_inv_cancel_right], hcomm,
    fun l ↦ ⟨cenS_mul hx₀ (line_cenS l),
    cenS_mul (cenS_inv (cenS_mul hy₀ (cenS_inv hzc))) (line_cenS l)⟩, hnear, fun u hu hv ↦ ?_⟩
  rw [← toSL_mem_cenS hE] at hu hv
  rw [map_mul, map_mul, map_inv] at hv
  have hv' : (toSL E g * gSL E z₀)⁻¹ * toSL E u * (toSL E g * gSL E z₀) ∈ cenS := by
    convert cenS_mul (cenS_mul (cenS_inv hzc) hv) hzc using 1
    group
  obtain ⟨a, b, c, hq⟩ := exists_quad_of_stab him r0 r1 hz hz' hg₀ hg₁ hg hy₀ hc hh' hu hv'
  rw [← hF, mt_toSL] at hq
  obtain ⟨y, hy⟩ := mem_range_of_quad ψ w hq
  have i1 : IsIntegral ℤ y := isIntegral_of_psi ψ (hy ▸ elt_mem u)
  have i2 : IsIntegral ℤ y⁻¹ := isIntegral_of_psi ψ (by
    rw [map_inv₀, hy, ← elt_inv]; exact elt_mem u⁻¹)
  have y0 : y ≠ 0 := fun e ↦ elt_ne u (by rw [← hy, e, map_zero])
  obtain ⟨hn, n, ε, hε, hs⟩ := hunit y i1 i2 y0
  have hco := coords ψ hw.1 hdeg (σ := σ) (τ := τ) (by rw [hσ, hτ]; exact hF) y
  rw [hy] at hco
  exact ⟨-n, exists_stab hc hco hε hn hs⟩

end

end LatticeDecay.Rl
end
