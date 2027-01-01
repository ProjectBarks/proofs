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
public import DegreeSixKernel.LatticeDecay.Hq.Asm
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The stabilizer of a double coset over `ℝ` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Hq

open Matrix TauCeti Quaternion LatticeDecay.Sh
open scoped Quaternion

noncomputable section
theorem cM_of_cenS {u : SLH} (h : u ∈ cenS) : cM (mt u) = mt u := by
  obtain ⟨P, e⟩ := exists_pr h
  rw [e, cM_pr, neg_zero]

/-- The stabilizer of the double coset commutes with `W`. -/
theorem comm_of_stab {g u : SLH} {W : MH} (hh : hM (mt g) (mt g⁻¹) = 1 + W) (hu : u ∈ cenS)
    (hv : g⁻¹ * u * g ∈ cenS) : mt u * W = W * mt u := by
  have cv := cM_of_cenS hv
  have cu := cM_of_cenS hu
  simp only [mt_mul] at cv
  have h1 := mt_mul_inv g
  have h2 := mt_inv_mul g
  set G := mt g
  set G' := mt g⁻¹
  set U := mt u
  have k1 : G * (G' * U * G) = U * G := by rw [← mul_assoc, ← mul_assoc, h1, one_mul]
  have k2 : G' * U * G * G' = G' * U := by rw [mul_assoc, h1, mul_one]
  have c1 : Commute U (G * cM G') := by
    change _ = _
    rw [← mul_assoc, ← k1, mul_assoc, ← cv, ← cM_mul, k2, cM_mul, cu, mul_assoc]
  have c2 : Commute U (cM G * G') := by
    have i1 : G * cM G' * (cM G * G') = 1 := by
      rw [mul_assoc, ← mul_assoc (cM G'), ← cM_mul, h2, cM_one, one_mul, h1]
    have i2 : cM G * G' * (G * cM G') = 1 := by
      rw [mul_assoc, ← mul_assoc G', h2, one_mul, ← cM_mul, h1, cM_one]
    exact (comm_inv i1 i2 c1.symm).symm
  have c3 : Commute U (1 + W) := by
    rw [← hh]
    exact ((((Commute.one_right U).smul_right _).add_right c1).add_right c2).smul_right _
  have := c3.eq
  rw [mul_add, add_mul, mul_one, one_mul] at this
  exact add_left_cancel this

theorem Fr.exists_rep0 (F : Fr) {r : ℝ} {w : ℂ} (hw : w.im ≠ 0) {M : MH}
    (h : M * F.rep (tri r w) 0 = F.rep (tri r w) 0 * M) (hs : M * sM = sM * M) :
    ∃ c, M = F.rep c 0 := by
  obtain ⟨a, b, rfl⟩ := F.exists_rep (tri_injective hw) (sg_tri r w) h
  exact ⟨a, by rw [F.pb_rep hs]⟩

/-- An element of `SL₃(ℍ)` of the form `emb (ε e^{nR}) z` with `ε = ±1` lies on the line at
`-n R/2`. -/
theorem exists_stab {F : Fr} {x₀ u : SLH} (hc : ∀ c, F.rep c 0 * mt x₀ = mt x₀ * std.rep c 0)
    {s ε : ℝ} {z : ℂ} (hu : mt u = F.rep (tri s z) 0) (hε : |ε| = 1) (hn : |s| * ‖z‖ ^ 2 = 1)
    {R : ℝ} {n : ℤ} (hs : s = Real.exp (n * R) * ε) :
    ∃ k ∈ kset, u = x₀ * (line.at' (((-n : ℤ) : ℝ) * (R / 2)) * k) * x₀⁻¹ := by
  set l : ℝ := ((-n : ℤ) : ℝ) * (R / 2) with hl
  have hs' : s = Real.exp (-2 * l) * ε := by rw [hs, hl]; congr 2; push_cast; ring
  have hE : (Real.exp l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos l).ne'
  have hnz : ‖z / Real.exp l‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos l).le,
      div_eq_one_iff_eq (Real.exp_pos l).ne', ← sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos l).le]
    have : Real.exp (-2 * l) * Real.exp l ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; simp
    rw [hs', abs_mul, hε, mul_one, abs_of_pos (Real.exp_pos _)] at hn
    exact mul_left_cancel₀ (Real.exp_pos _).ne' (hn.trans this.symm)
  refine ⟨(line.at' l)⁻¹ * (x₀⁻¹ * u * x₀), ⟨ε, z / Real.exp l, hε, hnz, ?_⟩, by group⟩
  have e : mt (x₀⁻¹ * u * x₀) = emb s z := by
    rw [mt_mul, mt_mul, mul_assoc, hu, hc, ← mul_assoc, mt_inv_mul, one_mul, std_emb]
  have e' : emb (Real.exp (-2 * l)) (Real.exp l) * emb ε (z / Real.exp l) = emb s z := by
    rw [emb_mul, hs', mul_div_cancel₀ _ hE]
  rw [mt_mul, e, ← e', ← mt_line, ← mul_assoc, mt_inv_mul, one_mul]

theorem sg_eq_of_model {α β c : T3} (hs : sg α = α) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (h : cM (std.rep α (-β) * std.rep c 0 * std.rep α β) =
      std.rep α (-β) * std.rep c 0 * std.rep α β) : sg c = c := by
  rw [std.rep_mul_r, std.rep_mul, cM_rep, hs] at h
  funext i
  have k : -(α i * c i * β i + -β i * sg c i * α i) = α i * c i * β i + -β i * sg c i * α i :=
    congrFun (std.rep_inj h).2 i
  have : (2 * α i * β i) * (sg c i - c i) = 0 := by linear_combination k
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (hα i)) (hβ i)))

theorem mt_conj {F : Fr} {x₀ u : SLH} (hc : ∀ c, F.rep c 0 * mt x₀ = mt x₀ * std.rep c 0)
    {c : T3} (hu : mt u = F.rep c 0) : mt (x₀⁻¹ * u * x₀) = std.rep c 0 := by
  rw [mt_mul, mt_mul, mul_assoc, hu, hc, ← mul_assoc, mt_inv_mul, one_mul]

theorem std_model_inv (h₁ : ℝ) (z z' : ℂ) :
    mdl (star (g1 h₁)) z (-z') = std.rep (tri √h₁ z) (-tri √(1 - h₁) z') := by
  rw [show -tri √(1 - h₁) z' = tri (-√(1 - h₁)) (-z') from t3_ext rfl (by simp) (by simp),
    std_rep]
  congr 1; ext <;> simp [g1]

/-- The stabilizer of the double coset is a real quadratic polynomial in `W`. -/
theorem exists_quad_of_stab {g g₀ x₀ y₀ u : SLH} {F : Fr} {r : ℝ} {w z z' : ℂ} (hw : w.im ≠ 0)
    (r0 : 0 < 1 + r) (r1 : r < 0) (hz : z ^ 2 = 1 + w) (hz' : z ^ 2 + z' ^ 2 = 1)
    (hg₀ : mt g₀ = mdl (g1 (1 + r)) z z') (hg₁ : mt g₀⁻¹ = mdl (star (g1 (1 + r))) z (-z'))
    (hg : g = x₀ * g₀ * y₀) (hy : y₀ ∈ cenS)
    (hc : ∀ c, F.rep c 0 * mt x₀ = mt x₀ * std.rep c 0)
    (hh : hM (mt g) (mt g⁻¹) = 1 + F.rep (tri r w) 0) (hu : u ∈ cenS)
    (hv : g⁻¹ * u * g ∈ cenS) : ∃ a b c : ℝ, mt u = quad (F.rep (tri r w) 0) a b c := by
  obtain ⟨c, hcu⟩ := F.exists_rep0 hw (comm_of_stab hh hu hv) hu
  have hv' : g₀⁻¹ * (x₀⁻¹ * u * x₀) * g₀ ∈ cenS := by
    convert cenS_mul (cenS_mul hy hv) (cenS_inv hy) using 1
    rw [hg]; group
  have cv := cM_of_cenS hv'
  rw [mt_mul, mt_mul, mt_conj hc hcu, hg₀, hg₁, std_model, std_model_inv] at cv
  have hw0 : w ≠ 0 := fun e ↦ hw (by rw [e]; rfl)
  have hw1 : 1 + w ≠ 0 := fun e ↦ hw (by simpa using congrArg Complex.im e)
  have nz : z ≠ 0 := fun e ↦ hw1 (by rw [← hz, e]; simp)
  have nz' : z' ≠ 0 := fun e ↦ hw0 (by
    rw [e, hz] at hz'; simpa using hz')
  obtain ⟨s, v, rfl⟩ := exists_tri (sg_eq_of_model (sg_tri _ _)
    (tri_ne (Real.sqrt_pos.2 r0).ne' nz) (tri_ne (Real.sqrt_pos.2 (by linarith)).ne' nz') cv)
  obtain ⟨a, b, c, e⟩ := exists_quad hw s v
  exact ⟨a, b, c, by rw [F.rep_quad, e, hcu]⟩

end

end LatticeDecay.Hq
end
