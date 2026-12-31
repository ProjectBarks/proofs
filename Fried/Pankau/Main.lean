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

public import Fried.Pankau.Conj
public import Fried.Pankau.DegreeCount
public import Fried.Pankau.Field

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

namespace Fried.Pankau

open Finset Polynomial
open scoped ComplexConjugate

lemma im_add_inv {z : ℂ} (h : z.im = 0 ∨ ‖z‖ = 1) : (z ^ 2 + (z ^ 2)⁻¹).im = 0 := by
  rcases h with h | h
  · have : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h])
    rw [← this]
    norm_cast
  · rw [inv_eq_conj (by rw [norm_pow, h, one_pow]), Complex.add_im, Complex.conj_im, add_neg_cancel]

lemma cheb_bound {y : ℂ} (hy : y ≠ 0) (him : (y + y⁻¹).im = 0) {ρ : ℝ} (h1 : ‖y‖ ≤ ρ)
    (h2 : ‖y‖⁻¹ ≤ ρ) (k : ℕ) : |cheb (y + y⁻¹).re k| ≤ 2 * ρ ^ k := by
  rw [← re_cheb him, cheb_add_inv hy]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_pow, norm_pow, norm_inv, two_mul]
  gcongr

/-- Every conjugate of `lam² + lam⁻²` comes from a conjugate of `lam`. -/
lemma exists_conj_of_trace {lam : ℝ} (h : IsIntegral ℚ lam) {y : ℂ}
    (hy : IsConj (lam ^ 2 + (lam ^ 2)⁻¹) y) : ∃ z, IsConj lam z ∧ y = z ^ 2 + (z ^ 2)⁻¹ := by
  have : Fact (Irreducible (minpoly ℚ lam)) := ⟨minpoly.irreducible h⟩
  let F := AdjoinRoot (minpoly ℚ lam)
  have : FiniteDimensional ℚ F := (AdjoinRoot.powerBasis (minpoly.ne_zero h)).finite
  let a : F := AdjoinRoot.root _
  let φr : F →ₐ[ℚ] ℝ := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℝ) lam (minpoly.aeval ℚ lam)
  have hφr : φr a = lam := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hm : minpoly ℚ (a ^ 2 + (a ^ 2)⁻¹) = minpoly ℚ (lam ^ 2 + (lam ^ 2)⁻¹) := by
    rw [← minpoly.algHom_eq φr φr.toRingHom.injective, map_add, map_inv₀, map_pow, hφr]
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := ℚ) (E := F) (K := ℂ)
    (x := a ^ 2 + (a ^ 2)⁻¹) (y := y)
    (fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) (by rw [hm]; exact hy)
  refine ⟨φ a, ?_, by rw [← hφ, map_add, map_inv₀, map_pow]⟩
  have h0 : aeval a (minpoly ℚ lam) = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have := aeval_algHom_apply φ a (minpoly ℚ lam)
  rw [h0, map_zero] at this
  exact this

lemma exists_uniform {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop) {μ : ℝ} (hμ : 1 < μ)
    (hmono : ∀ i r s, r ≤ s → P i r → P i s) (h : ∀ i, ∃ r, r < μ ∧ P i r) :
    ∃ ρ, 1 ≤ ρ ∧ ρ < μ ∧ ∀ i, P i ρ := by
  classical
  suffices ∀ s : Finset ι, ∃ ρ, 1 ≤ ρ ∧ ρ < μ ∧ ∀ i ∈ s, P i ρ by
    obtain ⟨ρ, a, b, c⟩ := this univ; exact ⟨ρ, a, b, fun i => c i (mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, hμ, by simp⟩
  | insert i s _ ih =>
    obtain ⟨ρ, a, b, c⟩ := ih
    obtain ⟨r, hr, hP⟩ := h i
    refine ⟨max ρ r, le_max_of_le_left a, max_lt b hr, fun j hj => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact hmono _ _ _ (le_max_right _ _) hP
    · exact hmono _ _ _ (le_max_left _ _) (c j hj)

theorem pankau : Fried.Contract.Pankau := by
  intro lam ⟨hl, hi, hii, hc⟩ hrc
  have h : IsIntegral ℚ lam := hi.tower_top
  have hl0 : 0 < lam := by linarith
  set μ := lam ^ 2 with hμdef
  have hμ : 1 < μ := one_lt_pow₀ hl two_ne_zero
  have hμ0 : 0 < μ := by linarith
  set θ := μ + μ⁻¹ with hθdef
  have hθi : IsIntegral ℤ θ := (hi.pow 2).add (by rw [hμdef, ← inv_pow]; exact hii.pow 2)
  have hθ : IsIntegral ℚ θ := hθi.tower_top
  have : Fact (Irreducible (minpoly ℚ θ)) := ⟨minpoly.irreducible hθ⟩
  let K := AdjoinRoot (minpoly ℚ θ)
  have : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis (minpoly.ne_zero hθ)).finite
  let x : K := AdjoinRoot.root _
  let φr : K →ₐ[ℚ] ℝ := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℝ) θ (minpoly.aeval ℚ θ)
  have hφr : φr x = θ := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hx : IsIntegral ℤ x :=
    (isIntegral_algHom_iff (φr.restrictScalars ℤ) φr.toRingHom.injective).1 (by
      change IsIntegral ℤ (φr x); rwa [hφr])
  have hsrc : ∀ σ : K →ₐ[ℚ] ℂ, ∃ z, IsConj lam z ∧ σ x = z ^ 2 + (z ^ 2)⁻¹ := by
    intro σ
    refine exists_conj_of_trace h ?_
    have h0 : aeval x (minpoly ℚ θ) = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    have := aeval_algHom_apply σ x (minpoly ℚ θ)
    rw [h0, map_zero] at this
    exact this
  choose z hz hzx using hsrc
  have hre : ∀ (σ : K →ₐ[ℚ] ℂ) (y : K), (σ y).im = 0 := by
    intro σ y
    induction y using AdjoinRoot.induction_on with
    | ih p =>
      have him : (σ x).im = 0 := by rw [hzx]; exact im_add_inv (hrc _ (hz σ))
      have e : ((σ x).re : ℂ) = σ x := Complex.ext (by simp) (by simp [him])
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      change (aeval (σ x) p).im = 0
      rw [← e]
      have := aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) (σ x).re p
      erw [this]; rfl
  let o : K →ₐ[ℚ] ℂ := (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp φr
  have ho : o x = (θ : ℂ) := by simp [o, hφr]
  obtain ⟨ρ, hρ1, hρμ, hρ⟩ := exists_uniform
    (fun (σ : K →ₐ[ℚ] ℂ) r => σ ≠ o → ∀ k, |cheb (σ x).re k| ≤ 2 * r ^ k) hμ
    (fun σ r s hrs hP hne k => (hP hne k).trans (by
      have : 0 ≤ r := by
        have := (abs_nonneg _).trans (hP hne 1); simpa using this
      gcongr))
    (fun σ => by
    by_cases hne : σ = o
    · exact ⟨1, hμ, fun e => absurd hne e⟩
    have hz0 := conj_ne_zero h hl0.ne' (hz σ)
    have hsame : (z σ) ^ 2 = (μ : ℂ) ∨ (z σ) ^ 2 = (μ : ℂ)⁻¹ → False := by
      intro e
      apply hne
      apply AdjoinRoot.algHom_ext
      change σ x = o x
      rw [hzx, ho, hθdef]
      rcases e with e | e <;> rw [e] <;> push_cast <;> simp [add_comm]
    have hzl : z σ ≠ lam := fun e => hsame (Or.inl (by rw [e, hμdef]; push_cast; rfl))
    rcases hc _ (hz σ) hzl with e | e | ⟨e1, e2⟩
    · exact (hsame (Or.inr (by rw [e, hμdef]; push_cast; ring))).elim
    · exact (hsame (Or.inr (by rw [e, hμdef]; push_cast; ring))).elim
    have hp : 0 < ‖z σ‖ := norm_pos_iff.2 hz0
    have f1 : ‖z σ ^ 2‖ < μ := by rw [norm_pow]; exact pow_lt_pow_left₀ e2 hp.le two_ne_zero
    have f2 : ‖z σ ^ 2‖⁻¹ < μ := by
      rw [norm_pow, ← inv_pow]
      exact pow_lt_pow_left₀ ((inv_lt_comm₀ hp hl0).2 e1) (by positivity) two_ne_zero
    refine ⟨max ‖z σ ^ 2‖ ‖z σ ^ 2‖⁻¹, max_lt f1 f2, fun _ k => ?_⟩
    rw [hzx]
    exact cheb_bound (pow_ne_zero _ hz0) (im_add_inv (hrc _ (hz σ))) (le_max_left _ _)
      (le_max_right _ _) k)
  obtain ⟨k, hk, hreal⟩ := realize_of_field hre x hx o hρ1 hρμ (by rw [ho]; rfl) hρ
  refine ⟨2 * k * 2, by omega, ?_⟩
  rwa [pow_mul, pow_mul]
  
end Fried.Pankau
