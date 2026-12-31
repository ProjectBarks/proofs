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

public import Fried.Contracts
public import Fried.Core.Conjugates
public import Fried.Core.Construction

/-! The forward direction of Theorem A: a cyclic datum for `mu lam`. -/

@[expose] public section

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Fried.Core.Build

open Finset
open scoped Classical

/-! ### Number theory -/

abbrev LP := LaurentPolynomial ℤ

noncomputable def ev {K : Type} [Field K] (x : K) : LP →+* K :=
  if h : x = 0 then (Int.castRingHom K).comp (LaurentPolynomial.eval₂ (Int.castRingHom ℤ) 1)
  else LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 x h)

lemma ev_T {K : Type} [Field K] {x : K} (hx : x ≠ 0) (k : ℤ) : ev x (LaurentPolynomial.T k) = x ^ k := by
  simp [ev, hx]

lemma map_ev {K K' : Type} [Field K] [Field K'] (φ : K →+* K') {x : K} (hx : x ≠ 0) (f : LP) :
    φ (ev x f) = ev (φ x) f := by
  have hx' : φ x ≠ 0 := (map_ne_zero φ).2 hx
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | C_mul_T n a => simp [ev_T hx, ev_T hx']

lemma int_ev {K : Type} [Field K] {x : K} (hx : x ≠ 0) (h1 : IsIntegral ℤ x) (h2 : IsIntegral ℤ x⁻¹)
    (f : LP) : IsIntegral ℤ (ev x f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | C_mul_T n a =>
    rw [map_mul, ev_T hx, show ev x (LaurentPolynomial.C a) = a by simp]
    refine (isIntegral_algebraMap (x := a)).mul ?_
    cases n with
    | ofNat n => simpa using h1.pow n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact h2.pow _

lemma exists_roots {K : Type} [Field K] [NumberField K] (α : K) (hα : α ≠ 0) (h1 : IsIntegral ℤ α)
    (h2 : IsIntegral ℤ α⁻¹) (μ : ℝ) (hμ : 1 < μ) (φ0 : K →+* ℂ) (h0 : φ0 α = μ)
    (hc : ∀ φ : K →+* ℂ, ‖φ α‖ ≠ 1 ∧ (φ α = μ ∨ φ α = (μ : ℂ)⁻¹ ∨ (μ⁻¹ < ‖φ α‖ ∧ ‖φ α‖ < μ))) :
    ∃ R : Roots, R.μ = μ ∧ Nonempty R.Lat := by
  have hμ0 : 0 < μ := by linarith
  let S0 : Finset ℂ := univ.image fun φ : K →+* ℂ => φ α
  let S : Finset ℂ := S0 ∪ S0.image (·⁻¹)
  have hS : ∀ x, x ∈ S ↔ ∃ φ : K →+* ℂ, x = φ α ∨ x = (φ α)⁻¹ := by
    intro x; simp [S, S0]; aesop
  have hSinv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    obtain ⟨φ, rfl | rfl⟩ := (hS x).1 hx
    · exact (hS _).2 ⟨φ, Or.inr rfl⟩
    · exact (hS _).2 ⟨φ, Or.inl (inv_inv _)⟩
  have hSconj : ∀ x ∈ S, starRingEnd ℂ x ∈ S := by
    intro x hx
    obtain ⟨φ, rfl | rfl⟩ := (hS x).1 hx
    · exact (hS _).2 ⟨(starRingEnd ℂ).comp φ, Or.inl rfl⟩
    · exact (hS _).2 ⟨(starRingEnd ℂ).comp φ, Or.inr (map_inv₀ _ _)⟩
  have hnμ : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg hμ0.le]
  have hSprop : ∀ x ∈ S, ‖x‖ ≠ 1 ∧ x ≠ 0 ∧ (x = μ ∨ x = (μ : ℂ)⁻¹ ∨ (μ⁻¹ < ‖x‖ ∧ ‖x‖ < μ)) := by
    intro x hx
    obtain ⟨φ, h⟩ := (hS x).1 hx
    have hne : φ α ≠ 0 := (map_ne_zero φ).2 hα
    obtain ⟨hn1, hn⟩ := hc φ
    rcases h with rfl | rfl
    · exact ⟨hn1, hne, hn⟩
    refine ⟨by rw [norm_inv]; exact fun e => hn1 (inv_eq_one.1 e), inv_ne_zero hne, ?_⟩
    rcases hn with e | e | ⟨e1, e2⟩
    · exact Or.inr (Or.inl (by rw [e]))
    · exact Or.inl (by rw [e, inv_inv])
    · right; right
      have hp : 0 < ‖φ α‖ := norm_pos_iff.2 hne
      rw [norm_inv]
      exact ⟨inv_strictAnti₀ hp e2, (inv_lt_comm₀ hp hμ0).2 e1⟩
  let Θs := S.filter fun x => 1 < ‖x‖
  have hΘ : ∀ x, x ∈ Θs ↔ x ∈ S ∧ 1 < ‖x‖ := fun x => mem_filter
  have hμΘ : (μ : ℂ) ∈ Θs := (hΘ _).2 ⟨(hS _).2 ⟨φ0, Or.inl h0.symm⟩, by rwa [hnμ]⟩
  let R : Roots :=
    { Θ := Θs, b := fun θ => θ.1, inj := Subtype.val_injective, μ := μ, hμ := hμ, o := ⟨μ, hμΘ⟩,
      ho := rfl, gt := fun θ => ((hΘ _).1 θ.2).2,
      lt := fun θ hne => by
        obtain ⟨_, _, h | h | h⟩ := hSprop _ ((hΘ _).1 θ.2).1
        · exact absurd (Subtype.ext h) hne
        · have := ((hΘ _).1 θ.2).2
          rw [h, norm_inv, hnμ] at this
          linarith [inv_lt_one_of_one_lt₀ hμ]
        · exact h.2,
      cj := fun θ => ⟨_, (hΘ _).2 ⟨hSconj _ ((hΘ _).1 θ.2).1, by rw [Complex.norm_conj]; exact ((hΘ _).1 θ.2).2⟩⟩,
      hcj := fun _ => rfl }
  have hpt : ∀ x, R.pt x ∈ S := by
    rintro ⟨θ, _ | _⟩
    · exact ((hΘ _).1 θ.2).1
    · exact hSinv _ ((hΘ _).1 θ.2).1
  have hcov : ∀ x ∈ S, ∃ y, R.pt y = x := by
    intro x hx
    obtain ⟨hn1, hne, -⟩ := hSprop x hx
    rcases lt_or_gt_of_ne hn1 with h | h
    · exact ⟨(⟨x⁻¹, (hΘ _).2 ⟨hSinv x hx, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hne)).2 h⟩⟩, true),
        inv_inv x⟩
    · exact ⟨(⟨x, (hΘ _).2 ⟨hx, h⟩⟩, false), rfl⟩
  let evR : LP →+* R.E := RingHom.pi fun y => ev (R.pt y)
  refine ⟨R, rfl, ⟨⟨evR.range, fun k => ⟨LaurentPolynomial.T k, funext fun y => ev_T (R.pt_ne y) k⟩,
    ?_, fun B => ?_⟩⟩⟩
  · rintro _ ⟨f, rfl⟩ θ s
    change ev (R.pt (R.cj θ, s)) f = starRingEnd ℂ (ev (R.pt (θ, s)) f)
    rw [map_ev _ (R.pt_ne _)]
    congr 2
    cases s <;> simp [Roots.pt, R.hcj]
  · let F := {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ B}
    have hF : F.Finite := NumberField.Embeddings.finite_of_norm_le K ℂ B
    let key : LP → K × K := fun f => (ev α f, ev α⁻¹ f)
    have hdet : ∀ f g, key f = key g → evR f = evR g := by
      intro f g e
      simp only [key, Prod.mk.injEq] at e
      ext1 y
      change ev (R.pt y) f = ev (R.pt y) g
      obtain ⟨φ, h | h⟩ := (hS _).1 (hpt y)
      · rw [h, ← map_ev φ hα, ← map_ev φ hα, e.1]
      · rw [h, ← map_inv₀, ← map_ev φ (inv_ne_zero hα), ← map_ev φ (inv_ne_zero hα), e.2]
    refine ((hF.prod hF).image fun z => evR (Function.invFun key z)).subset ?_
    rintro _ ⟨⟨f, rfl⟩, hB⟩
    have hbd : ∀ x ∈ S, ‖ev x f‖ ≤ B := fun x hx => by
      obtain ⟨y, rfl⟩ := hcov x hx
      exact (norm_le_pi_norm (evR f) y).trans hB
    refine ⟨key f, ⟨⟨int_ev hα h1 h2 f, fun φ => ?_⟩, ⟨int_ev (inv_ne_zero hα) h2 (by rwa [inv_inv]) f,
      fun φ => ?_⟩⟩, hdet _ _ (Function.invFun_eq ⟨f, rfl⟩)⟩
    · change ‖φ (ev α f)‖ ≤ B
      rw [map_ev φ hα]; exact hbd _ ((hS _).2 ⟨φ, Or.inl rfl⟩)
    · change ‖φ (ev α⁻¹ f)‖ ≤ B
      rw [map_ev φ (inv_ne_zero hα), map_inv₀]; exact hbd _ ((hS _).2 ⟨φ, Or.inr rfl⟩)

end Fried.Core.Build

namespace Fried.Core

open Build

/-- A cyclic datum for any bi-Perron number off the circle without `-1/x` as a conjugate. -/
theorem nonempty_cyclicDatum {x : ℝ} (h : IsBiPerron x) (hc : OffCircle x)
    (hn : ¬ IsConj x ((-x⁻¹ : ℝ) : ℂ)) : Nonempty (CyclicDatum x) := by
  have hx0 : 0 < x := IsBiPerron.pos h
  have hq : IsIntegral ℚ x := IsBiPerron.isIntegral_rat h
  have : Fact (Irreducible (minpoly ℚ x)) := ⟨minpoly.irreducible hq⟩
  let K := AdjoinRoot (minpoly ℚ x)
  have : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis (minpoly.ne_zero hq)).finite
  have : NumberField K := ⟨⟩
  let a : K := AdjoinRoot.root _
  let φr : K →ₐ[ℚ] ℝ := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℝ) x (minpoly.aeval ℚ x)
  have hφr : φr a = x := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hback : ∀ y : K, IsIntegral ℤ (φr y) → IsIntegral ℤ y := fun y hy =>
    (isIntegral_algHom_iff (φr.restrictScalars ℤ) φr.toRingHom.injective).1 hy
  have ha : IsIntegral ℤ a := hback a (by rw [hφr]; exact h.2.1)
  have hai : IsIntegral ℤ a⁻¹ := hback _ (by rw [map_inv₀, hφr]; exact h.2.2.1)
  have ha0 : a ≠ 0 := fun e => by rw [e, map_zero] at hφr; linarith
  have hconj : ∀ φ : K →+* ℂ, IsConj x (φ a) := fun φ => by
    have h0 : Polynomial.aeval a (minpoly ℚ x) = 0 :=
      (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    have := Polynomial.aeval_algHom_apply φ.toRatAlgHom a (minpoly ℚ x)
    rw [h0, map_zero] at this
    exact this
  obtain ⟨R, hR, ⟨A⟩⟩ := exists_roots a ha0 ha hai x h.1 (Complex.ofRealHom.comp φr.toRingHom)
    (by simp [hφr]) fun φ => by
      refine ⟨hc _ (hconj φ), ?_⟩
      by_cases e : φ a = x
      · exact Or.inl e
      rcases h.2.2.2 _ (hconj φ) e with e | e | e
      · right; left; rw [e]; simp
      · exact absurd (e ▸ hconj φ) hn
      · exact Or.inr (Or.inr e)
  exact hR ▸ R.main A

theorem forward : Fried.Contract.Forward := fun _ h hc =>
  nonempty_cyclicDatum (IsBiPerron.mu_isBiPerron h) (IsBiPerron.offCircle_mu h hc)
    (IsBiPerron.not_isConj_neg_inv_mu h)

end Fried.Core
