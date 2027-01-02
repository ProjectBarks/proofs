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

public import HomologyGrowth.FormTheory.Quartic

@[expose] public section

/-!
# Infinite-order elements in type (D), and `InfC`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField MulOpposite

noncomputable section

section QuatD

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D]
  (ι : Involution F D) (hc : IsCanonical ι)
include hc

/-- After rescaling `b`, the product `b a` leaves the center. -/
theorem exists_rescale (hcen : ∀ c : D, (∀ d, c * d = d * c) → c ∈ Set.range (algebraMap F D))
    {a b : D} (ha0 : a ≠ 0) (ha : ι.toFun a = -a) (hb0 : b ≠ 0) :
    ∃ c : D, c ≠ 0 ∧ ι.toFun c * b * c * a ∉ Set.range (algebraMap F D) := by
  by_cases h : b * a ∈ Set.range (algebraMap F D)
  swap
  · exact ⟨1, one_ne_zero, by rwa [inv_one, one_mul, mul_one]⟩
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by rintro rfl; rw [map_zero] at hk; exact mul_ne_zero hb0 ha0 hk.symm
  obtain ⟨δ, hδ0, hδ, hδa⟩ := exists_anti ι hc hcen ha0 ha
  have hδb : δ * b = -(b * δ) := by
    apply mul_right_cancel₀ ha0
    rw [mul_assoc, ← hk, ← Algebra.commutes, neg_mul, mul_assoc, hδa, mul_neg, neg_neg,
      ← mul_assoc, ← hk]
  have hval : ι.toFun (1 + δ) * b * (1 + δ) * a =
      algebraMap F D ((1 - nr ι δ) * k) + algebraMap F D (-2 * k) * δ := by
    rw [ι.map_add, inv_one, hδ]
    have e1 : (1 + -δ) * b * (1 + δ) * a = (1 + -δ) * (1 + -δ) * (b * a) := by
      have : b * (1 + δ) = (1 + -δ) * b := by
        rw [mul_add, add_mul, mul_one, one_mul, neg_mul, hδb, neg_neg]
      rw [mul_assoc _ b, this]; simp only [mul_assoc]
    have e2 : (1 + -δ) * (1 + -δ) = 1 + δ * δ + (-2 : D) * δ := by noncomm_ring
    rw [e1, e2, pure_sq ι hc hδ, ← hk]
    simp only [map_mul, map_sub, map_one, map_neg, map_ofNat, add_mul]
    rw [mul_assoc _ δ, ← Algebra.commutes k δ, ← mul_assoc, sub_mul, neg_mul, sub_eq_add_neg]
  refine ⟨1 + δ, fun h0 ↦ ?_, ?_⟩
  · have : δ = algebraMap F D (-1) := by
      rw [map_neg, map_one]; exact eq_neg_of_add_eq_zero_right h0
    exact hδ0 (eq_zero_of_pure_fixed ι hδ ⟨_, this.symm⟩)
  · rintro ⟨l, hl⟩
    rw [hval] at hl
    have h2 : (-2 * k : F) ≠ 0 := mul_ne_zero (by norm_num) hk0
    refine hδ0 (eq_zero_of_pure_fixed ι hδ ⟨(-2 * k)⁻¹ * (l - (1 - nr ι δ) * k), ?_⟩)
    rw [map_mul, map_sub, hl, add_sub_cancel_left, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ h2, map_one, one_mul]

theorem discr_neg {v : InfinitePlace F} (hv : v.IsReal) (hs : ¬ Splits D (.inl v : Place F))
    {g : D} (hg : g ∉ Set.range (algebraMap F D)) :
    InfinitePlace.embedding_of_isReal hv (tr ι g * tr ι g - 4 * nr ι g) < 0 := by
  have hu0 : g - ι.toFun g ≠ 0 := fun h ↦ hg (mem_range_of_fixed hc (sub_eq_zero.mp h).symm)
  obtain ⟨m, hm, hpos⟩ := norm_pos hc hv (Or.inr hs) hu0
  have he : tr ι g * tr ι g - 4 * nr ι g = -m := by
    apply (algebraMap F D).injective
    rw [map_neg, hm, pure_sub, neg_mul, neg_neg, map_sub, map_mul, map_mul, alg_tr ι hc,
      alg_nr ι hc, map_ofNat]
    have h4 : (4 : D) * (ι.toFun g * g) = ι.toFun g * g + ι.toFun g * g + ι.toFun g * g +
        ι.toFun g * g := by noncomm_ring
    rw [h4]
    simp only [sub_mul, mul_sub, add_mul, mul_add, mul_inv_comm ι hc]
    abel
  rw [he, map_neg]; exact neg_neg_of_pos hpos

end QuatD

variable {X : Sp} [Eps X]

theorem ε_neg_one (hε : X.ε = -1) : (fm X).ε = -1 := by
  change ((X.ε : ℤ) : X.Dᵐᵒᵖ) = -1; rw [hε]; simp

theorem pure_val (hε : X.ε = -1) (x : X.V) : X.ι.toFun (X.h.h x x) = -X.h.h x x := by
  have key : ∀ k : ℤ, k = -1 → ∀ y z : X.D, y = k • z → z = -y := by
    rintro k rfl y z h; rw [h, neg_one_smul, neg_neg]
  exact key _ hε _ _ (X.h.symm x x)

/-- Moving a quadratic relation across an invertible factor. -/
theorem quad_shift {a b : X.Dᵐᵒᵖ} (ha : a ≠ 0) {m t : X.F}
    (h : a * b * (a * b) = algebraMap X.F _ m + algebraMap X.F _ t * (a * b)) :
    b * a * b = algebraMap X.F _ m * a⁻¹ + algebraMap X.F _ t * b := by
  apply mul_left_cancel₀ ha
  rw [show a * (b * a * b) = a * b * (a * b) by simp only [mul_assoc], h, mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes m a, mul_inv_cancel_right₀ ha, ← mul_assoc a, ← Algebra.commutes t a]

theorem quad_swap {a b : X.Dᵐᵒᵖ} (hb : b ≠ 0) {m t : X.F}
    (h : a * b * (a * b) = algebraMap X.F _ m + algebraMap X.F _ t * (a * b)) :
    b * a * (b * a) = algebraMap X.F _ m + algebraMap X.F _ t * (b * a) := by
  apply mul_right_cancel₀ hb
  have := congrArg (b * ·) h
  simp only [mul_add] at this
  rw [show b * a * (b * a) * b = b * (a * b * (a * b)) by simp only [mul_assoc], this, add_mul,
    ← Algebra.commutes m b, ← mul_assoc, ← Algebra.commutes t b]
  simp only [mul_assoc]

/-- The quartic torus on the plane spanned by two orthogonal vectors. -/
def quartPair (hε : X.ε = -1) {U : X.Sub} {x y : X.V} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : (fm X).h x y = 0) (ha : (fm X).h x x ≠ 0) (hb : (fm X).h y y ≠ 0) {t n : X.F}
    (h : (fm X).h x x * (fm X).h y y * ((fm X).h x x * (fm X).h y y) =
      algebraMap X.F _ (-n) + algebraMap X.F _ t * ((fm X).h x x * (fm X).h y y)) :
    Quart U t n :=
  have hadj : ∀ z : X.V, Adj (r1 z z ((fm X).h z z)⁻¹) (r1 z z ((fm X).h z z)⁻¹) := fun z ↦ by
    have := adj_r1 z z ((fm X).h z z)⁻¹
    rwa [Form.σ_inv, σ_h, ε_neg_one hε, neg_one_mul, neg_one_mul, _root_.inv_neg, neg_neg] at this
  { e := d2 x y ((fm X).h x x)⁻¹ ((fm X).h y y)⁻¹
    A := r2 x y 1 1
    ee := by rw [d2_mul_d2 hxy, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, one_mul, one_mul]
    eA := by
      rw [d2_mul_r2 hxy, mul_inv_cancel_right₀ ha, mul_inv_cancel_right₀ hb]
    Ae := by
      rw [r2_mul_d2 hxy, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, one_mul]
    rel := by
      rw [r2_sq hxy, d2_mul_d2 hxy, d2_smul, d2_smul, d2_add]
      simp only [one_mul, mul_one]
      rw [quad_shift ha h, quad_shift hb (quad_swap hb h)]
    J := refl y
    ne := fun h ↦ by
      have := congrArg (· x) h
      simp only [r2_left hxy, mul_one, LinearMap.zero_apply, smul_eq_zero] at this
      exact this.elim ha (ne_of_h hb)
    adj := by
      have := adj_r2 x y 1
      rwa [ε_neg_one hε, Form.σ_one, mul_one, neg_neg] at this
    adj_e := (hadj x).add (hadj y)
    supp := fun _ ↦ add_mem (U.smul_mem _ hx) (U.smul_mem _ hy)
    J_unit := refl_unit hb
    J_comm := refl_comm hb hxy _ _
    J_e := by
      simp only [refl, d2, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, r1_mul, hxy,
        hyx hxy, mul_zero, zero_mul, r1_zero, add_zero, zero_add, inv_mul_cancel₀ hb]
      abel }

variable {S : Finset (FinPlace X.F)} {Γ : Subgroup X.Grp} {U : X.Sub}

theorem inf_D (hO : ¬ X.IsO) (hU' : ¬ X.IsU) (hC : ¬ X.IsC) (hD : X.IsD) (ha : X.h.Aniso)
    {v : Place X.F} (hΓ : X.Arith S Γ) (hU : 1 ≤ X.wt v U) : HasInf Γ U := by
  have hε := hD.2
  have hc := hD.1.2.2.2
  rcases v with v | v
  swap; · simp [Sp.wt, hO, hU', hC, hD] at hU
  by_cases hv : v.IsReal ∧ ¬ Splits X.D (.inl v : Place X.F)
  swap; · simp [Sp.wt, hO, hU', hC, hD, hv] at hU
  have : X.wt (.inl v) U = wUnif 2 (X.dim U) := by simp [Sp.wt, hO, hU', hC, hD, hv]
  rw [this] at hU
  have han := toForm_aniso X.h Eps.cases ha
  obtain ⟨w, hw, h0, ho⟩ := exists_orth_vecs han (le_of_wUnif hU)
  have hne : ∀ x : X.V, x ≠ 0 → X.h.h x x ≠ 0 := fun x hx h ↦ hx (ha x h)
  obtain ⟨c, hc0, hg⟩ := exists_rescale X.ι hc (cen_quat hD.1) (hne _ (h0 0))
    (pure_val hε _) (hne _ (h0 1))
  set x := w 0
  set y : X.V := op c • w 1
  have hyv : X.h.h y y = X.ι.toFun c * X.h.h (w 1) (w 1) * c := by
    have : (fm X).h y y = op c * ((fm X).h (w 1) (w 1) * (fm X).σ (op c)) := by
      rw [Form.smul_left, Form.smul_right]
    exact congrArg unop this
  rw [← hyv] at hg
  have hy0 : (fm X).h y y ≠ 0 := fun h ↦ smul_ne_zero (r := op c) (fun h ↦ hc0 (op_injective h))
    (h0 1) (han y h)
  have hxy : (fm X).h x y = 0 := by rw [Form.smul_right, ho 0 1 (by decide), zero_mul]
  set g := X.h.h y y * X.h.h x x
  have hq : (fm X).h x x * (fm X).h y y * ((fm X).h x x * (fm X).h y y) =
      algebraMap X.F _ (-nr X.ι g) + algebraMap X.F _ (tr X.ι g) *
        ((fm X).h x x * (fm X).h y y) := by
    change op (g * g) = op (algebraMap X.F X.D (-nr X.ι g) + g * algebraMap X.F X.D (tr X.ι g))
    rw [quad_eq X.ι hc, map_neg, ← Algebra.commutes, sub_eq_neg_add]
  exact (quartPair hε (hw 0) (U.smul_mem _ (hw 1)) hxy
    (fun h ↦ h0 0 (han _ h)) hy0 hq).exists_inU ha hΓ hv.1 (discr_neg X.ι hc hv.1 hv.2 hg)

/-- Lemma 4.1(2) for all weights of Theorem B. -/
theorem infC : InfC := by
  intro X hB S v hv Γ hΓ U hU
  have : Eps X := ⟨eps_cases X (Or.inr hB)⟩
  obtain ⟨hX, ha⟩ := hB
  by_cases hO : X.IsO
  · exact inf_O hO ha hv hΓ hU
  by_cases hU' : X.IsU
  · exact inf_U hO hU' ha hv hΓ hU
  by_cases hC : X.IsC
  · exact inf_C hO hU' hC ha hv hΓ hU
  have hD : X.IsD := by tauto
  exact inf_D hO hU' hC hD ha hΓ hU

end

end FormTheory
