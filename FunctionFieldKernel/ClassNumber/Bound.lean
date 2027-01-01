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

public import FunctionFieldKernel.ClassNumber.Core
public import FunctionFieldKernel.ClassNumber.Integ
public import FunctionFieldKernel.Iface.Count
public import FunctionFieldKernel.Defs.InfNorm
public import FunctionFieldKernel.Defs.Two

/-! The class number bound `KernelCore.ClassBound`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false

namespace ClassNumber

open Polynomial KernelCore
open scoped QuadraticAlgebra WithZero

noncomputable section

theorem squarefree_equiv {A B : Type} [CommMonoid A] [CommMonoid B] (e : A ≃* B) {x : A}
    (h : Squarefree x) : Squarefree (e x) := fun y hy => by
  have := h (e.symm y) (by simpa using map_dvd e.symm hy)
  simpa using this.map e

variable {k : Type} [Field k] [FFld k] [RatF k]

variable (k) in
/-- `F[T] → k`. -/
def pk : (Fq k)[X] →+* k := (algebraMap (OInt k) k).comp (RatF.poly (k := k)).toRingHom

variable (k) in
/-- `F[T] → k_∞`. -/
def pinf : (Fq k)[X] →+* Kinf k := (toInf k).comp (pk k)

theorem v_pinf (f : (Fq k)[X]) (hf : f ≠ 0) :
    (Valued.v (pinf k f) : ℤᵐ⁰) = WithZero.exp (f.natDegree : ℤ) :=
  (valued_toInf _).trans (vinf_ofPoly hf)

theorem exists_frac (y : k) : ∃ a b : (Fq k)[X], b ≠ 0 ∧ y = pk k a / pk k b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := OInt k) y
  refine ⟨toPoly a, toPoly b, toPoly_eq_zero.not.2 (nonZeroDivisors.ne_zero hb), ?_⟩
  change _ = algebraMap (OInt k) k (ofPoly (toPoly a)) / algebraMap (OInt k) k (ofPoly (toPoly b))
  rw [ofPoly_toPoly, ofPoly_toPoly]

theorem approx_inf (x : Kinf k) : ∃ r : (Fq k)[X], (Valued.v (pinf k r - x) : ℤᵐ⁰) < 1 := by
  obtain ⟨y, hy⟩ := exists_near_inf x one_pos
  rw [Valued.toNormedField.norm_lt_one_iff] at hy
  obtain ⟨a, b, hb, rfl⟩ := exists_frac y
  classical
  let _ := Fintype.ofFinite (Fq k)
  obtain ⟨r, hr⟩ := exists_poly_part Valued.v (pinf k) v_pinf a hb
  refine ⟨r, ?_⟩
  rw [map_div₀] at hy
  have := Valuation.map_add_lt _ hr hy
  rwa [show pinf k r - pinf k a / pinf k b + (toInf k (pk k a) / toInf k (pk k b) - x) =
    pinf k r - x by change _ - toInf k (pk k a) / toInf k (pk k b) + _ = _; ring] at this

/-- The splitting of `F` at `∞`. -/
def splitOf {F : OInt k} (h : InfSq (F : k)) : Split (toPoly F) where
  K := Kinf k
  v := Valued.v
  ι := pinf k
  v_ι := v_pinf
  ρ := h.choose
  sq := by
    rw [← h.choose_spec]
    change _ = toInf k (algebraMap (OInt k) k (ofPoly (toPoly F)))
    rw [ofPoly_toPoly]
  approx b N := approx_inf _

theorem qreg_eq (F : OInt k) : qreg F = reg (toPoly F) := by
  unfold qreg reg
  congr 1
  ext n
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, y, hy, hu, rfl⟩
    refine ⟨toPoly x, toPoly y, toPoly_eq_zero.not.2 hy, ?_, rfl⟩
    simpa [toPoly] using hu.map (RatF.poly (k := k)).symm
  · rintro ⟨x, y, hy, hu, rfl⟩
    refine ⟨ofPoly x, ofPoly y, ofPoly_eq_zero.not.2 hy, ?_, by rw [pdeg, toPoly_ofPoly]⟩
    have := hu.map (RatF.poly (k := k))
    rw [map_sub, map_pow, map_mul, map_pow] at this
    change IsUnit (_ - ofPoly (toPoly F) * _) at this
    rwa [ofPoly_toPoly] at this

theorem absNm_le {F : OInt k} (hF : F ≠ 0) :
    absNm (Ideal.span {F}) ≤ (qcard k : ℝ) ^ pdeg F := by
  classical
  let _ := Fintype.ofFinite (Fq k)
  have hF' : toPoly F ≠ 0 := toPoly_eq_zero.not.2 hF
  let g : low (Fq k) (pdeg F) → OInt k ⧸ Ideal.span {F} := fun r => Ideal.Quotient.mk _ (ofPoly r.1)
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨⟨toPoly x % toPoly F, mem_low.2 ((degree_mod_lt _ hF').trans_eq (degree_eq_natDegree hF'))⟩, ?_⟩
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨ofPoly (-(toPoly x / toPoly F)), ?_⟩)
    apply (RatF.poly (k := k)).symm.injective
    simp only [map_sub, map_mul, ofPoly, RingEquiv.symm_apply_apply]
    change toPoly x % toPoly F - toPoly x = toPoly F * -(toPoly x / toPoly F)
    linear_combination EuclideanDomain.mod_add_div (toPoly x) (toPoly F)
  have := Nat.card_le_card_of_surjective g hg
  rw [Nat.card_eq_fintype_card (α := low (Fq k) (pdeg F)), Fintype.card_coe, card_low] at this
  rw [absNm, Ideal.absNorm_apply, Submodule.cardQuot_apply, qcard, Nat.card_eq_fintype_card (α := Fq k)]
  exact_mod_cast this

/-- `F[T][√F] ≃ O_k[√F]`. -/
def trQR (F : OInt k) : QR (toPoly F) ≃+* QuadraticAlgebra (OInt k) F 0 where
  toFun w := ⟨ofPoly w.re, ofPoly w.im⟩
  invFun w := ⟨toPoly w.re, toPoly w.im⟩
  left_inv w := by simp
  right_inv w := by simp
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · change RatF.poly (x.re * y.re + toPoly F * x.im * y.im) = _
      rw [map_add, map_mul, map_mul, map_mul, show RatF.poly (toPoly F) = F from ofPoly_toPoly F]; rfl
    · change RatF.poly (x.re * y.im + x.im * y.re + 0 * x.im * y.im) = _
      simp [ofPoly]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;> simp [ofPoly]

/-- An embedding onto the image of `O` in `L` is an isomorphism. -/
def liftEmb {A O L : Type} [Ring A] [CommRing O] [CommRing L] [_root_.Algebra O L] (j : A →+* L)
    (hj : Function.Injective j) (hO : Function.Injective (algebraMap O L))
    (h1 : ∀ w, ∃ y : O, algebraMap O L y = j w) (h2 : ∀ y : O, ∃ w, j w = algebraMap O L y) :
    A ≃+* O :=
  let f : A →+* O :=
    { toFun := fun w => (h1 w).choose
      map_one' := hO (by rw [(h1 1).choose_spec, map_one j, map_one])
      map_mul' := fun x y => hO (by
        rw [(h1 _).choose_spec, map_mul j, map_mul, (h1 x).choose_spec, (h1 y).choose_spec])
      map_zero' := hO (by rw [(h1 0).choose_spec, map_zero j, map_zero])
      map_add' := fun x y => hO (by
        rw [(h1 _).choose_spec, map_add j, map_add, (h1 x).choose_spec, (h1 y).choose_spec]) }
  have hf : ∀ w, algebraMap O L (f w) = j w := fun w => (h1 w).choose_spec
  RingEquiv.ofBijective f ⟨fun x y h => hj (by rw [← hf, ← hf, h]), fun y => by
    obtain ⟨w, hw⟩ := h2 y
    exact ⟨w, hO (by rw [hf, hw])⟩⟩

/-- `O_L ≃ F[T][√F]`. -/
def modelOf {L : Type} [Field L] [FFld L] [_root_.Algebra k L] {F : OInt k}
    (hq : IsQuad (F : k) L) (hc : Compat k L) (hs : Squarefree F) : QR (toPoly F) ≃+* OInt L :=
  let e := coords hq.1 hq.2.1 hq.2.2.choose_spec
  liftEmb ((embR e).comp (trQR F).toRingHom) ((embR_injective e).comp (trQR F).injective)
    OInt.coe_injective (fun w => (hc _).1 (isIntegral_embR e _)) fun y => by
      obtain ⟨w, hw⟩ := exists_embR e two_unit_OInt hs ((hc _).2 ⟨y, rfl⟩)
      exact ⟨(trQR F).symm w, by
        change embR e (trQR F ((trQR F).symm w)) = _; rw [RingEquiv.apply_symm_apply, hw]⟩

variable (k) in
/-- **The class number bound.** -/
theorem classBound : ClassBound k := by
  classical
  let _ := Fintype.ofFinite (Fq k)
  have : OddChar (Fq k) := ⟨FFld.odd (k := k)⟩
  have h2 : (2 : Fq k) ≠ 0 := Ring.two_ne_zero (FFld.odd (k := k))
  have hq0 : (0 : ℝ) < qq (Fq k) := by exact_mod_cast Fintype.card_pos (α := Fq k)
  refine ⟨1 / (200 * qq (Fq k) ^ 2), 1, by positivity, fun L _ _ _ F hq hc hs hi => ?_⟩
  have hs' : Squarefree (toPoly F) := squarefree_equiv (RatF.poly (k := k)).symm.toMulEquiv hs
  have hns : ∀ g : (Fq k)[X], g ^ 2 ≠ toPoly F := fun g hg => hq.2.1 ⟨pk k g, by
    change _ = pk k g * pk k g
    rw [← map_mul, ← sq, hg]
    change _ = algebraMap (OInt k) k (ofPoly (toPoly F))
    rw [ofPoly_toPoly]⟩
  have hb := (splitOf hi).bound (modelOf hq hc hs) h2 hs' hns
  obtain ⟨m, hm⟩ := (splitOf hi).even hs'.ne_zero
  have hsqrt : √(absNm (Ideal.span {F})) ≤ (qq (Fq k) : ℝ) ^ ((toPoly F).natDegree / 2) := by
    refine (Real.sqrt_le_sqrt (absNm_le hs.ne_zero)).trans_eq ?_
    rw [pdeg, hm, Nat.mul_div_cancel_left _ two_pos, pow_mul', Real.sqrt_sq (by positivity),
      qcard, Nat.card_eq_fintype_card]
  rw [hR, qreg_eq, pow_one, div_le_iff₀ (by positivity), pdeg, classNumber]
  calc _ ≤ 1 / (200 * (qq (Fq k) : ℝ) ^ 2) * (qq (Fq k) : ℝ) ^ ((toPoly F).natDegree / 2) := by
        gcongr
    _ ≤ 1 / (200 * (qq (Fq k) : ℝ) ^ 2) * (200 * qq (Fq k) ^ 2 * ((toPoly F).natDegree + 1) *
        (Nat.card (ClassGroup (OInt L)) * reg (toPoly F))) := by gcongr
    _ = _ := by field_simp

end

end ClassNumber
