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
public import DegreeSixKernel.KernelCore.AM.Main
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Quadratic norm equations over number fields. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.Ob

open NumberField IsDedekindDomain KernelCore KernelCore.MN KernelCore.AM

noncomputable section
section Fld
variable {K : Type} [Field K]

/-- `b` is a value of `x² - a y²`. -/
def IsN (a b : K) : Prop := ∃ x y : K, b = x ^ 2 - a * y ^ 2

theorem isN_sq (a x : K) : IsN a (x ^ 2) := ⟨x, 0, by ring⟩

theorem isN_one (a : K) : IsN a 1 := ⟨1, 0, by ring⟩

theorem IsN.mul {a b c : K} (h : IsN a b) (h' : IsN a c) : IsN a (b * c) := by
  obtain ⟨x, y, rfl⟩ := h
  obtain ⟨x', y', rfl⟩ := h'
  exact ⟨x * x' + a * y * y', x * y' + y * x', by ring⟩

theorem IsN.inv {a b : K} (h : IsN a b) : IsN a b⁻¹ := by
  have := h.mul (isN_sq a b⁻¹)
  convert this using 1; rw [pow_two, ← mul_assoc]; rcases eq_or_ne b 0 with rfl | hb <;> simp [*]

theorem IsN.div {a b c : K} (h : IsN a b) (h' : IsN a c) : IsN a (b / c) := by
  rw [div_eq_mul_inv]; exact h.mul h'.inv

theorem IsN.map {L : Type} [Field L] (φ : K →+* L) {a b : K} (h : IsN a b) : IsN (φ a) (φ b) := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨φ x, φ y, by simp⟩

theorem isN_of_sq [CharZero K] {a t : K} (ht : t ≠ 0) (h : t ^ 2 = a) (b : K) : IsN a b := by
  subst h
  refine ⟨(b + 1) / 2, (b - 1) / (2 * t), ?_⟩
  field_simp
  ring

theorem isN_of_isSquare [CharZero K] {a : K} (ha : a ≠ 0) (h : IsSquare a) (b : K) : IsN a b := by
  obtain ⟨t, ht⟩ := h
  exact isN_of_sq (t := t) (fun h0 ↦ ha (by simp [ht, h0])) (by rw [ht, pow_two]) b

/-- A nontrivial zero of the quaternion norm form. -/
theorem isN_of_zero [CharZero K] {a b x₀ x₁ x₂ x₃ : K} (ha0 : a ≠ 0)
    (h : x₀ ^ 2 - a * x₁ ^ 2 - b * (x₂ ^ 2 - a * x₃ ^ 2) = 0)
    (hne : ¬ (x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) : IsN a b := by
  by_cases ha : IsSquare a
  · exact isN_of_isSquare ha0 ha b
  have key : ∀ x y : K, x ^ 2 - a * y ^ 2 = 0 → x = 0 ∧ y = 0 := fun x y hxy ↦ by
    by_cases hy : y = 0
    · subst hy
      exact ⟨(pow_eq_zero_iff two_ne_zero).1 (by linear_combination hxy), rfl⟩
    · exact absurd ⟨x / y, by field_simp; linear_combination -hxy⟩ ha
  by_cases h2 : x₂ ^ 2 - a * x₃ ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ := key _ _ h2
    obtain ⟨rfl, rfl⟩ := key x₀ x₁ (by linear_combination h)
    exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne
  · have : b = (x₀ ^ 2 - a * x₁ ^ 2) / (x₂ ^ 2 - a * x₃ ^ 2) := by
      rw [eq_div_iff h2]; linear_combination -h
    rw [this]
    exact IsN.div ⟨x₀, x₁, rfl⟩ ⟨x₂, x₃, rfl⟩

theorem hs_iff (a b : Kˣ) : TauCeti.hilbertSymbol a b = 1 ↔ IsN (a : K) b :=
  TauCeti.hilbertSymbol_eq_one_iff a b

end Fld

section NF
variable {K : Type} [Field K] [NumberField K]

/-- The local Hilbert symbol `(a, b)_v`. -/
def hs (v : Pl K) (a b : Kˣ) : ℤˣ := TauCeti.hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b)

/-- `b` is a local norm at `v`. -/
def LocN (v : Pl K) (a b : K) : Prop :=
  IsN (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b)

theorem hs_eq_one (v : Pl K) (a b : Kˣ) : hs v a b = 1 ↔ LocN v a b := hs_iff _ _

theorem hs_mul (v : Pl K) (a b c : Kˣ) : hs v a (b * c) = hs v a b * hs v a c := by
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  unfold hs
  rw [map_mul, TauCeti.hilbertSymbol_comm (v.unitAtFinitePlace a), TauCeti.hilbertSymbol_mul_left_adicCompletion,
    TauCeti.hilbertSymbol_comm _ (v.unitAtFinitePlace a), TauCeti.hilbertSymbol_comm (v.unitAtFinitePlace c)]

theorem hs_inv (v : Pl K) (a b : Kˣ) : hs v a b⁻¹ = hs v a b := by
  unfold hs; rw [map_inv, TauCeti.hilbertSymbol_inv_right]

theorem hs_div (v : Pl K) (a b c : Kˣ) : hs v a (b / c) = hs v a b * hs v a c := by
  rw [div_eq_mul_inv, hs_mul, hs_inv]

theorem hs_of_unit {v : Pl K} {a b : Kˣ} (h2 : vl v 2 = 1) (ha : vl v (a : K) = 1)
    (hb : vl v (b : K) = 1) : hs v a b = 1 :=
  TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one h2 ha hb

theorem hs_of_sq {v : Pl K} (a : Kˣ) {b : Kˣ} {t : v.adicCompletion K} (ht : t ≠ 0)
    (h : t ^ 2 = algebraMap K (v.adicCompletion K) a) : hs v a b = 1 :=
  (hs_eq_one v a b).2 (isN_of_sq ht h _)

/-- **The quadratic norm criterion** with at most one exceptional finite place. -/
theorem isN_of_locN {a b : Kˣ} (ha : ¬ IsSquare (a : K))
    (hinf : ∀ σ : K →+* ℝ, σ a < 0 → σ b < 0 → False)
    (hfin : ∀ v w : Pl K, hs v a b ≠ 1 → hs w a b ≠ 1 → v = w) : IsN (a : K) b := by
  classical
  have hreal : ∀ w : {w : InfinitePlace K // w.IsReal},
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w a) (TauCeti.unitAtRealPlace w b) = 1 :=
    fun w ↦ by
      by_contra h
      obtain ⟨h1, h2⟩ := (TauCeti.hilbertSymbol_unitAtRealPlace_eq_neg_one_iff w a b).1
        (Int.units_ne_iff_eq_neg.1 h)
      exact hinf _ h1 h2
  have hall : ∀ v : Pl K, hs v a b = 1 := fun v ↦ by
    by_contra hv
    have := TauCeti.hilbertSymbol_productFormula a b
    rw [Finset.prod_eq_one fun w _ ↦ hreal w, mul_one] at this
    change ∏ᶠ w, hs w a b = 1 at this
    rw [finprod_eq_single (fun w ↦ hs w a b) v fun w hw ↦ by_contra fun h ↦ hw (hfin w v h hv)]
      at this
    exact hv this
  refine (TauCeti.ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion ha b).2
    ⟨fun v ↦ (hs_eq_one v a b).1 (hall v), fun w ↦ ?_⟩
  rcases w.isReal_or_isComplex with hw | hw
  · exact (hs_iff _ _).1 ((TauCeti.hilbertSymbol_completion_eq_unitAtRealPlace ⟨w, hw⟩ a b).trans
      (hreal _))
  · exact (hs_iff _ _).1 (TauCeti.hilbertSymbol_completion_eq_one_of_isComplex hw
      (Units.map (algebraMap K w.Completion).toMonoidHom a)
      (Units.map (algebraMap K w.Completion).toMonoidHom b))

/-- The same signs give a norm. -/
theorem isN_div_of_hs {a b c : Kˣ} (ha : ¬ IsSquare (a : K))
    (hinf : ∀ σ : K →+* ℝ, σ a < 0 → σ b * σ c < 0 → False)
    (hfin : ∀ v w : Pl K, hs v a b ≠ hs v a c → hs w a b ≠ hs w a c → v = w) :
    IsN (a : K) ((b : K) / c) := by
  have key : ∀ v, hs v a (b / c) ≠ 1 → hs v a b ≠ hs v a c := fun v h e ↦ h (by
    rw [hs_div, e, Int.units_mul_self])
  have := isN_of_locN (b := b / c) ha (fun σ h1 h2 ↦ hinf σ h1 (by
    rw [Units.val_div_eq_div_val, map_div₀] at h2
    rcases div_neg_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact mul_neg_of_pos_of_neg h3 h4
    · exact mul_neg_of_neg_of_pos h3 h4)) fun v w hv hw ↦ hfin v w (key v hv) (key w hw)
  rwa [Units.val_div_eq_div_val] at this

end NF

/-! ### Uniform deepening -/

theorem exists_half (S : Md) : ∃ b : ℕ, Sm S.m 0 ((S.m : ℚ) ^ b * (2 : ℚ)⁻¹) :=
  exists_sm_mul S.hm _

/-- Uniform deepening modulo squares. -/
theorem exists_deepen2 (S : Md) : ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (d : K),
    Nr S.m (k + b) d → ∀ n : ℕ, ∃ q : K, q ≠ 0 ∧ Nr S.m (k + 1) q ∧ Nr S.m n (d * q ^ 2) := by
  obtain ⟨b, hb⟩ := exists_half S
  refine ⟨1 + 3 * b, fun K _ _ k d hd n ↦ ?_⟩
  have hb' : (S.FK K).sm 0 ((S.FK K).π ^ b * ((2 : ℕ) : K)⁻¹) := by
    have := (sm_algebraMap_iff (L := K)).2 hb
    simp only [map_mul, map_pow, map_natCast, map_inv₀, map_ofNat] at this
    exact this
  obtain ⟨q, hq, h⟩ := TR.deepen (F := S.FK K) (r := 2) (a := k) (by norm_num) hb'
    (show Nr S.m (k + 1 + 3 * b) d from hd.mono (by omega)) n
  exact ⟨q, nr_ne_zero hq (Nat.succ_ne_zero k) S.ex, hq, h⟩

/-- Uniformly deep units are local squares. -/
theorem exists_hs_of_nr (S : Md) : ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (a c : Kˣ),
    Nr S.m b (c : K) → ∀ v : Pl K, Abv S.m v → hs v a c = 1 := by
  obtain ⟨b, hb⟩ := exists_deepen2 S
  refine ⟨b, fun K _ _ a c hc v hv ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_of_nr (K := K) (n := 2) S.hm two_ne_zero
  obtain ⟨q, hq0, -, hq⟩ := hb K 0 c (by rwa [zero_add]) k
  obtain ⟨t, ht⟩ := hk (c * Units.mk0 q hq0 ^ 2) (by rw [Units.val_mul]; exact hq) v hv
  have ht' : v.unitAtFinitePlace (c * Units.mk0 q hq0 ^ 2) = t ^ 2 := ht.symm
  have h1 : hs v a (c * Units.mk0 q hq0 ^ 2) = 1 := by
    unfold hs; rw [ht']; exact TauCeti.hilbertSymbol_eq_one_of_isSquare_right _ ⟨t, pow_two t⟩
  unfold hs at h1 ⊢
  rwa [map_mul, map_pow, TauCeti.hilbertSymbol_mul_sq_right] at h1

end

end KernelCore.Ob
end
