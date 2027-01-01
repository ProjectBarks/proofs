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

public import FunctionFieldKernel.Crit.Words.Witness

/-!
# The equal-order tests of Section 10
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

open Finset

theorem sameOrderProb_eq (Φ : Type) [Group Φ] [Fintype Φ] : sameOrderProb Φ = rho0 Φ := by
  classical
  unfold sameOrderProb rho0 equalOrderPairs
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

section Disp

variable {Φ J : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ] [Fintype J] [DecidableEq J]
  [Nonempty J] (hΦ : ∃ a b : Φ, a * b ≠ b * a)
  (K : Subgroup (J → MulAut Φ)) [Fintype K] (hK : ∀ b : J → Φ, inner b ∈ K)

include hΦ in
/-- Every nonzero function in the span of the translates of a function with zero coset
sums is displaced by `(2|J|)^(-C)`. -/
theorem constituentsDisplacing_of_cosetZero {fn : K → ℝ} (hz : CosetZero (innerIn K hK) fn) :
    ConstituentsDisplacing fn (1 / (2 * (Fintype.card J : ℝ)) ^ exponent Φ) := by
  have hle : translateSpan fn ≤ cosetZeroSub (innerIn K hK) := by
    rw [translateSpan, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact hz.ofReal.right g _ (innerIn_mul K hK g)
  rintro U ⟨hU, -⟩ S hS f hf hf0
  let v : ZeroSpace K hK := ⟨WithLp.toLp 2 f, hle (hU hf)⟩
  have hv : v ≠ 0 := fun h => hf0 (congrArg (fun w : ZeroSpace K hK => WithLp.ofLp w.1) h)
  have hpos : 0 < (2 * Fintype.card J) ^ exponent Φ :=
    pow_pos (Nat.mul_pos two_pos Fintype.card_pos) _
  obtain ⟨s, hs, hd⟩ := exists_displacement_mul (innerIn K hK)
    (isoAction_of_rep (zeroRep K hK)) (norm_nsmul_rclike ℂ) (zeroRep_inv K hK) hpos
    (within_subgroup hΦ K hK hS) hv
  refine ⟨s, hs, ?_⟩
  have e1 : l2norm f = ‖v‖ := l2norm_eq K v.1
  have e2 : l2norm (rtrans s f - f) = ‖zeroRep K hK s v - v‖ :=
    l2norm_eq K (zeroRep K hK s v - v).1
  rw [e1, e2, one_div]
  push_cast at hd
  exact hd

end Disp

/-- The equal-order test with the explicit exponent. -/
theorem exists_equalOrderTest {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ]
    (hΦ : ∃ a b : Φ, a * b ≠ b * a) {Γ : Type} [Group Γ] (H : Subgroup Γ) (k : ℕ) (hk : 1 ≤ k)
    (K : Subgroup (Fin k × Bool → MulAut Φ)) (hK : (innerAut Φ (Fin k × Bool)).range ≤ K)
    (hom : H →* K) (hhom : Function.Surjective hom) :
    ∃ t : Test H, t.θ = rho0 Φ ^ k ∧ t.η = 1 / (4 * (k : ℝ)) ^ exponent Φ ∧
      Fintype.card t.Q = Nat.card K ∧
      t.lift = {g | ∃ (h : g ∈ H) (b : Fin k × Bool → Φ),
        (hom ⟨g, h⟩ : Fin k × Bool → MulAut Φ) = innerAut Φ _ b ∧
          ∀ i, orderOf (b (i, false)) = orderOf (b (i, true))} := by
  classical
  have := finite_mulAut Φ
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Fintype K := Fintype.ofFinite K
  have hK' := inner_mem hK
  have hinj := innerIn_injective K hK' hΦ
  have hcard : Fintype.card (Fin k × Bool) = 2 * k := by simp [mul_comm]
  have hθ0 : 0 ≤ rho0 Φ ^ k := pow_nonneg (rho0_pos Φ).le _
  have hθ1 : rho0 Φ ^ k ≤ 1 := pow_le_one₀ (rho0_pos Φ).le (rho0_lt_one Φ).le
  have hz := cosetZero_testFn (E := EqualOrder) hinj (θ := rho0 Φ ^ k)
    (by simpa using sum_equalOrder_pairs (Φ := Φ) (K := Fin k))
  have hη : 1 / (4 * (k : ℝ)) ^ exponent Φ =
      1 / (2 * (Fintype.card (Fin k × Bool) : ℝ)) ^ exponent Φ := by
    rw [hcard]; push_cast; ring_nf
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨{ Q := K, hom := hom, hom_surjective := hhom
            event := innerIn K hK' '' {b | EqualOrder b}
            θ := rho0 Φ ^ k, θ_nonneg := hθ0
            fn := testFn (innerIn K hK') EqualOrder (rho0 Φ ^ k)
            fn_mem := testFn_mem_Icc hinj hθ0 hθ1
            majorize := ?_
            η := 1 / (4 * (k : ℝ)) ^ exponent Φ
            η_pos := by positivity
            η_le_one := ?_
            displacing := hη ▸ constituentsDisplacing_of_cosetZero hΦ K hK' hz },
    rfl, rfl, Nat.card_eq_fintype_card.symm, ?_⟩
  · intro x
    refine le_trans (le_of_eq ?_) (le_add_testFn (E := EqualOrder) hinj hθ0 x)
    by_cases hx : x ∈ innerIn K hK' '' {b | EqualOrder b}
    · simp [hx]
    · simp [hx]
  · rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  · ext g
    constructor
    · rintro ⟨h, b, hb, he⟩
      exact ⟨h, b, (congrArg Subtype.val he).symm, hb⟩
    · rintro ⟨h, b, he, hb⟩
      exact ⟨h, b, hb, Subtype.ext he.symm⟩

/-- **The equal-order tests.** -/
theorem equalOrderTests : EqualOrderTests := by
  intro Φ _ _ _ hΦ
  have : Fintype Φ := Fintype.ofFinite Φ
  rw [sameOrderProb_eq]
  exact ⟨rho0_pos Φ, rho0_lt_one Φ, exponent Φ, fun Γ _ H k hk K hK hom hhom =>
    exists_equalOrderTest hΦ H k hk K hK hom hhom⟩

end Crit.Words
