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

public import FunctionFieldKernel.Crit.Tests.Kernel
public import FunctionFieldKernel.Crit.Tests.Decay

/-!
# From the gap on the induced representation to a bound on averages over `H`

If one step of the walk contracts the representation induced from `σ` by `r`, then the
average `∑ h : H, kpow T b (h • b) • σ h v` has norm at most
`|Stab b| √[Γ : H] r^T ‖v‖`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Tests

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open Classical

noncomputable section

variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V)
  {H : Subgroup Γ} [H.FiniteIndex]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem indNormSq_eq [Fintype (Γ ⧸ H)] (Ψ : V → E) :
    M.indNormSq H Ψ = ∑ b ∈ M.base, (∑ c : Γ ⧸ H, ‖Ψ (c.out⁻¹ • b)‖ ^ 2) / stabCard Γ b := by
  simp only [Model.indNormSq, finsum_eq_sum_of_fintype]

/-- A uniform bound on `‖Ψ x‖` over the orbit of `b`, for `Ψ` vanishing off that orbit. -/
theorem indNormSq_le {b : V} (hb : b ∈ M.base) {Ψ : V → E} {R : ℝ}
    (hR : ∀ x, ‖Ψ x‖ ≤ R) (h0 : ∀ x, (∀ g : Γ, g • b ≠ x) → Ψ x = 0) :
    M.indNormSq H Ψ ≤ H.index * R ^ 2 / stabCard Γ b := by
  let _ := Fintype.ofFinite (Γ ⧸ H)
  rw [indNormSq_eq, Finset.sum_eq_single_of_mem b hb]
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc ∑ c : Γ ⧸ H, ‖Ψ (c.out⁻¹ • b)‖ ^ 2 ≤ ∑ _c : Γ ⧸ H, R ^ 2 :=
          Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hR _) 2
      _ = H.index * R ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]; rfl
  · intro b' hb' hne
    have : ∀ c : Γ ⧸ H, Ψ (c.out⁻¹ • b') = 0 := fun c => h0 _ fun g hg => hne <|
      (M.base_unique b hb b' hb' (c.out * g) (by rw [mul_smul, hg, smul_inv_smul])).symm
    simp [this]

/-- The value at a base point is controlled by the induced norm. -/
theorem le_indNormSq {σ : URep H E} {Ψ : V → E} (hΨ : Equivariant σ Ψ) {b : V}
    (hb : b ∈ M.base) : ‖Ψ b‖ ^ 2 / stabCard Γ b ≤ M.indNormSq H Ψ := by
  let _ := Fintype.ofFinite (Γ ⧸ H)
  rw [indNormSq_eq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun b =>
    (∑ c : Γ ⧸ H, ‖Ψ (c.out⁻¹ • b)‖ ^ 2) / stabCard Γ b) (fun _ _ => by positivity) hb)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (1 : Γ)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun c : Γ ⧸ H => ‖Ψ (c.out⁻¹ • b)‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ ((1 : Γ) : Γ ⧸ H)))
  simp only [hh, one_mul]
  rw [show ((h : Γ))⁻¹ = ((h⁻¹ : H) : Γ) from rfl, hΨ, LinearIsometryEquiv.norm_map]

/-- The average over `H` of the `T`-step kernel based at `b`, applied to `v`. -/
def avgAt (σ : URep H E) (T : ℕ) (b : V) (v : E) : E :=
  ∑ h ∈ preimageFinset (finite_stab_sub M H b) (powSupp M T b),
    (kpow M.kernel T b (h • b) : ℂ) • σ h v

/-- The core estimate of Lemma 14. -/
theorem norm_avgAt_le {σ : URep H E} {r : ℝ} (hr : 0 ≤ r) (hgap : M.NormLE σ r) (T : ℕ)
    {b : V} (hb : b ∈ M.base) (v : E) :
    ‖avgAt M σ T b v‖ ≤ stabCard Γ b * Real.sqrt H.index * r ^ T * ‖v‖ := by
  set Ψ := orbitSection σ (finite_stab_sub M H b) v with hΨdef
  have hΨ : Equivariant σ Ψ := fun h x => orbitSection_smul σ _ v h x
  have hm := stabCard_pos M b
  have hsm : 0 < Real.sqrt (stabCard Γ b) := Real.sqrt_pos.mpr hm
  have hup : Real.sqrt (M.indNormSq H Ψ) ≤
      Real.sqrt H.index * (stabCard Γ b * ‖v‖) / Real.sqrt (stabCard Γ b) := by
    have h1 : M.indNormSq H Ψ ≤ H.index * (stabCard Γ b * ‖v‖) ^ 2 / stabCard Γ b := by
      refine indNormSq_le M hb (fun x => (norm_orbitSection_le σ _ v x).trans ?_)
        fun x hx => orbitSection_eq_zero σ _ v fun h => hx h
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_transporter_sub_le M H b)
        (norm_nonneg _)
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hit := iterate_le_pow_mul M.act (fun Φ => Real.sqrt (M.indNormSq H Φ)) (Equivariant σ)
    hr (fun _ => equivariant_act M) hgap hΨ T
  have heq : Equivariant σ (M.act^[T] Ψ) :=
    (show Set.MapsTo M.act {Φ | Equivariant σ Φ} {Φ | Equivariant σ Φ} from
      fun _ => equivariant_act M).iterate T hΨ
  have hval : M.act^[T] Ψ b = avgAt M σ T b v := by
    rw [iterate_act, hΨdef, sum_smul_orbitSection σ _ v _ fun y => (kpow M.kernel T b y : ℂ)]
    rfl
  have hlow : ‖avgAt M σ T b v‖ / Real.sqrt (stabCard Γ b) ≤
      Real.sqrt (M.indNormSq H (M.act^[T] Ψ)) := by
    refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt (le_indNormSq M heq hb))
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (norm_nonneg _), hval]
  have := hlow.trans (hit.trans (mul_le_mul_of_nonneg_left hup (pow_nonneg hr T)))
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hsm] at this
  linarith

end

end Crit.Tests
