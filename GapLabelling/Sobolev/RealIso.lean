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

public import GapLabelling.Shared.Model
public import Mathlib

@[expose] public section

section
/-!
# Isomorphisms with `Fib` respecting conjugation
-/

set_option linter.unusedSectionVars false

namespace GapLabelling.Sobolev

open GapLabelling.Oper GapLabelling.Shared Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (c : AntiInv E)

theorem exists_real_basis_set : ∃ w : Set E, (∀ x ∈ w, c.toFun x = x) ∧
    Orthonormal ℂ (Subtype.val : w → E) ∧ ∀ x, (∀ y ∈ w, ⟪y, x⟫_ℂ = 0) → x = 0 := by
  obtain ⟨w, ⟨hw, ho⟩, hmax⟩ := zorn_subset
    {w : Set E | (∀ x ∈ w, c.toFun x = x) ∧ Orthonormal ℂ (Subtype.val : w → E)}
    fun ch hch hcc => ⟨⋃₀ ch, ⟨fun x ⟨t, ht, hx⟩ => (hch ht).1 x hx,
      orthonormal_sUnion_of_directed hcc.directedOn fun t ht => (hch ht).2⟩,
      fun _ => subset_sUnion_of_mem⟩
  refine ⟨w, hw, ho, fun x hx => ?_⟩
  have key : ∀ y, c.toFun y = y → (∀ z ∈ w, ⟪z, y⟫_ℂ = 0) → y = 0 := by
    intro y hy hyo
    by_contra hne
    set y' : E := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hy' : c.toFun y' = y' := by rw [map_smulₛₗ, Complex.conj_ofReal, hy]
    have hn : ‖y'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa)]
    have ho' : ∀ z ∈ w, ⟪z, y'⟫_ℂ = 0 := fun z hz => by rw [inner_smul_right, hyo z hz, mul_zero]
    have hins : Orthonormal ℂ (fun z : ↥(insert y' w) => (z : E)) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨z, rfl | hz⟩
        · exact hn
        · exact ho.1 ⟨z, hz⟩
      · rintro ⟨z, hz⟩ ⟨z', hz'⟩ hzz
        have hzz' : z ≠ z' := fun h => hzz (Subtype.ext h)
        change ⟪z, z'⟫_ℂ = 0
        rcases hz with rfl | hz <;> rcases hz' with rfl | hz'
        · exact absurd rfl hzz'
        · exact inner_eq_zero_symm.1 (ho' _ hz')
        · exact ho' _ hz
        · exact ho.2 (i := ⟨z, hz⟩) (j := ⟨z', hz'⟩) fun h => hzz' (congrArg Subtype.val h)
    have hmem : y' ∈ w := hmax ⟨forall_mem_insert.2 ⟨hy', hw⟩, hins⟩
      (subset_insert _ _) (mem_insert _ _)
    have := inner_self_eq_zero.1 (ho' _ hmem)
    rw [this, norm_zero] at hn; exact zero_ne_one hn
  have hcx : ∀ z ∈ w, ⟪z, c.toFun x⟫_ℂ = 0 := fun z hz => by
    rw [← hw z hz, c.inner_map, hx z hz, map_zero]
  have h1 := key (x + c.toFun x) (by rw [map_add, c.invol, add_comm])
    fun z hz => by rw [inner_add_right, hx z hz, hcx z hz, add_zero]
  have h2 := key (Complex.I • (x - c.toFun x)) (by
    rw [map_smulₛₗ, map_sub, c.invol, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
    fun z hz => by rw [inner_smul_right, inner_sub_right, hx z hz, hcx z hz]; simp
  rw [smul_eq_zero] at h2
  have h3 := h2.resolve_left Complex.I_ne_zero
  rw [sub_eq_zero] at h3
  rw [← h3, ← two_smul ℂ, smul_eq_zero] at h1
  simpa using h1

/-- A total orthonormal set in a separable infinite dimensional Hilbert space is countably
infinite. -/
theorem nonempty_equiv_nat_of_total [TopologicalSpace.SeparableSpace E] {w : Set E}
    (ho : Orthonormal ℂ (Subtype.val : w → E)) (htot : ∀ x, (∀ y ∈ w, ⟪y, x⟫_ℂ = 0) → x = 0)
    (hE : ¬ FiniteDimensional ℂ E) : Nonempty (w ≃ ℕ) := by
  have : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun y : w => Metric.ball (y : E) (1 / 2))
      (fun y z hyz => Metric.ball_disjoint_ball ?_) (fun _ => Metric.isOpen_ball)
      fun y => ⟨y, Metric.mem_ball_self (by norm_num)⟩
    have h1 : ‖(y : E)‖ = 1 := ho.1 y
    have h2 : ‖⟪(y : E), (y : E) - z⟫_ℂ‖ ≤ ‖(y : E)‖ * ‖(y : E) - z‖ := norm_inner_le_norm _ _
    have h3 : ⟪(y : E), (z : E)⟫_ℂ = 0 := ho.2 hyz
    rw [inner_sub_right, h3, sub_zero, inner_self_eq_norm_sq_to_K, h1] at h2
    rw [dist_eq_norm]
    norm_num at h2 ⊢
    exact h2
  have : Infinite w := by
    rw [← not_finite_iff_infinite]
    intro hf
    have : FiniteDimensional ℂ (Submodule.span ℂ w) :=
      FiniteDimensional.span_of_finite ℂ (Set.toFinite w)
    have htop : Submodule.span ℂ w = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      exact fun x hx => htot x fun y hy =>
        (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span hy)
    rw [htop] at this
    exact hE (Module.Finite.equiv Submodule.topEquiv)
  exact nonempty_equiv_of_countable

/-- A separable infinite dimensional Hilbert space with conjugation is isomorphic to `Fib`
compatibly with conjugation. -/
theorem exists_real_iso [TopologicalSpace.SeparableSpace E] (hE : ¬ FiniteDimensional ℂ E) :
    ∃ e : E ≃ₗᵢ[ℂ] Fib, ∀ x, e (c.toFun x) = (kConj ℕ).toFun (e x) := by
  obtain ⟨w, hw, ho, htot⟩ := exists_real_basis_set c
  have hbot : ∀ {ι : Type} (v : ι → E), (∀ y ∈ w, ∃ i, v i = y) →
      (Submodule.span ℂ (range v))ᗮ = ⊥ := fun v hv =>
    (Submodule.eq_bot_iff _).2 fun x hx => htot x fun y hy => by
      obtain ⟨i, rfl⟩ := hv y hy
      exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨e⟩ := nonempty_equiv_nat_of_total ho htot hE
  let v : ℕ → E := fun n => (e.symm n : E)
  have hv : Orthonormal ℂ v := ho.comp e.symm e.symm.injective
  let b := HilbertBasis.mkOfOrthogonalEqBot hv (hbot v fun y hy => ⟨e ⟨y, hy⟩, by simp [v]⟩)
  refine ⟨b.repr, fun x => hsum_ext fun n => ?_⟩
  rw [AntiInv.pi_apply, cConj_apply, b.repr_apply_apply, b.repr_apply_apply,
    HilbertBasis.coe_mkOfOrthogonalEqBot, ← c.inner_map, hw _ (e.symm n).2]

end
end GapLabelling.Sobolev
end
