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

public import FunctionFieldKernel.Crit.Criterion.Mass

/-!
# Unfolding the mass of a family of pairs in distinct orbits
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Orbital

open Crit Finset
open scoped Classical

variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V)

theorem kpow_smul (g : Γ) (T : ℕ) (x y : V) :
    kpow M.kernel T (g • x) (g • y) = kpow M.kernel T x y := by
  induction T generalizing x with
  | zero => simp [kpow]
  | succ T ih =>
    simp only [kpow]
    rw [← finsum_comp_equiv (MulAction.toPerm g : Equiv.Perm V)]
    simp [M.kernel_smul, ih]

/-- The largest loss between the kernel and `μ_T`. -/
noncomputable def loss : ℝ := (M.base.card : ℝ) * (M.base.sup (stabCard Γ) + 1)

theorem loss_pos : 0 < loss M := by
  have := M.base_nonempty.card_pos; unfold loss; positivity

theorem le_mu (T : ℕ) {b : V} (hb : b ∈ M.base) (g : Γ) :
    kpow M.kernel T b (g • b) / loss M ≤
      kpow M.kernel T b (g • b) / stabCard Γ b / M.base.card := by
  have := M.finite_stab b
  have h0 : (0 : ℝ) < stabCard Γ b := by exact_mod_cast Nat.card_pos
  have h1 : (stabCard Γ b : ℝ) ≤ M.base.sup (stabCard Γ) + 1 := by
    exact_mod_cast (le_sup (f := stabCard Γ) hb).trans (Nat.le_succ _)
  rw [loss, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (Criterion.kpow_nonneg M T _ _)
    h0 h1) (Nat.cast_nonneg _)

/-- **Unfolding.** Pairs `(t i, x i)` in distinct `Γ`-orbits, each with kernel at least `κ`,
give a finite set of conjugates of the `t i` of mass at least `κ |I| / loss`. -/
theorem exists_of_pairs {ι : Type} (T : ℕ) (I : Finset ι) (t : ι → Γ) (x : ι → V) {κ : ℝ}
    (hK : ∀ i ∈ I, κ ≤ kpow M.kernel T (x i) (t i • x i))
    (hinj : ∀ i ∈ I, ∀ i' ∈ I, ∀ h : Γ, h • x i = x i' → h * t i * h⁻¹ = t i' → i = i') :
    ∃ E : Finset Γ, (∀ g ∈ E, ∃ i ∈ I, ∃ h : Γ, g = h * t i * h⁻¹) ∧
      κ / loss M * #I ≤ ∑ g ∈ E, M.mu T g := by
  have hl := loss_pos M
  choose b hb h hh using M.exists_mem_base
  let f : ι → Γ := fun i => (h (x i))⁻¹ * t i * (h (x i))⁻¹⁻¹
  have hf : ∀ i, f i = (h (x i))⁻¹ * t i * h (x i) := fun i => by simp [f]
  have hK' : ∀ i ∈ I, κ ≤ kpow M.kernel T (b (x i)) (f i • b (x i)) := fun i hi => by
    rw [← kpow_smul M (h (x i)), hf, ← mul_smul, mul_assoc _ (t i), mul_inv_cancel_left,
      mul_smul, hh]
    exact hK i hi
  refine ⟨I.image f, fun g hg => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hg
    exact ⟨i, hi, _, rfl⟩
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const,
    ← sum_fiberwise_of_maps_to (g := f) (t := I.image f) fun i hi => mem_image_of_mem f hi]
  refine sum_le_sum fun g _ => ?_
  have hbi : Set.InjOn (fun i => b (x i)) (I.filter (f · = g) : Finset ι) := by
    intro i hi i' hi' e1
    obtain ⟨hi, e2⟩ := mem_filter.1 hi
    obtain ⟨hi', e3⟩ := mem_filter.1 hi'
    change b (x i) = b (x i') at e1
    refine hinj i hi i' hi' (h (x i') * (h (x i))⁻¹) ?_ ?_
    · rw [mul_smul, inv_smul_eq_iff.2 (hh (x i)).symm, e1, hh]
    · have : t i' = h (x i') * f i' * (h (x i'))⁻¹ := by rw [hf]; group
      rw [this, e3, ← e2, hf]; group
  calc ∑ i ∈ I.filter (f · = g), κ / loss M
      ≤ ∑ i ∈ I.filter (f · = g),
          kpow M.kernel T (b (x i)) (g • b (x i)) / stabCard Γ (b (x i)) / M.base.card := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi2, rfl⟩ := mem_filter.1 hi
        exact (div_le_div_of_nonneg_right (hK' i hi2) hl.le).trans (le_mu M T (hb (x i)) _)
    _ = (∑ b' ∈ (I.filter (f · = g)).image fun i => b (x i),
          kpow M.kernel T b' (g • b') / stabCard Γ b') / M.base.card := by
        rw [sum_image hbi, sum_div]
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun b' hb' => ?_)
          fun b _ _ => div_nonneg (Criterion.kpow_nonneg M T _ _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
        obtain ⟨i, -, rfl⟩ := mem_image.1 hb'
        exact hb _

end Orbital
