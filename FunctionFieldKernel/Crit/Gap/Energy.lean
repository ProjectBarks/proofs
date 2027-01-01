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

public import FunctionFieldKernel.Crit.Gap.Transport

/-!
# The loss of norm in one step controls the Dirichlet energy

Because the kernel has a positive holding probability, the variance of each row controls the
jumps across the edges leaving that point. Integrated, this bounds the Dirichlet energy by a
constant multiple of the drop `‖Ψ‖² - ‖W Ψ‖²`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Gap

open scoped InnerProductSpace

noncomputable section

variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The local Dirichlet energy at `x`. -/
def energy (Ψ : V → E) (x : V) : ℝ := row M x fun y => ‖Ψ x - Ψ y‖ ^ 2

omit [InnerProductSpace ℂ E] in
theorem energy_nonneg (Ψ : V → E) (x : V) : 0 ≤ energy M Ψ x :=
  row_nonneg M fun _ => sq_nonneg _

theorem row_inner (x : V) (f : V → E) (m : E) :
    row M x (fun y => (⟪f y, m⟫_ℂ).re) = (⟪M.act f x, m⟫_ℂ).re := by
  simp only [row, Model.act, sum_inner, Complex.re_sum, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul]

theorem act_sub_const (Ψ : V → E) (x : V) (m : E) :
    M.act (fun y => Ψ y - m) x = M.act Ψ x - m := by
  simp only [Model.act, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [← Complex.ofReal_sum, M.kernel_sum]; simp

/-- The variance identity for one row. -/
theorem row_var (Ψ : V → E) (x : V) :
    row M x (fun y => ‖Ψ y - M.act Ψ x‖ ^ 2) = row M x (fun y => ‖Ψ y‖ ^ 2) - ‖M.act Ψ x‖ ^ 2 := by
  set m := M.act Ψ x with hm
  have h : (fun y => ‖Ψ y‖ ^ 2) =
      fun y => ‖Ψ y - m‖ ^ 2 + 2 * (⟪Ψ y - m, m⟫_ℂ).re + ‖m‖ ^ 2 := by
    funext y
    have := @norm_add_sq ℂ _ _ _ _ (Ψ y - m) m
    rw [sub_add_cancel] at this
    exact this
  rw [h, row_add, row_add, row_mul_left, row_const, row_inner, act_sub_const, ← hm]
  simp

omit [InnerProductSpace ℂ E] in
theorem norm_sub_sq_le (a b c : E) : ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖c - b‖ ^ 2 := by
  have h1 : ‖a - c‖ ≤ ‖a - b‖ + ‖c - b‖ := by
    have := norm_sub_le (a - b) (c - b)
    rwa [sub_sub_sub_cancel_right] at this
  nlinarith [norm_nonneg (a - c), sq_nonneg (‖a - b‖ - ‖c - b‖)]

/-- With holding probability at least `κ`, the local energy is at most `4/κ` times the
variance of the row. -/
theorem energy_le_var {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (Ψ : V → E) {x : V}
    (hx : κ ≤ M.kernel x x) :
    energy M Ψ x ≤ 4 / κ * (row M x (fun y => ‖Ψ y‖ ^ 2) - ‖M.act Ψ x‖ ^ 2) := by
  rw [← row_var]
  set v := row M x (fun y => ‖Ψ y - M.act Ψ x‖ ^ 2) with hv
  have hv0 : 0 ≤ v := row_nonneg M fun _ => sq_nonneg _
  have h1 : energy M Ψ x ≤ 2 * ‖Ψ x - M.act Ψ x‖ ^ 2 + 2 * v := by
    calc energy M Ψ x ≤ row M x (fun y => 2 * ‖Ψ x - M.act Ψ x‖ ^ 2 +
          2 * ‖Ψ y - M.act Ψ x‖ ^ 2) := row_mono M fun y => norm_sub_sq_le _ _ _
      _ = _ := by rw [row_add, row_const, row_mul_left]
  have h2 : κ * ‖Ψ x - M.act Ψ x‖ ^ 2 ≤ v :=
    (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans
      (le_row M (f := fun y => ‖Ψ y - M.act Ψ x‖ ^ 2) fun _ => sq_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  nlinarith

/-- A uniform positive lower bound on the nonzero entries of the kernel. -/
theorem exists_kernel_min : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ x y, 0 < M.kernel x y → κ ≤ M.kernel x y := by
  let s := (M.base.sigma M.supp).filter fun p => 0 < M.kernel p.1 p.2
  obtain ⟨b, hb⟩ := M.base_nonempty
  have hs : s.Nonempty := ⟨⟨b, b⟩, Finset.mem_filter.2
    ⟨Finset.mem_sigma.2 ⟨hb, M.mem_supp _ _ (M.kernel_self_pos b).ne'⟩, M.kernel_self_pos b⟩⟩
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => M.kernel p.1 p.2) hs
  refine ⟨min 1 (M.kernel p.1 p.2), lt_min one_pos (Finset.mem_filter.1 hp).2, min_le_left _ _,
    fun x y hxy => (min_le_right _ _).trans ?_⟩
  obtain ⟨b, hb, g, rfl⟩ := M.exists_mem_base x
  have e : M.kernel b (g⁻¹ • y) = M.kernel (g • b) y := by
    rw [← M.kernel_smul g, smul_inv_smul]
  rw [← e] at hxy ⊢
  exact hmin ⟨b, g⁻¹ • y⟩ (Finset.mem_filter.2
    ⟨Finset.mem_sigma.2 ⟨hb, M.mem_supp _ _ hxy.ne'⟩, hxy⟩)

variable {M}
variable {H : Subgroup Γ} {σ : URep H E} {Ψ : V → E}

theorem inv_normSq (hΨ : Equivariant σ Ψ) : Inv H (fun x => ‖Ψ x‖ ^ 2) := fun h hh x => by
  simp only [hΨ ⟨h, hh⟩ x, LinearIsometryEquiv.norm_map]

theorem dist_smul (hΨ : Equivariant σ Ψ) {h : Γ} (hh : h ∈ H) (x y : V) :
    ‖Ψ (h • x) - Ψ (h • y)‖ = ‖Ψ x - Ψ y‖ := by
  rw [hΨ ⟨h, hh⟩ x, hΨ ⟨h, hh⟩ y, ← map_sub, LinearIsometryEquiv.norm_map]

theorem inv_energy (hΨ : Equivariant σ Ψ) : Inv H (energy M Ψ) := fun h hh x => by
  simp only [energy, row_smul, dist_smul hΨ hh]

/-- The total Dirichlet energy is controlled by the drop in squared norm. -/
theorem integ_energy_le [H.FiniteIndex] {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hmin : ∀ x, κ ≤ M.kernel x x) (hΨ : Equivariant σ Ψ) :
    integ M H (energy M Ψ) ≤ 4 / κ * (M.indNormSq H Ψ - M.indNormSq H (M.act Ψ)) := by
  rw [indNormSq_eq, indNormSq_eq]
  have := integ_mono (M := M) (H := H) fun x => energy_le_var M hκ hκ1 Ψ (hmin x)
  simp only [sub_eq_add_neg, integ_mul_left, integ_add] at this ⊢
  have hneg : ∀ φ : V → ℝ, integ M H (fun x => -φ x) = -integ M H φ := fun φ => by
    simpa using integ_mul_left (M := M) (H := H) (-1) φ
  rwa [hneg, integ_row M (inv_normSq hΨ)] at this

end

end Crit.Gap
