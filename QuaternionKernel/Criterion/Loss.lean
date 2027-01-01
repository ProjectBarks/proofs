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

public import QuaternionKernel.Criterion.Section

/-!
# The loss of norm in one step, by minorization

If every row of the kernel starting in the base cell dominates `ε` times the normalized
cutoffs of the neighbouring cells, the loss of squared norm in one step controls the
variance inside each cell and the jumps between neighbouring cells.
-/

@[expose] public section

namespace QuaternionKernel.Criterion

open MeasureTheory Finset Crit Crit.Gap

noncomputable section

set_option linter.unusedSectionVars false

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X]

namespace Space

variable (Z : Space Γ X)

/-- The volume of `Γ \ X`. -/
def vol : ℝ := ∫ x, Z.χ x ∂Z.ν

/-- The normalized cutoff. -/
def w (x : X) : ℝ := Z.vol⁻¹ * Z.χ x

theorem wt_w : Wt Z.ν Z.w := Z.tame_χ.wt.scale (inv_nonneg.2 Z.vol_pos.le)

theorem integral_w : ∫ x, Z.w x ∂Z.ν = 1 := by
  unfold w; rw [integral_const_mul]; exact inv_mul_cancel₀ Z.vol_pos.ne'

theorem integral_tr_w (g : Γ) : ∫ x, tr g Z.w x ∂Z.ν = 1 := (Z.integral_tr g _).trans Z.integral_w

theorem wm_tr_w (g : Γ) (F : X → ℝ) : wm Z.ν (tr g Z.w) F = Z.vol⁻¹ * wm Z.ν (tr g Z.χ) F :=
  wm_scale _ _ _

/-- Minorization of the kernel on the base cell. -/
structure Minor where
  S : Finset Γ
  one_mem : (1 : Γ) ∈ S
  gen : Subgroup.closure (S : Set Γ) = ⊤
  ε : ℝ
  ε_pos : 0 < ε
  le : ∀ x y, Z.χ x ≠ 0 → ε * ∑ s ∈ S, tr s Z.w y ≤ Z.k x y

/-- The normalized integral over `H \ X`. -/
def J (H : Subgroup Γ) (F : X → ℝ) : ℝ := csum H fun g => wm Z.ν (tr g Z.w) F

theorem J_eq (H : Subgroup Γ) [H.FiniteIndex] (F : X → ℝ) : Z.J H F = Z.vol⁻¹ * Z.I H F := by
  simp only [J, I, wm_tr_w, csum_mul_left]

theorem leftInv_w {H : Subgroup Γ} {F : X → ℝ} (hF : InvH H F) :
    LeftInv H fun g => wm Z.ν (tr g Z.w) F := fun h hh g => by
  simp only [wm_tr_w, Z.leftInv_cell hF h hh g]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An equivariant section. -/
structure Sec {H : Subgroup Γ} (σ : URep H E) (Ψ : X → E) : Prop where
  bdd : Bdd Ψ
  equiv : ∀ (h : H) x, Ψ ((h : Γ) • x) = σ h (Ψ x)

variable {H : Subgroup Γ} {σ : URep H E} {Ψ : X → E}

/-- One step on sections. -/
def vstep (Ψ : X → E) (x : X) : E := wv Z.ν (Z.k x) Ψ

/-- The loss of squared norm at `x`. -/
def loss (Ψ : X → E) (x : X) : ℝ := Z.step (fun y => ‖Ψ y‖ ^ 2) x - ‖Z.vstep Ψ x‖ ^ 2

/-- The cell average. -/
def u (Ψ : X → E) (g : Γ) : E := wv Z.ν (tr g Z.w) Ψ

theorem Sec.invH (hΨ : Sec σ Ψ) : InvH H fun x => ‖Ψ x‖ ^ 2 := fun h hh x => by
  simp only [hΨ.equiv ⟨h, hh⟩, LinearIsometryEquiv.norm_map]

variable {Z}

theorem wv_map (ν : Measure X) (p : X → ℝ) (L : E ≃ₗᵢ[ℂ] E) (Ψ : X → E) :
    wv ν p (fun x => L (Ψ x)) = L (wv ν p Ψ) := by
  have := LinearIsometry.integral_comp_comm (μ := ν) L.toLinearIsometry fun x => p x • Ψ x
  refine Eq.trans ?_ this
  exact integral_congr_ae (ae_of_all _ fun x => (L.map_smul_of_tower _ _).symm)

theorem Sec.u_mul (hΨ : Sec σ Ψ) (h : H) (g : Γ) : Z.u Ψ (h * g) = σ h (Z.u Ψ g) := by
  simp only [u, wv_tr, mul_smul, hΨ.equiv, wv_map]

theorem dev_w (hΨ : Bdd Ψ) (g : Γ) (a : E) :
    wm Z.ν (tr g Z.w) (fun x => ‖Ψ x - a‖ ^ 2) =
      wm Z.ν (tr g Z.w) (fun x => ‖Ψ x‖ ^ 2) - ‖Z.u Ψ g‖ ^ 2 + ‖Z.u Ψ g - a‖ ^ 2 :=
  wm_dev_one (Z.wt_tr Z.wt_w g) (Z.integral_tr_w g) hΨ a

theorem var_nonneg (hΨ : Bdd Ψ) (g : Γ) :
    0 ≤ wm Z.ν (tr g Z.w) (fun x => ‖Ψ x‖ ^ 2) - ‖Z.u Ψ g‖ ^ 2 :=
  sub_nonneg.2 (nsq_wv_le (Z.wt_tr Z.wt_w g) (Z.integral_tr_w g).le hΨ)

theorem loss_nonneg (hΨ : Bdd Ψ) (x : X) : 0 ≤ Z.loss Ψ x :=
  sub_nonneg.2 (nsq_wv_le (Z.wt_k x) (Z.k_sum x).le hΨ)

variable (m : Z.Minor)

theorem Minor.le_loss (hΨ : Bdd Ψ) {g : Γ} {x : X} (hx : tr g Z.χ x ≠ 0) :
    m.ε * ∑ s ∈ m.S, (wm Z.ν (tr (g * s) Z.w) (fun x => ‖Ψ x‖ ^ 2) - ‖Z.u Ψ (g * s)‖ ^ 2 +
      ‖Z.u Ψ (g * s) - Z.vstep Ψ x‖ ^ 2) ≤ Z.loss Ψ x := by
  have hle : ∀ y, m.ε * ∑ s ∈ m.S, tr (g * s) Z.w y ≤ Z.k x y := fun y => by
    have := m.le _ (g⁻¹ • y) hx
    simp only [Z.k_smul, ← tr_tr] at this ⊢
    exact this
  have hw : ∀ s ∈ m.S, Wt Z.ν (tr (g * s) Z.w) := fun s _ => Z.wt_tr Z.wt_w _
  have hdev := (hΨ.sub (Bdd.const (Z.vstep Ψ x))).nsq
  have := wm_le_wm ((Wt.sum m.S hw).scale m.ε_pos.le) (Z.wt_k x) hdev (fun _ => sq_nonneg _) hle
  rw [wm_scale, wm_sum m.S hw hdev, wm_dev_one (Z.wt_k x) (Z.k_sum x) hΨ] at this
  simp only [dev_w hΨ] at this
  simpa [loss, step, vstep] using this

theorem bdd_loss (hΨ : Bdd Ψ) (hW : Bdd (Z.vstep Ψ)) : Bdd (Z.loss Ψ) :=
  (Z.bdd_step hΨ.nsq).sub hW.nsq

theorem Sec.invH_loss (hΨ : Sec σ Ψ) : InvH H (Z.loss Ψ) := fun h hh x => by
  have e1 : Z.step (fun y => ‖Ψ y‖ ^ 2) (h • x) = Z.step (fun y => ‖Ψ y‖ ^ 2) x := by
    rw [← Z.step_pull]; congr 1; funext y; exact hΨ.invH h hh y
  have e2 : Z.vstep Ψ (h • x) = σ ⟨h, hh⟩ (Z.vstep Ψ x) := by
    have : Z.k (h • x) = tr h (Z.k x) := by
      funext y; rw [tr, ← Z.k_smul h x, smul_inv_smul]
    rw [vstep, vstep, this, wv_tr, ← wv_map]
    exact wv_congr fun y _ => hΨ.equiv ⟨h, hh⟩ y
  simp only [loss, e1, e2, LinearIsometryEquiv.norm_map]

/-- The squared norm of a section over `H \ X`. -/
def N (Z : Space Γ X) (H : Subgroup Γ) (Ψ : X → E) : ℝ := Z.J H fun x => ‖Ψ x‖ ^ 2

theorem Sec.drop_eq [H.FiniteIndex] (hΨ : Sec σ Ψ) (hW : Bdd (Z.vstep Ψ)) :
    Z.N H Ψ - Z.N H (Z.vstep Ψ) = Z.J H (Z.loss Ψ) := by
  rw [N, N, J_eq, ← Z.I_step hΨ.bdd.nsq (fun _ => sq_nonneg _) hΨ.invH, ← J_eq,
    sub_eq_iff_eq_add, J, J, J, ← csum_add]
  congr 1; funext g
  rw [← wm_add (Z.wt_tr Z.wt_w g) (bdd_loss hΨ.bdd hW) hW.nsq]
  exact wm_congr fun x _ => by simp [loss]

theorem le_cell_loss (hΨ : Bdd Ψ) (hW : Bdd (Z.vstep Ψ)) {g : Γ} {L : ℝ}
    (hL : ∀ x, tr g Z.χ x ≠ 0 → L ≤ Z.loss Ψ x) : L ≤ wm Z.ν (tr g Z.w) (Z.loss Ψ) := by
  have := wm_mono (Z.wt_tr Z.wt_w g) (Bdd.const L) (bdd_loss hΨ hW) fun x hx =>
    hL x (right_ne_zero_of_mul (a := Z.vol⁻¹) hx)
  rwa [wm_const, integral_tr_w, one_mul] at this

/-- The variance of `Ψ` in the cell of `g`. -/
def var (Z : Space Γ X) (Ψ : X → E) (g : Γ) : ℝ :=
  wm Z.ν (tr g Z.w) (fun x => ‖Ψ x‖ ^ 2) - ‖Z.u Ψ g‖ ^ 2

theorem Minor.var_le (hΨ : Bdd Ψ) {g : Γ} {x : X} (hx : tr g Z.χ x ≠ 0) :
    m.ε * Z.var Ψ g ≤ Z.loss Ψ x := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ m.ε_pos.le) (m.le_loss hΨ hx)
  refine le_trans ?_ (single_le_sum (f := fun s => Z.var Ψ (g * s) +
    ‖Z.u Ψ (g * s) - Z.vstep Ψ x‖ ^ 2) (fun s _ => add_nonneg (var_nonneg hΨ _) (sq_nonneg _))
    m.one_mem)
  simp only [mul_one, le_add_iff_nonneg_right, sq_nonneg]

theorem nsq_sub_le (a b c : E) : ‖a - b‖ ^ 2 ≤ 2 * (‖a - c‖ ^ 2 + ‖b - c‖ ^ 2) := by
  have h : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
    rw [norm_sub_rev b c, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle _ _ _
  nlinarith [norm_nonneg (a - b), sq_nonneg (‖a - c‖ - ‖b - c‖)]

theorem Minor.jump_le (hΨ : Bdd Ψ) {g s : Γ} (hs : s ∈ m.S) {x : X} (hx : tr g Z.χ x ≠ 0) :
    m.ε / 2 * ‖Z.u Ψ (g * s) - Z.u Ψ g‖ ^ 2 ≤ Z.loss Ψ x := by
  classical
  by_cases h1 : s = 1
  · simpa [h1] using loss_nonneg hΨ x
  refine le_trans ?_ (m.le_loss hΨ hx)
  let f : Γ → ℝ := fun s => Z.var Ψ (g * s) + ‖Z.u Ψ (g * s) - Z.vstep Ψ x‖ ^ 2
  have hsub : ({s, 1} : Finset Γ) ⊆ m.S := insert_subset hs (singleton_subset_iff.2 m.one_mem)
  have h2 : f s + f 1 ≤ ∑ s ∈ m.S, f s := by
    rw [← sum_pair h1]
    exact sum_le_sum_of_subset_of_nonneg hsub fun s _ _ =>
      add_nonneg (var_nonneg hΨ _) (sq_nonneg _)
  have h3 := nsq_sub_le (Z.u Ψ (g * s)) (Z.u Ψ g) (Z.vstep Ψ x)
  have h4 : ‖Z.u Ψ (g * s) - Z.u Ψ g‖ ^ 2 / 2 ≤ ∑ s ∈ m.S, f s := by
    have := var_nonneg (Z := Z) hΨ (g * s)
    have := var_nonneg (Z := Z) hΨ g
    simp only [f, var, mul_one] at h2 ⊢
    linarith
  calc _ = m.ε * (‖Z.u Ψ (g * s) - Z.u Ψ g‖ ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 m.ε_pos.le

/-- The constant of the trajectories. -/
def Minor.K : ℝ := 2 / m.ε + 1

theorem Minor.K_pos : 0 < m.K := by have := m.ε_pos; unfold Minor.K; positivity

theorem Minor.le_K_mul {a b : ℝ} (hb : 0 ≤ b) (h : m.ε / 2 * a ≤ b) : a ≤ m.K * b := by
  have hε := m.ε_pos
  have : a ≤ 2 / m.ε * b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
  unfold Minor.K; linarith

theorem Minor.jump [H.FiniteIndex] (hΨ : Sec σ Ψ) (hW : Bdd (Z.vstep Ψ)) (g : Γ) {s : Γ}
    (hs : s ∈ m.S) :
    ‖Z.u Ψ (g * s) - Z.u Ψ g‖ ^ 2 ≤ m.K * (Z.N H Ψ - Z.N H (Z.vstep Ψ)) := by
  rw [hΨ.drop_eq hW]
  have h0 : ∀ g, 0 ≤ wm Z.ν (tr g Z.w) (Z.loss Ψ) := fun g =>
    wm_nonneg (Z.wt_tr Z.wt_w g) (loss_nonneg hΨ.bdd)
  exact m.le_K_mul (csum_nonneg h0) ((le_cell_loss hΨ.bdd hW fun x hx =>
    m.jump_le hΨ.bdd hs hx).trans (le_csum (Z.leftInv_w hΨ.invH_loss) h0 g))

theorem Minor.excess [H.FiniteIndex] (hΨ : Sec σ Ψ) (hW : Bdd (Z.vstep Ψ)) :
    Z.N H Ψ ≤ m.K * (csum H (fun g => ‖Z.u Ψ g‖ ^ 2) + (Z.N H Ψ - Z.N H (Z.vstep Ψ))) := by
  rw [hΨ.drop_eq hW]
  have hD : 0 ≤ Z.J H (Z.loss Ψ) :=
    csum_nonneg fun g => wm_nonneg (Z.wt_tr Z.wt_w g) (loss_nonneg hΨ.bdd)
  have hU : 0 ≤ csum H fun g => ‖Z.u Ψ g‖ ^ 2 := csum_nonneg fun _ => sq_nonneg _
  have e : Z.N H Ψ = csum H (Z.var Ψ) + csum H fun g => ‖Z.u Ψ g‖ ^ 2 := by
    rw [← csum_add]; simp [N, J, var]
  have hv : csum H (Z.var Ψ) ≤ m.K * Z.J H (Z.loss Ψ) := by
    refine m.le_K_mul hD ?_
    rw [J, ← csum_mul_left]
    refine csum_mono fun g => le_cell_loss hΨ.bdd hW fun x hx => le_trans ?_ (m.var_le hΨ.bdd hx)
    have : 0 ≤ Z.var Ψ g := var_nonneg hΨ.bdd g
    have := m.ε_pos
    nlinarith
  have hK : 1 ≤ m.K := by have := m.ε_pos; unfold Minor.K; simp; positivity
  nlinarith

end Space

end

end QuaternionKernel.Criterion
