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

public import OddDegreeKernel.Lattice.Core
import all OddDegreeKernel.Lattice.Core

/-! # Almost invariant bounded sections are small -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

noncomputable section

open MeasureTheory Filter Topology Finset LayerPart.Sh
variable {n : ℕ}

theorem cut_supp {r : ℝ} {x : (GR n)} (h : cut (n := n) r x ≠ 0) : x ∈ ball (r + 1) :=
  tent_supp fun h0 ↦ h (by simp [cut, plat, h0])

theorem int_cv {b F : GR n → ℝ} (hb : Cc b) (hf : Continuous F) (x : GR n) :
    Integrable (fun g ↦ b g * F (x * g)) haar :=
  (hb.mul_right (hf.comp (continuous_const_mul x))).int

namespace Lt

variable {Q : Type} [Group Q] {pr : (GZ n) →* Q} [Fintype Q]

/-- The squared displacement. -/
def D (g : (GR n)) (f : (lat (n := n)).sec pr) : ℝ := sip (shift g f - f) (shift g f - f)

theorem cont_D (f : (lat (n := n)).sec pr) : Continuous fun g ↦ D g f :=
  (continuous_const.sub (continuous_const.mul (cont_rep f f))).congr fun g ↦
    ((rep (lat (n := n)) pr).dsp_eq g f).symm

/-- One fibre of the comparison. -/
theorem J_le_cv (r : ℝ) (ρ : Q → (GZ n)) (hρ : ∀ p, pr (ρ p) = p) {b : (GR n) → ℝ} (hb : Cc b)
    (hcov : ∀ x g, cut (n := n) r x ≠ 0 → ∑ p, cut (n := n) r (inc (ρ p) * (x * g)) ≤ b g)
    {F : (GR n) → Q → ℝ} (hF : ∀ q, Continuous fun y ↦ F y q) (h0 : ∀ y q, 0 ≤ F y q)
    (he : ∀ γ y q, F (inc γ * y) q = F y (q * pr γ)) {x : (GR n)} (hx : cut (n := n) r x ≠ 0) (q : Q) :
    ∫ y, cut (n := n) r y * ∑ q', F y q' ∂haar ≤ ∫ g, b g * F (x * g) q ∂haar := by
  have hi : ∀ p : Q, Integrable (fun g ↦ cut (n := n) r (inc (ρ p) * (x * g)) * F (x * g) q) haar :=
    fun p ↦ ((((cc_cut r).shiftL _).shiftL x).mul_right ((hF q).comp
      (continuous_const_mul x))).int
  have e : ∀ p : Q, ∫ y, cut (n := n) r y * F y (q * p⁻¹) ∂haar =
      ∫ g, cut (n := n) r (inc (ρ p) * (x * g)) * F (x * g) q ∂haar := fun p ↦ by
    rw [← integral_left (inc (ρ p)), ← integral_left x]
    simp only [he, hρ, inv_mul_cancel_right]
  simp only [mul_sum]
  rw [integral_finsetSum _ fun q' _ ↦ cc_J r (hF q'),
    ← Equiv.sum_comp ((Equiv.inv Q).trans (Equiv.mulLeft q))]
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, e]
  rw [← integral_finsetSum _ fun p _ ↦ hi p]
  refine integral_mono (integrable_finsetSum _ fun p _ ↦ hi p)
    (int_cv hb (hF q) x) fun g ↦ ?_
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hcov x g hx) (h0 _ _)

theorem exists_cover (r : ℝ) (ρ : Q → (GZ n)) : ∃ R : ℝ, ∀ x g, cut (n := n) r x ≠ 0 →
    ∑ p, cut (n := n) r (inc (ρ p) * (x * g)) ≤ Fintype.card Q * plat R g := by
  obtain ⟨r1, h1⟩ := exists_ball_inv (G := GR n) (r + 1)
  obtain ⟨S, hS⟩ := Finite.exists_le fun p ↦ nrm (inc (ρ p))⁻¹
  obtain ⟨r2, h2⟩ := exists_ball_mul (G := GR n) S (r + 1)
  obtain ⟨R, hR⟩ := exists_ball_mul (G := GR n) r1 r2
  refine ⟨R, fun x g hx ↦ ?_⟩
  by_cases h : ∃ p, cut (n := n) r (inc (ρ p) * (x * g)) ≠ 0
  · obtain ⟨p, hp⟩ := h
    have := hR _ (h1 _ (cut_supp hx)) _ (h2 _ (hS p) _ (cut_supp hp))
    simp only [inv_mul_cancel_left] at this
    rw [plat_eq this, mul_one]
    simpa using sum_le_card_nsmul univ (fun p ↦ cut (n := n) r (inc (ρ p) * (x * g))) 1
      fun _ _ ↦ cut_le _ _
  · push Not at h
    simp only [h, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (plat_nonneg _ _)

/-- Squared difference. -/
def dd (f : (lat (n := n)).sec pr) (x g : (GR n)) : ℝ :=
  ∑ q, (f.1 (x * g) q - f.1 x q) * (f.1 (x * g) q - f.1 x q)

theorem cont_dd (f : (lat (n := n)).sec pr) : Continuous (Function.uncurry (dd f)) :=
  continuous_finsetSum _ fun q _ ↦ by
    have : Continuous fun p : (GR n) × (GR n) ↦ f.1 (p.1 * p.2) q - f.1 p.1 q :=
      ((sec_cont f q).comp (continuous_fst.mul continuous_snd)).sub
        ((sec_cont f q).comp continuous_fst)
    exact this.mul this

theorem cont_dd' (r : ℝ) (f : (lat (n := n)).sec pr) : Continuous fun g ↦ ∫ x, cut (n := n) r x * dd f x g ∂haar :=
  cont_param (cc_cut r) (F := fun g x ↦ dd f x g)
    (continuous_finsetSum _ fun q _ ↦ by
      have : Continuous fun p : (GR n) × (GR n) ↦ f.1 (p.2 * p.1) q - f.1 p.2 q :=
        ((sec_cont f q).comp (continuous_snd.mul continuous_fst)).sub
          ((sec_cont f q).comp continuous_snd)
      exact this.mul this)

theorem cont_var (r : ℝ) (f : (lat (n := n)).sec pr) :
    Continuous fun x ↦ ∑ q, J r (prod (cst (f.1 x q) - f) (cst (f.1 x q) - f)) := by
  simp only [J_var]
  exact continuous_finsetSum _ fun q _ ↦ ((((sec_cont f q).mul (sec_cont f q)).mul
    continuous_const).sub ((continuous_const.mul (sec_cont f q)).mul
      continuous_const)).add continuous_const

variable {r : ℝ} {ρ : Q → (GZ n)} {b : (GR n) → ℝ}

theorem var_pt (hρ : ∀ p, pr (ρ p) = p) (hb : Cc b)
    (hcov : ∀ x g, cut (n := n) r x ≠ 0 → ∑ p, cut (n := n) r (inc (ρ p) * (x * g)) ≤ b g)
    (f : (lat (n := n)).sec pr) {x : (GR n)} (hx : cut (n := n) r x ≠ 0) :
    ∑ q, J r (prod (cst (f.1 x q) - f) (cst (f.1 x q) - f)) ≤ ∫ g, b g * dd f x g ∂haar := by
  have hc : ∀ t q, Continuous fun y ↦ (t - f.1 y q) * (t - f.1 y q) := fun t q ↦
    (continuous_const.sub (sec_cont f q)).mul (continuous_const.sub (sec_cont f q))
  have e : ∀ g, b g * dd f x g =
      ∑ q, b g * ((f.1 x q - f.1 (x * g) q) * (f.1 x q - f.1 (x * g) q)) := fun g ↦ by
    rw [dd, mul_sum]; exact sum_congr rfl fun q _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun q _ ↦ int_cv hb (hc (f.1 x q) q) x]
  refine sum_le_sum fun q _ ↦ ?_
  rw [J_eq]
  exact J_le_cv r ρ hρ hb hcov (F := fun y q' ↦ (f.1 x q - f.1 y q') * (f.1 x q - f.1 y q'))
    (hc _) (fun _ _ ↦ mul_self_nonneg _)
    (fun γ y q' ↦ by rw [show inc γ = (lat (n := n)).ι γ from rfl, sec_equiv]) hx q

theorem var_le (hρ : ∀ p, pr (ρ p) = p) (hb : Cc b)
    (hb0 : ∀ g, 0 ≤ b g) (hcov : ∀ x g, cut (n := n) r x ≠ 0 → ∑ p, cut (n := n) r (inc (ρ p) * (x * g)) ≤ b g)
    (f : (lat (n := n)).sec pr) {ε : ℝ} (hε : ∀ g, b g ≠ 0 → D g f ≤ ε) :
    2 * ((Fintype.card Q * ∫ x, cut (n := n) r x ∂haar) * J r (prod f f) - J r f * J r f) ≤
      (∫ g, b g ∂haar) * ε := by
  rw [← J_double]
  calc _ ≤ ∫ x, cut (n := n) r x * ∫ g, b g * dd f x g ∂haar ∂haar := by
        refine integral_mono (cc_J r (cont_var r f)) (cc_J r (cont_param hb (cont_dd f)))
          fun x ↦ ?_
        by_cases hx : cut (n := n) r x = 0
        · simp [hx]
        exact mul_le_mul_of_nonneg_left (var_pt hρ hb hcov f hx) (cut_nonneg _ _)
    _ = ∫ g, b g * ∫ x, cut (n := n) r x * dd f x g ∂haar ∂haar := by
        simp only [← integral_const_mul]
        rw [swap_cc (cc_cut r) hb (cont_dd f)]
        simp only [mul_left_comm]
    _ ≤ ∫ g, b g * ε ∂haar := by
        refine integral_mono (hb.mul_right (cont_dd' r f)).int (hb.int.mul_const _) fun g ↦ ?_
        by_cases hg : b g = 0
        · simp [hg]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hε g hg)) (hb0 g)
        have := J_le_mean r (f := prod (shift g f - f) (shift g f - f))
          fun _ _ ↦ mul_self_nonneg _
        rwa [J_eq] at this
    _ = _ := integral_mul_const _ _

end Lt

end

end DirectPart.K
