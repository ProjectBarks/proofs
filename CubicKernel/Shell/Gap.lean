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

public import CubicKernel.Base
public import CubicKernel.Shell.Conv

@[expose] public section

/-! # A qualitative gap on mean-zero sections -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open MeasureTheory Filter Topology Finset

/-- A bump that is constant on `ball r`. -/
def plat (r : ℝ) (g : GR) : ℝ := min (tent (r + 1) g) 1

theorem plat_eq {r : ℝ} {g : GR} (h : g ∈ ball r) : plat r g = 1 := by
  have h' : nrm g ≤ r := h
  exact min_eq_right (le_max_of_le_left (by linarith))

theorem plat_nonneg (r : ℝ) (g : GR) : 0 ≤ plat r g := le_min (tent_nonneg _ _) zero_le_one

theorem cc_plat (r : ℝ) : Cc (plat r) :=
  ⟨(cont_tent _).min continuous_const, r + 1, fun g h ↦ tent_supp fun h0 ↦ h (by simp [plat, h0])⟩

namespace Lat

variable {Γ : Type} [Group Γ] {Λ : Lat Γ} {Q : Type} [Group Q] {pr : Γ →* Q} [Fintype Q]

/-- Total volume. -/
def vol (Λ : Lat Γ) (Q : Type) [Fintype Q] : ℝ := Fintype.card Q * Λ.I fun _ ↦ 1

theorem vol_pos' : 0 < vol Λ Q := mul_pos (by exact_mod_cast Fintype.card_pos) Λ.vol_pos

/-- A constant section. -/
def cst (c : ℝ) : Λ.sec pr := ⟨fun _ _ ↦ c, fun _ ↦ continuous_const, fun _ _ _ ↦ rfl⟩

theorem I_fsum_const (c : ℝ) : Λ.I (fsum fun _ (_ : Q) ↦ c) = c * vol Λ Q := by
  have : (fsum fun _ (_ : Q) ↦ c) = fun _ ↦ c * Fintype.card Q := by
    funext x; simp [fsum, mul_comm]
  rw [this, I_const, vol]; ring

theorem mean_cst (c : ℝ) : mean (cst c : Λ.sec pr) = c * vol Λ Q := I_fsum_const c

theorem sip_cst (c : ℝ) (f : Λ.sec pr) : sip (cst c) f = c * mean f := by
  rw [sip, mean, ← I_cmul]; congr 1; funext x; simp [fsum, cst, mul_sum]

theorem exists_bump (hpr : Function.Surjective pr) :
    ∃ (b : GR → ℝ) (c : ℝ), Cc b ∧ (∀ g, 0 ≤ b g) ∧ ∫ g, b g ∂haar = 1 ∧ 0 < c ∧
      ∀ (f : Λ.sec pr), (∀ x q, 0 ≤ f.1 x q) → ∀ x, Λ.chi x ≠ 0 → ∀ q,
        c * mean f ≤ cv b (fun y ↦ f.1 y q) x := by
  choose ρ hρ using hpr
  obtain ⟨r1, h1⟩ := exists_ball_inv (Λ.R + 1)
  obtain ⟨R, hR⟩ := Finite.exists_le fun q ↦ nrm (Λ.ι (ρ q))⁻¹
  obtain ⟨r2, h2⟩ := exists_ball_mul R (Λ.R + 1)
  obtain ⟨r3, h3⟩ := exists_ball_mul r1 r2
  set r := max r3 0
  have hpos : 0 < ∫ g, plat r g ∂haar :=
    (cc_plat r).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (cc_plat r).hasSupp
      (plat_nonneg r) (x := 1) (by rw [plat_eq (show nrm 1 ≤ r by rw [nrm_one]; exact le_max_right _ _)]; simp)
  set s := (∫ g, plat r g ∂haar)⁻¹
  have hs : 0 < s := inv_pos.2 hpos
  have hb : Cc fun g ↦ s * plat r g := (cc_plat r).mul_left continuous_const
  refine ⟨_, s, hb, fun g ↦ mul_nonneg hs.le (plat_nonneg _ _), ?_, hs, fun f hf x hx q ↦
    cv_ge hb (fun g ↦ mul_nonneg hs.le (plat_nonneg _ _)) ρ hρ (fun x y q hx hy ↦ ?_) f hf hx q⟩
  · rw [integral_const_mul]; exact inv_mul_cancel₀ hpos.ne'
  · rw [plat_eq (le_trans (α := ℝ) (h3 _ (h1 _ (Λ.chi_supp hx)) _
      (h2 _ (hR q) _ (Λ.chi_supp hy))) (le_max_left _ _)), mul_one]

theorem cv_comb {b f : GR → ℝ} (hb : Cc b) (hb1 : ∫ g, b g ∂haar = 1) (hf : Continuous f)
    (x : GR) (t : ℝ) : cv b (fun y ↦ (t - f y) * (t - f y)) x =
      t * t - 2 * t * cv b f x + cv b (fun y ↦ f y * f y) x := by
  have i1 := hb.int.mul_const (t * t)
  have i2 := (int_cv hb hf x).const_mul (2 * t)
  have i3 := int_cv hb (f := fun y ↦ f y * f y) (hf.mul hf) x
  have e : ∀ g, b g * ((t - f (x * g)) * (t - f (x * g))) =
      b g * (t * t) - 2 * t * (b g * f (x * g)) + b g * (f (x * g) * f (x * g)) := fun g ↦ by ring
  simp only [cv, e]
  rw [integral_add (i1.sub' i2) i3, integral_sub i1 i2, integral_mul_const, hb1,
    integral_const_mul, one_mul]

/-- Pointwise contraction inequality. -/
theorem pt_gap {b : GR → ℝ} (hb : Cc b) (hb1 : ∫ g, b g ∂haar = 1) {c : ℝ}
    (hc : ∀ (f : Λ.sec pr), (∀ x q, 0 ≤ f.1 x q) → ∀ x, Λ.chi x ≠ 0 → ∀ q,
        c * mean f ≤ cv b (fun y ↦ f.1 y q) x)
    (f : Λ.sec pr) (hf : mean f = 0) {x : GR} (hx : Λ.chi x ≠ 0) (q : Q) :
    2 * (f.1 x q * cv b (fun y ↦ f.1 y q) x) ≤ (1 - c * vol Λ Q) * (f.1 x q * f.1 x q) +
      (cv b (fun y ↦ f.1 y q * f.1 y q) x - c * mean (sq f)) := by
  set t := f.1 x q
  have h := hc (sq (cst t - f)) (fun _ _ ↦ mul_self_nonneg _) x hx q
  change _ ≤ cv b (fun y ↦ (t - f.1 y q) * (t - f.1 y q)) x at h
  rw [cv_comb hb hb1 (sec_cont f q)] at h
  have e : mean (sq (cst t - f)) = t * t * vol Λ Q + mean (sq f) := by
    have : mean (sq (cst t - f)) = sip (cst t - f) (cst t - f) := rfl
    rw [this, ← rep_ip]
    change (rep Λ pr).n2 _ = _
    rw [Rep.n2_sub, rep_ip, sip_cst, hf]
    change sip (cst t) (cst t) + _ - _ = _
    rw [sip_cst, mean_cst]; change _ + mean (sq f) - _ = _; ring
  rw [e] at h
  linarith

theorem I_lin {u v w : GR → ℝ} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (A B C : ℝ) (h : ∀ x, Λ.chi x ≠ 0 → A * u x ≤ B * v x + (w x - C)) :
    A * Λ.I u ≤ B * Λ.I v + (Λ.I w - C * Λ.I fun _ ↦ 1) := by
  have h1 : Continuous fun x ↦ A * u x := continuous_const.mul hu
  have h2 : Continuous fun x ↦ B * v x := continuous_const.mul hv
  have h3 : Continuous fun x ↦ w x - C := hw.sub continuous_const
  rw [← I_cmul, ← I_cmul, ← I_const, ← Λ.I_sub hw continuous_const, ← Λ.I_add h2 h3]
  exact Λ.I_mono h1 (h2.add h3) h

theorem gap_le {b : GR → ℝ} (hb : Cc b) (hb1 : ∫ g, b g ∂haar = 1) {c : ℝ}
    (hc : ∀ (f : Λ.sec pr), (∀ x q, 0 ≤ f.1 x q) → ∀ x, Λ.chi x ≠ 0 → ∀ q,
        c * mean f ≤ cv b (fun y ↦ f.1 y q) x)
    (f : Λ.sec pr) (hf : mean f = 0) :
    sip f (cvs hb f) ≤ (1 - c * vol Λ Q) * sip f f := by
  have h := I_lin (Λ := Λ) (cont_prod f (cvs hb f)) (cont_prod f f)
    (cont_fsum (sec_cont (cvs hb (sq f)))) 2 (1 - c * vol Λ Q)
    (c * (Fintype.card Q * mean (sq f))) fun x hx ↦ by
      have := sum_le_sum fun q (_ : q ∈ univ) ↦ pt_gap hb hb1 hc f hf hx q
      simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul] at this
      exact this
  change 2 * sip f (cvs hb f) ≤ _ * sip f f + (mean (cvs hb (sq f)) - _) at h
  rw [mean_cvs hb hb1] at h
  change _ ≤ _ + (sip f f - _ * (_ * sip f f) * _) at h
  unfold vol at h ⊢
  linarith

/-- Almost invariant mean-zero sections are small. -/
theorem exists_gap (hpr : Function.Surjective pr) : ∃ (K : Set GR) (C : ℝ), IsCompact K ∧
    ∀ (f : Λ.sec pr) (ε : ℝ), mean f = 0 → (∀ g ∈ K, (rep Λ pr).dsp g f ≤ ε) →
      (rep Λ pr).n2 f ≤ C * ε := by
  obtain ⟨b, c, hb, hb0, hb1, hc0, hc⟩ := exists_bump (Λ := Λ) hpr
  obtain ⟨r, hr⟩ := hb.supp
  have hθ : 0 < c * vol Λ Q := mul_pos hc0 vol_pos'
  refine ⟨ball r, 1 / (2 * (c * vol Λ Q)), isCompact_ball r, fun f ε hf hε ↦ ?_⟩
  have hcont : Continuous fun g ↦ sip f (shift g f) :=
    (cont_rep f f).congr fun g ↦ (rep Λ pr).symm _ _
  have h1 : ∫ g, b g * (sip f f - ε / 2) ∂haar ≤ ∫ g, b g * sip f (shift g f) ∂haar := by
    refine integral_mono (hb.int.mul_const _) (hb.mul_right hcont).int fun g ↦ ?_
    by_cases hg : b g = 0
    · simp [hg]
    refine mul_le_mul_of_nonneg_left ?_ (hb0 g)
    have := hε g (hr g hg)
    rw [Rep.dsp_eq, (rep Λ pr).symm] at this
    change 2 * sip f f - 2 * sip f (shift g f) ≤ ε at this
    linarith
  rw [integral_mul_const, hb1, one_mul, ← sip_cvs hb] at h1
  have h2 := gap_le hb hb1 hc f hf
  change sip f f ≤ _
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end Lat

end

end CubicKernel.Core.Sh
