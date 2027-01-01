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
public import CubicKernel.Shell.Shears
public import CubicKernel.Shell.Gap
public import CubicKernel.Shell.Per

@[expose] public section

/-! # Equidistribution of the averaged kernel -/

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

/-- The `i`-th and `j`-th shifted element. -/
def mm (X : ℝ) (i j : ℕ) : GR := (sh₁ (sh (mX X) j))⁻¹ * dX X * sh₀ (sh (mX X) i)

/-- The averaged kernel. -/
def kavg (a : GR → ℝ) (X : ℝ) (z : GR) : ℝ :=
  ((mX X ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * ∑ i ∈ range (mX X ^ 2), ∑ j ∈ range (mX X ^ 2), ker a (mm X i j) z

namespace Rep
variable {G E : Type} [Group G] [AddCommGroup E] [Module ℝ E] (R : Rep G E)

/-- Restriction to an invariant subspace. -/
def sub (W : Submodule ℝ E) (hW : ∀ g, ∀ x ∈ W, R.act g x ∈ W) : Rep G W where
  ip := R.ip.compl₁₂ W.subtype W.subtype
  symm x y := R.symm x y
  nonneg x := R.nonneg x
  act := ⟨⟨fun g ↦ (R.act g).restrict (hW g), LinearMap.ext fun x ↦ Subtype.ext (R.act_one x)⟩,
    fun g h ↦ LinearMap.ext fun x ↦ Subtype.ext (R.act_mul g h x)⟩
  inv g x y := R.inv g x y

theorem ip_avg (n : ℕ) (g : G) (u v : ℕ → E) :
    R.ip (R.act g (avg n u)) (avg n v) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, R.ip (R.act g (u i)) (v j) := by
  simp only [avg, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
    ← mul_sum]
  rw [sum_comm]; ring

theorem ip_sub_sub (f h k l : E) :
    R.ip (f - k) (h - l) = R.ip f h - R.ip f l - R.ip k h + R.ip k l := by
  simp only [map_sub, LinearMap.sub_apply]; ring

end Rep

namespace Lat

variable {Γ : Type} [Group Γ] {Λ : Lat Γ} {Q : Type} [Group Q] {pr : Γ →* Q} [Fintype Q]

/-- The mean as a linear map. -/
def meanL : Λ.sec pr →ₗ[ℝ] ℝ := ⟨⟨mean, mean_add⟩, mean_smul⟩

/-- The representation on mean-zero sections. -/
def rep0 (Λ : Lat Γ) (pr : Γ →* Q) : Rep GR (LinearMap.ker (meanL (Λ := Λ) (pr := pr))) :=
  (rep Λ pr).sub _ fun g x hx ↦ (mean_shift g x).trans hx

/-- Subtract the mean. -/
def cen (f : Λ.sec pr) : LinearMap.ker (meanL (Λ := Λ) (pr := pr)) :=
  ⟨f - cst (mean f / vol Λ Q), by
    change mean _ = 0
    have : mean (f - cst (mean f / vol Λ Q)) = mean f - mean (cst (mean f / vol Λ Q) : Λ.sec pr) :=
      map_sub meanL _ _
    rw [this, mean_cst, div_mul_cancel₀ _ vol_pos'.ne', sub_self]⟩

theorem sip_sub_sub (f h k l : Λ.sec pr) :
    sip (f - k) (h - l) = sip f h - sip f l - sip k h + sip k l := (rep Λ pr).ip_sub_sub f h k l

theorem sip_comm (f h : Λ.sec pr) : sip f h = sip h f := (rep Λ pr).symm f h

theorem shift_one (f : Λ.sec pr) : shift 1 f = f :=
  Subtype.ext (funext fun x ↦ congrArg f.1 (mul_one x))

theorem sip_split (f h : Λ.sec pr) (g : GR) :
    sip f (shift g h) = mean f * mean h / vol Λ Q + sip (cen f).1 (shift g (cen h).1) := by
  change _ = _ + sip (f - cst (mean f / vol Λ Q)) (shift g (h - cst (mean h / vol Λ Q)))
  rw [map_sub, show ∀ c, shift g (cst c : Λ.sec pr) = cst c from fun _ ↦ rfl]
  rw [sip_sub_sub, sip_comm f (cst _), sip_cst, sip_cst, sip_cst, mean_shift, mean_cst]
  have hv := (vol_pos' (Λ := Λ) (Q := Q)).ne'
  field_simp; ring

theorem n2_cen_le (f : Λ.sec pr) : sip (cen f).1 (cen f).1 ≤ sip f f := by
  have := sip_split f f 1
  rw [shift_one, shift_one] at this
  have : 0 ≤ mean f * mean f / vol Λ Q := div_nonneg (mul_self_nonneg _) vol_pos'.le
  linarith

end Lat

theorem avg_split {n : ℕ} (hn : 0 < n) (k : ℝ) (F : ℕ → ℕ → ℝ) :
    (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, (k + F i j) =
      k + (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, F i j := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- Decay of the averaged coefficient. -/
theorem Rep.decayX {E : Type} [AddCommGroup E] [Module ℝ E] {R : Rep GR E}
    (hcont : ∀ x y, Continuous fun g ↦ R.ip (R.act g x) y) {K : Set GR} {C : ℝ}
    (hK : IsCompact K) (hC : ∀ y ε, 0 ≤ ε → (∀ g ∈ K, R.dsp g y ≤ ε) → R.n2 y ≤ C * ε)
    {X : ℝ} (hX : 16 ≤ X) (x y : E) :
    ((mX X ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * ∑ i ∈ range (mX X ^ 2), ∑ j ∈ range (mX X ^ 2),
      R.ip y (R.act (mm X i j) x) ≤ (R.n2 x + R.n2 y) / mX X := by
  obtain ⟨hm, -, hαβ⟩ := mX_spec hX
  have hd := Rep.decay shears (Rep.cont_res hcont) hm hαβ (by norm_num)
    (v_mul_dX (by linarith)) x y (Rep.sm_zero hcont hK hC y)
  rw [Rep.ip_avg] at hd
  refine le_trans (le_of_eq ?_) hd
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [R.symm, Rep.ip_act_act, ← Rep.act_mul]; rfl

end

end CubicKernel.Core.Sh
