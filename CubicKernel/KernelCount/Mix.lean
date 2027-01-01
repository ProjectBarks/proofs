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
public import CubicKernel.KernelCount.Atom

@[expose] public section

/-! # Equidistribution of the averaged kernel on SL3(Z) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open MeasureTheory Filter Topology Finset CubicKernel.Core.Sh

namespace Lat

theorem exists_suppX {a : GR → ℝ} (ha : Cc a) (X : ℝ) : ∃ T : Finset GZ, ∀ i < mX X ^ 2,
    ∀ j < mX X ^ 2, ∀ γ, γ ∉ T → ∀ x, a x * a ((lat.ι γ)⁻¹ * x * mm X i j) = 0 := by
  classical
  choose T hT using fun p : ℕ × ℕ ↦ lat.exists_supp ha (mm X p.1 p.2)
  exact ⟨(range (mX X ^ 2) ×ˢ range (mX X ^ 2)).biUnion T, fun i hi j hj γ hγ ↦
    hT (i, j) γ fun h ↦ hγ (mem_biUnion.2 ⟨(i, j), by simp [hi, hj], h⟩)⟩

variable {a : GR → ℝ} {Q : Type} [Group Q] {pr : GZ →* Q} [Fintype Q]

/-- Subtract the mean. -/
def cen (f : lat.sec pr) : lat.sec pr := f - cst (mean f / vol lat Q)

theorem mean_cen (f : lat.sec pr) : mean (cen f) = 0 := by
  rw [cen, mean_sub, mean_cst, div_mul_cancel₀ _ vol_pos'.ne', sub_self]

theorem sip_sub_sub (f h k l : lat.sec pr) :
    sip (f - k) (h - l) = sip f h - sip f l - sip k h + sip k l := (rep lat pr).ip_sub_sub f h k l

theorem sip_comm (f h : lat.sec pr) : sip f h = sip h f := (rep lat pr).symm f h

theorem shift_one (f : lat.sec pr) : shift 1 f = f :=
  Subtype.ext (funext fun x ↦ congrArg f.1 (mul_one x))

theorem sip_split (f h : lat.sec pr) (g : GR) :
    sip f (shift g h) = mean f * mean h / vol lat Q + sip (cen f) (shift g (cen h)) := by
  change _ = _ + sip (f - cst (mean f / vol lat Q)) (shift g (h - cst (mean h / vol lat Q)))
  rw [map_sub, show ∀ c, shift g (cst c : lat.sec pr) = cst c from fun _ ↦ rfl]
  rw [sip_sub_sub, sip_comm f (cst _), sip_cst, sip_cst, sip_cst, mean_shift, mean_cst]
  have hv := (vol_pos' (Λ := lat) (Q := Q)).ne'
  field_simp; ring

theorem n2_cen_le (f : lat.sec pr) : sip (cen f) (cen f) ≤ sip f f := by
  have := sip_split f f 1
  rw [shift_one, shift_one] at this
  have : 0 ≤ mean f * mean f / vol lat Q := div_nonneg (mul_self_nonneg _) vol_pos'.le
  linarith

theorem sip_psec_le (ha : Cc a) (ha0 : ∀ x, 0 ≤ a x) {c : Q → ℝ} (h0 : ∀ q, 0 ≤ c q)
    (h1 : ∀ q, c q ≤ 1) {M : ℝ} (hM : ∀ y, a y ≠ 0 → lat.per a y ≤ M) :
    sip (lat.psec pr c ha) (lat.psec pr c ha) ≤ Fintype.card Q * M * ∫ y, a y ∂haar := by
  rw [sip_psec, ← integral_const_mul]
  have hp : ∀ y q, lat.pfun pr c a y q ≤ lat.per a y := fun y q ↦ by
    obtain ⟨T, hT⟩ := lat.fin_at ha y
    rw [pfun_eq hT, lat.per_eq hT]
    exact sum_le_sum fun γ _ ↦ mul_le_of_le_one_left (ha0 _) (h1 _)
  refine integral_mono (ha.mul_right (continuous_finsetSum _ fun q _ ↦
    continuous_const.mul (sec_cont _ q))).int (ha.int.const_mul _) fun y ↦ ?_
  by_cases hy : a y = 0
  · simp [hy]
  rw [mul_comm _ (a y)]
  refine mul_le_mul_of_nonneg_left ?_ (ha0 y)
  simpa using sum_le_card_nsmul univ (fun q ↦ c q * (lat.psec pr c ha).1 y q) M
    fun q _ ↦ (mul_le_of_le_one_left (finsum_nonneg fun γ ↦ mul_nonneg (h0 _) (ha0 _))
      (h1 q)).trans ((hp y q).trans (hM y hy))

theorem sum_kavg (ha : Cc a) {X : ℝ} (hX : 16 ≤ X) (hpr : Function.Surjective pr) (Ev : Set Q)
    {T : Finset GZ} (hT : ∀ i < mX X ^ 2, ∀ j < mX X ^ 2,
      ∀ γ, γ ∉ T → ∀ x, a x * a ((lat.ι γ)⁻¹ * x * mm X i j) = 0) :
    ∑ γ ∈ T, ind Ev (pr γ) * kavg a X (lat.ι γ) ≤
      (∫ x, a x ∂haar) * (Nat.card Ev * ∫ x, a x ∂haar) / vol lat Q +
      (sip (lat.psec pr (ind {1}) ha) (lat.psec pr (ind {1}) ha) +
        sip (lat.psec pr (ind Ev) ha) (lat.psec pr (ind Ev) ha)) / mX X := by
  set f := lat.psec pr (ind {1}) ha
  set h := lat.psec pr (ind Ev) ha
  have hd := decayX' (R := rep lat pr) cont_rep hX (cen h) (cen f) (no_atom hpr _ (mean_cen f))
  have e : ∀ i ∈ range (mX X ^ 2), ∀ j ∈ range (mX X ^ 2),
      ∑ γ ∈ T, ind Ev (pr γ) * ker a (mm X i j) (lat.ι γ) =
        mean f * mean h / vol lat Q + (rep lat pr).ip (cen f) ((rep lat pr).act (mm X i j) (cen h)) :=
    fun i hi j hj ↦ by
      refine Eq.trans ?_ ((sip_psec_shift (pr := pr) (ind {1}) (ind Ev) ha _ (hT i
        (mem_range.1 hi) j (mem_range.1 hj))).symm.trans (sip_split f h _))
      exact sum_congr rfl fun γ _ ↦ by rw [sum_ind_one]
  have hm := (mX_spec hX).1
  have e2 : ∑ γ ∈ T, ind Ev (pr γ) * kavg a X (lat.ι γ) =
      ((mX X ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * ∑ i ∈ range (mX X ^ 2), ∑ j ∈ range (mX X ^ 2),
        ∑ γ ∈ T, ind Ev (pr γ) * ker a (mm X i j) (lat.ι γ) := by
    simp only [kavg, mul_sum, mul_left_comm (ind Ev _)]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_comm
  rw [e2, sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ e i hi j hj,
    avg_split (by positivity)]
  have hf : mean f = ∫ x, a x ∂haar := by rw [mean_psec, sum_ind]; simp
  have hh : mean h = Nat.card Ev * ∫ x, a x ∂haar := by rw [mean_psec, sum_ind]
  rw [hf, hh]
  refine add_le_add le_rfl (hd.trans ?_)
  gcongr ?_ / _
  change sip (cen h) (cen h) + sip (cen f) (cen f) ≤ _
  linarith [n2_cen_le f, n2_cen_le h]

end Lat

end

end CubicKernel.Core.BB
