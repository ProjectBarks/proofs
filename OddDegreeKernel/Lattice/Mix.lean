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

public import OddDegreeKernel.Lattice.Atom
public import OddDegreeKernel.Shell.Equi
import all OddDegreeKernel.Lattice.Atom
import all OddDegreeKernel.Shell.Equi

/-! # Equidistribution of the averaged kernel on SLₙ(ℤ) -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

noncomputable section

open MeasureTheory Filter Topology Finset LayerPart.Sh
variable {n : ℕ}

namespace Lt

theorem exists_suppF {Φ : Flow (GR n)} (T : Shift Φ) {a : GR n → ℝ} (ha : Cc a) :
    ∃ U : Finset (GZ n), ∀ i < T.m ^ 2, ∀ j < T.m ^ 2,
    ∀ γ, γ ∉ U → ∀ x, a x * a ((lat (n := n).ι γ)⁻¹ * x * T.mm i j) = 0 := by
  classical
  choose U hT using fun p : ℕ × ℕ ↦ (lat (n := n)).exists_supp ha (T.mm p.1 p.2)
  exact ⟨(range (T.m ^ 2) ×ˢ range (T.m ^ 2)).biUnion U, fun i hi j hj γ hγ ↦
    hT (i, j) γ fun h ↦ hγ (mem_biUnion.2 ⟨(i, j), by simp [hi, hj], h⟩)⟩

variable {a : (GR n) → ℝ} {Q : Type} [Group Q] {pr : (GZ n) →* Q} [Fintype Q]

/-- Subtract the mean. -/
def cen (f : (lat (n := n)).sec pr) : (lat (n := n)).sec pr := f - cst (mean f / vol (lat (n := n)) Q)

theorem mean_cen (f : (lat (n := n)).sec pr) : mean (cen f) = 0 := by
  rw [cen, mean_sub, mean_cst, div_mul_cancel₀ _ vol_pos'.ne', sub_self]

theorem sip_sub_sub (f h k l : (lat (n := n)).sec pr) :
    sip (f - k) (h - l) = sip f h - sip f l - sip k h + sip k l := by
  change (rep (lat (n := n)) pr).ip (f - k) (h - l) = (rep (lat (n := n)) pr).ip f h - (rep (lat (n := n)) pr).ip f l -
    (rep (lat (n := n)) pr).ip k h + (rep (lat (n := n)) pr).ip k l
  simp only [map_sub, LinearMap.sub_apply]; ring

theorem sip_comm (f h : (lat (n := n)).sec pr) : sip f h = sip h f := (rep (lat (n := n)) pr).symm f h

theorem shift_one (f : (lat (n := n)).sec pr) : shift 1 f = f :=
  Subtype.ext (funext fun x ↦ congrArg f.1 (mul_one x))

theorem sip_split (f h : (lat (n := n)).sec pr) (g : (GR n)) :
    sip f (shift g h) = mean f * mean h / vol (lat (n := n)) Q + sip (cen f) (shift g (cen h)) := by
  change _ = _ + sip (f - cst (mean f / vol (lat (n := n)) Q)) (shift g (h - cst (mean h / vol (lat (n := n)) Q)))
  rw [map_sub, show ∀ c, shift g (cst c : (lat (n := n)).sec pr) = cst c from fun _ ↦ rfl]
  rw [sip_sub_sub, sip_comm f (cst _), sip_cst, sip_cst, sip_cst, mean_shift, mean_cst]
  have hv := (vol_pos' (Λ := lat (n := n)) (Q := Q)).ne'
  field_simp; ring

theorem n2_cen_le (f : (lat (n := n)).sec pr) : sip (cen f) (cen f) ≤ sip f f := by
  have := sip_split f f 1
  rw [shift_one, shift_one] at this
  have : 0 ≤ mean f * mean f / vol (lat (n := n)) Q := div_nonneg (mul_self_nonneg _) vol_pos'.le
  linarith

theorem sip_psec_le (ha : Cc a) (ha0 : ∀ x, 0 ≤ a x) {c : Q → ℝ} (h0 : ∀ q, 0 ≤ c q)
    (h1 : ∀ q, c q ≤ 1) {M : ℝ} (hM : ∀ y, a y ≠ 0 → (lat (n := n)).per a y ≤ M) :
    sip (lat (n := n).psec pr c ha) (lat (n := n).psec pr c ha) ≤ Fintype.card Q * M * ∫ y, a y ∂haar := by
  rw [sip_psec, ← integral_const_mul]
  have hp : ∀ y q, (lat (n := n)).pfun pr c a y q ≤ (lat (n := n)).per a y := fun y q ↦ by
    obtain ⟨T, hT⟩ := (lat (n := n)).fin_at ha y
    rw [pfun_eq hT, (lat (n := n)).per_eq hT]
    exact sum_le_sum fun γ _ ↦ mul_le_of_le_one_left (ha0 _) (h1 _)
  refine integral_mono (ha.mul_right (continuous_finsetSum _ fun q _ ↦
    continuous_const.mul (sec_cont _ q))).int (ha.int.const_mul _) fun y ↦ ?_
  by_cases hy : a y = 0
  · simp [hy]
  rw [mul_comm _ (a y)]
  refine mul_le_mul_of_nonneg_left ?_ (ha0 y)
  simpa using sum_le_card_nsmul univ (fun q ↦ c q * (lat (n := n).psec pr c ha).1 y q) M
    fun q _ ↦ (mul_le_of_le_one_left (finsum_nonneg fun γ ↦ mul_nonneg (h0 _) (ha0 _))
      (h1 q)).trans ((hp y q).trans (hM y hy))

theorem sum_kavg {Φ : Flow (GR n)} (T : Shift Φ) (ha : Cc a) (hpr : Function.Surjective pr)
    (Ev : Set Q) {U : Finset (GZ n)} (hT : ∀ i < T.m ^ 2, ∀ j < T.m ^ 2,
      ∀ γ, γ ∉ U → ∀ x, a x * a ((lat (n := n).ι γ)⁻¹ * x * T.mm i j) = 0) :
    ∑ γ ∈ U, ind Ev (pr γ) * kavg T a (lat (n := n).ι γ) ≤
      (∫ x, a x ∂haar) * (Nat.card Ev * ∫ x, a x ∂haar) / vol (lat (n := n)) Q +
      (sip (lat (n := n).psec pr (ind {1}) ha) (lat (n := n).psec pr (ind {1}) ha) +
        sip (lat (n := n).psec pr (ind Ev) ha) (lat (n := n).psec pr (ind Ev) ha)) / T.m := by
  set f := (lat (n := n)).psec pr (ind {1}) ha
  set h := (lat (n := n)).psec pr (ind Ev) ha
  have hd := Rep.decayS (R := rep (lat (n := n)) pr) T cont_rep (cen h) (cen f)
    (no_atom Φ hpr _ (mean_cen f))
  unfold kavg
  rw [sum_avg2, avg2_congr (g := fun i j ↦ mean f * mean h / vol (lat (n := n)) Q +
    (rep (lat (n := n)) pr).ip (cen f) ((rep (lat (n := n)) pr).act (T.mm i j) (cen h))) fun i hi j hj ↦ ?_,
    avg2_add, avg2_const (pow_pos T.pos 2)]
  · have hf : mean f = ∫ x, a x ∂haar := by rw [mean_psec, sum_ind]; simp
    have hh : mean h = Nat.card Ev * ∫ x, a x ∂haar := by rw [mean_psec, sum_ind]
    rw [hf, hh]
    refine add_le_add le_rfl (hd.trans ?_)
    gcongr ?_ / _
    change sip (cen h) (cen h) + sip (cen f) (cen f) ≤ _
    linarith [n2_cen_le f, n2_cen_le h]
  · refine Eq.trans ?_ ((sip_psec_shift (pr := pr) (ind {1}) (ind Ev) ha _
      (hT i hi j hj)).symm.trans (sip_split f h _))
    exact sum_congr rfl fun γ _ ↦ by rw [sum_ind_one]

end Lt

end

end DirectPart.K
