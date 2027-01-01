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
public import CubicKernel.Shell.Mix

@[expose] public section

/-! # The measure on the lattice and its equidistribution -/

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

theorem ker_nonneg {a : GR → ℝ} (ha : ∀ x, 0 ≤ a x) (m z : GR) : 0 ≤ ker a m z :=
  integral_nonneg fun x ↦ mul_nonneg (ha _) (ha _)

theorem kavg_nonneg {a : GR → ℝ} (ha : ∀ x, 0 ≤ a x) (X : ℝ) (z : GR) : 0 ≤ kavg a X z :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ker_nonneg ha _ _)

open Classical in
/-- Indicator of a set. -/
def ind {Q : Type*} (A : Set Q) (q : Q) : ℝ := if q ∈ A then 1 else 0

theorem ind_mem {Q : Type*} {A : Set Q} {q : Q} (h : q ∈ A) : ind A q = 1 := if_pos h
theorem ind_not {Q : Type*} {A : Set Q} {q : Q} (h : q ∉ A) : ind A q = 0 := if_neg h
theorem ind_nonneg {Q : Type*} (A : Set Q) (q : Q) : 0 ≤ ind A q := by
  unfold ind; split_ifs <;> simp
theorem ind_le {Q : Type*} (A : Set Q) (q : Q) : ind A q ≤ 1 := by
  unfold ind; split_ifs <;> simp

theorem sum_ind {Q : Type} [Fintype Q] (A : Set Q) : ∑ q, ind A q = Nat.card A := by
  classical
  simp [ind, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_ind_one {Q : Type} [Group Q] [Fintype Q] (c : Q → ℝ) (p : Q) :
    ∑ q, ind {1} q * c (q * p) = c p := by
  rw [Fintype.sum_eq_single 1 fun q hq ↦ by rw [ind_not hq, zero_mul], ind_mem rfl, one_mul,
    one_mul]

theorem mass_eq {Γ : Type*} (μ : Γ →₀ ℝ) (A : Set Γ) {T : Finset Γ} (hT : μ.support ⊆ T) :
    mass μ A = ∑ g ∈ T, ind A g * μ g := by
  classical
  rw [← sum_subset hT fun g _ hg ↦ by simp [Finsupp.notMem_support_iff.1 hg]]
  exact sum_congr rfl fun g _ ↦ by unfold ind; split_ifs <;> simp

theorem sum_le_mass {Γ : Type*} (μ : Γ →₀ ℝ) (hμ : ∀ g, 0 ≤ μ g) {A : Set Γ} (T : Finset Γ)
    (hT : ∀ g ∈ T, g ∈ A) : ∑ g ∈ T, μ g ≤ mass μ A := by
  classical
  rw [mass_eq μ A (subset_union_left (s₂ := T))]
  calc ∑ g ∈ T, μ g = ∑ g ∈ T, ind A g * μ g := sum_congr rfl fun g hg ↦ by
        rw [ind_mem (hT g hg), one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_right fun g _ _ ↦
        mul_nonneg (ind_nonneg _ _) (hμ g)

namespace Lat

variable {Γ : Type} [Group Γ] (Λ : Lat Γ) {a : GR → ℝ}

theorem exists_suppX (ha : Cc a) (X : ℝ) : ∃ T : Finset Γ, ∀ i < mX X ^ 2, ∀ j < mX X ^ 2,
    ∀ γ, γ ∉ T → ∀ x, a x * a ((Λ.ι γ)⁻¹ * x * mm X i j) = 0 := by
  classical
  choose T hT using fun p : ℕ × ℕ ↦ Λ.exists_supp ha (mm X p.1 p.2)
  exact ⟨(range (mX X ^ 2) ×ˢ range (mX X ^ 2)).biUnion T, fun i hi j hj γ hγ ↦
    hT (i, j) γ fun h ↦ hγ (mem_biUnion.2 ⟨(i, j), by simp [hi, hj], h⟩)⟩

/-- The support of the measure. -/
def suppX (ha : Cc a) (X : ℝ) : Finset Γ := (Λ.exists_suppX ha X).choose

theorem suppX_spec (ha : Cc a) (X : ℝ) : ∀ i < mX X ^ 2, ∀ j < mX X ^ 2,
    ∀ γ, γ ∉ Λ.suppX ha X → ∀ x, a x * a ((Λ.ι γ)⁻¹ * x * mm X i j) = 0 :=
  (Λ.exists_suppX ha X).choose_spec

/-- Normalizing constant. -/
def kap (a : GR → ℝ) : ℝ := (Λ.I fun _ ↦ 1) / (∫ x, a x ∂haar) ^ 2

/-- The measure on the lattice. -/
def mu (ha : Cc a) (X : ℝ) : Γ →₀ ℝ :=
  Finsupp.onFinset (Λ.suppX ha X) (fun γ ↦ Λ.kap a * kavg a X (Λ.ι γ)) fun γ h ↦ by
    by_contra hγ
    refine h (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (sum_eq_zero fun i hi ↦
      sum_eq_zero fun j hj ↦ ?_)))
    simp [ker, Λ.suppX_spec ha X i (mem_range.1 hi) j (mem_range.1 hj) γ hγ]

theorem mu_apply (ha : Cc a) (X : ℝ) (γ : Γ) : Λ.mu ha X γ = Λ.kap a * kavg a X (Λ.ι γ) := rfl

variable {Λ} {Q : Type} [Group Q] {pr : Γ →* Q} [Fintype Q]

theorem sip_psec_le (ha : Cc a) (ha0 : ∀ x, 0 ≤ a x) {c : Q → ℝ} (h0 : ∀ q, 0 ≤ c q)
    (h1 : ∀ q, c q ≤ 1) : sip (Λ.psec pr c ha) (Λ.psec pr c ha) ≤
      Fintype.card Q * ∫ y, a y * Λ.per a y ∂haar := by
  rw [sip_psec, ← integral_const_mul]
  have hp : ∀ y q, Λ.pfun pr c a y q ≤ Λ.per a y := fun y q ↦ by
    obtain ⟨T, hT⟩ := Λ.exists_fin ha (nrm y)
    have hT := hT y (le_refl (nrm y))
    rw [pfun_eq hT, Λ.per_eq hT]
    exact sum_le_sum fun γ _ ↦ mul_le_of_le_one_left (ha0 _) (h1 _)
  refine integral_mono (ha.mul_right (continuous_finsetSum _ fun q _ ↦
    continuous_const.mul (sec_cont _ q))).int
    ((ha.mul_right (Λ.cont_per ha)).int.const_mul _) fun y ↦ ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (ha0 y)
  simpa using sum_le_card_nsmul univ (fun q ↦ c q * (Λ.psec pr c ha).1 y q) (Λ.per a y)
    fun q _ ↦ (mul_le_of_le_one_left (finsum_nonneg fun γ ↦ mul_nonneg (h0 _) (ha0 _))
      (h1 q)).trans (hp y q)

theorem sum_kavg (ha : Cc a) {X : ℝ} (hX : 16 ≤ X) (hpr : Function.Surjective pr) (Ev : Set Q) :
    ∑ γ ∈ Λ.suppX ha X, ind Ev (pr γ) * kavg a X (Λ.ι γ) ≤
      (∫ x, a x ∂haar) * (Nat.card Ev * ∫ x, a x ∂haar) / vol Λ Q +
      (sip (Λ.psec pr (ind {1}) ha) (Λ.psec pr (ind {1}) ha) +
        sip (Λ.psec pr (ind Ev) ha) (Λ.psec pr (ind Ev) ha)) / mX X := by
  obtain ⟨K, C, hK, hC⟩ := exists_gap (Λ := Λ) hpr
  set f := Λ.psec pr (ind {1}) ha
  set h := Λ.psec pr (ind Ev) ha
  have hcont : ∀ x y, Continuous fun g ↦ (rep0 Λ pr).ip ((rep0 Λ pr).act g x) y :=
    fun x y ↦ cont_rep x.1 y.1
  have hd := Rep.decayX (R := rep0 Λ pr) hcont hK (fun y ε _ ↦ hC y.1 ε y.2) hX (cen h) (cen f)
  have e : ∀ i ∈ range (mX X ^ 2), ∀ j ∈ range (mX X ^ 2),
      ∑ γ ∈ Λ.suppX ha X, ind Ev (pr γ) * ker a (mm X i j) (Λ.ι γ) =
        mean f * mean h / vol Λ Q + (rep0 Λ pr).ip (cen f) ((rep0 Λ pr).act (mm X i j) (cen h)) :=
    fun i hi j hj ↦ by
      refine Eq.trans ?_ ((sip_psec_shift (pr := pr) (ind {1}) (ind Ev) ha _ (Λ.suppX_spec ha X i
        (mem_range.1 hi) j (mem_range.1 hj))).symm.trans (sip_split f h _))
      exact sum_congr rfl fun γ _ ↦ by rw [sum_ind_one]
  have hm := (mX_spec hX).1
  have e2 : ∑ γ ∈ Λ.suppX ha X, ind Ev (pr γ) * kavg a X (Λ.ι γ) =
      ((mX X ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * ∑ i ∈ range (mX X ^ 2), ∑ j ∈ range (mX X ^ 2),
        ∑ γ ∈ Λ.suppX ha X, ind Ev (pr γ) * ker a (mm X i j) (Λ.ι γ) := by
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
  change sip (cen h).1 (cen h).1 + sip (cen f).1 (cen f).1 ≤ _
  linarith [n2_cen_le f, n2_cen_le h]

end Lat

end

end CubicKernel.Core.Sh
