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
public import CubicKernel.KernelCount.Per

@[expose] public section

/-! # Cutoffs exhausting the quotient -/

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

theorem plat_le (r : ℝ) (g : GR) : plat r g ≤ 1 := min_le_right _ _

theorem per_bdd {f : GR → ℝ} (hf : Cc f) {A : ℝ} (hA : ∀ x, |f x| ≤ A) :
    ∃ M, ∀ x, |lat.per f x| ≤ M := by
  obtain ⟨M, hM⟩ := Lat.pfun_bdd (Λ := lat) (pr := (1 : GZ →* Unit)) (c := fun _ ↦ 1)
    ⟨1, fun _ ↦ by simp⟩ hf
  exact ⟨M, fun x ↦ by simpa [Lat.pfun, Lat.per] using hM x ()⟩

theorem gd_per {f : GR → ℝ} (hf : Cc f) : Gd (lat.per f) :=
  ⟨lat.cont_per hf, (hf.cont.bounded_above_of_compact_support hf.hasSupp).elim fun _ h ↦
    per_bdd hf h⟩

/-- A cutoff whose periodization is at most one and equals one on `ball r`. -/
def cut (r : ℝ) (x : GR) : ℝ := plat r x / max (lat.per (plat r) x) 1

theorem cc_cut (r : ℝ) : Cc (cut r) :=
  ⟨(cc_plat r).cont.div ((lat.cont_per (cc_plat r)).max continuous_const) fun x ↦
    (lt_max_of_lt_right one_pos).ne', (cc_plat r).supp.imp fun _ h x hx ↦
      h x fun h0 ↦ hx (by simp [cut, h0])⟩

theorem cut_nonneg (r : ℝ) (x : GR) : 0 ≤ cut r x :=
  div_nonneg (plat_nonneg _ _) (le_max_of_le_right zero_le_one)

theorem cut_le (r : ℝ) (x : GR) : cut r x ≤ 1 :=
  (div_le_one (lt_max_of_lt_right one_pos)).2 ((plat_le _ _).trans (le_max_right _ _))

theorem per_cut (r : ℝ) (x : GR) :
    lat.per (cut r) x = lat.per (plat r) x / max (lat.per (plat r) x) 1 := by
  have : ∀ γ, cut r ((lat.ι γ)⁻¹ * x) =
      plat r ((lat.ι γ)⁻¹ * x) * (max (lat.per (plat r) x) 1)⁻¹ := fun γ ↦ by
    rw [cut, ← map_inv, Lat.per_inv, map_inv, div_eq_mul_inv]
  conv_lhs => rw [Lat.per]
  simp only [this]
  rw [← finsum_mul]; rfl

theorem per_cut_le (r : ℝ) (x : GR) : lat.per (cut r) x ≤ 1 := by
  rw [per_cut, div_le_one (lt_max_of_lt_right one_pos)]; exact le_max_left _ _

theorem per_cut_nonneg (r : ℝ) (x : GR) : 0 ≤ lat.per (cut r) x := lat.per_nonneg (cut_nonneg r) x

theorem le_per {f : GR → ℝ} (hf : Cc f) (h0 : ∀ x, 0 ≤ f x) (x : GR) : f x ≤ lat.per f x := by
  classical
  obtain ⟨T, hT⟩ := lat.fin_at hf x
  rw [lat.per_eq (T := insert 1 T) fun γ h ↦ mem_insert_of_mem (hT γ h)]
  simpa using single_le_sum (f := fun γ ↦ f ((lat.ι γ)⁻¹ * x)) (fun _ _ ↦ h0 _)
    (mem_insert_self 1 T)

theorem per_cut_eq {r : ℝ} {x : GR} (hx : x ∈ ball r) : lat.per (cut r) x = 1 := by
  have : 1 ≤ lat.per (plat r) x := (plat_eq hx).symm.le.trans (le_per (cc_plat r) (plat_nonneg r) x)
  rw [per_cut, max_eq_left this, div_self (by linarith)]

theorem exists_tail {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, mu0.real (ball n)ᶜ ≤ δ := by
  have ht := tendsto_measure_iInter_atTop (μ := mu0) (s := fun n : ℕ ↦ (ball n)ᶜ)
    (fun n ↦ (isClosed_ball _).measurableSet.compl.nullMeasurableSet)
    (fun m n h ↦ Set.compl_subset_compl.2 fun x hx ↦ le_trans (α := ℝ) hx (by exact_mod_cast h))
    ⟨0, measure_ne_top _ _⟩
  have : (⋂ n : ℕ, (ball n)ᶜ) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge (nrm x)
    exact Set.mem_iInter.1 hx n hn
  rw [this, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  exact ⟨n, ENNReal.toReal_le_of_le_ofReal hδ.le hn.le⟩

theorem exists_cut {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, (lat.I fun _ ↦ 1) - ∫ x, cut r x ∂haar ≤ δ := by
  obtain ⟨n, hn⟩ := exists_tail hδ
  refine ⟨n, ?_⟩
  rw [← lat.I_per (cc_cut n), ← lat.I_sub (gd_const 1) (gd_per (cc_cut n))]
  have hm := (isClosed_ball (n : ℝ)).measurableSet.compl
  refine le_trans ?_ hn
  rw [← integral_indicator_one hm]
  refine integral_mono ((gd_const 1).sub (gd_per (cc_cut n))).int
    ((integrable_const (1 : ℝ)).indicator hm) fun x ↦ ?_
  by_cases hx : x ∈ ball n
  · simp [hx, per_cut_eq hx]
  · rw [Set.indicator_of_mem hx]; simp; exact per_cut_nonneg _ _

end

end CubicKernel.Core.BB
