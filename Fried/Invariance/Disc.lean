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

public import Fried.Invariance.Drawn
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Topology.JordanCurve.Interval
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Analysis.Normed.Module.FilledHull

/-! Parametrized circles and discs filling Jordan curves with a prescribed boundary. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar continuous_polar norm_polar polar_add exists_polar)
open TauCeti (filledHull IsJordanCurve)

noncomputable section

/-- The unit circle. -/
abbrev Circ := sphere (0 : ℂ) 1

lemma norm_polar1 (t : ℝ) : ‖polar 1 (1, t)‖ = 1 := norm_polar 1 zero_le_one

/-- The point of the circle at `t` turns. -/
def circ (t : ℝ) : Circ := ⟨polar 1 (1, t), mem_sphere_zero_iff_norm.2 (norm_polar1 t)⟩

@[simp] lemma coe_circ (t : ℝ) : (circ t : ℂ) = polar 1 (1, t) := rfl

@[fun_prop] lemma continuous_circ : Continuous circ :=
  ((continuous_polar 1).comp (continuous_const.prodMk continuous_id)).subtype_mk _

lemma polar_smul (N : ℕ) (ρ t : ℝ) : polar N (ρ, t) = (ρ : ℂ) * polar N (1, t) := by
  simp [polar]

lemma polar_scale {N : ℕ} (ρ t : ℝ) : polar N (ρ, t) = polar 1 (ρ, t / N) := by
  simp only [polar, Nat.cast_one, div_one]; congr 4; ring

lemma circ_add_int (t : ℝ) (m : ℤ) : circ (t + m) = circ t :=
  Subtype.ext (by simpa using polar_add 1 one_pos 1 t m)

lemma circ_add_one (t : ℝ) : circ (t + 1) = circ t := by simpa using circ_add_int t 1

lemma circ_eq_iff {s t : ℝ} : circ s = circ t ↔ ∃ m : ℤ, s = t + m :=
  ⟨fun h => by
    have h' : polar 1 (1, s) = polar 1 (1, t) := congrArg Subtype.val h
    simpa using (Fried.Invariance.polar_eq one_pos zero_le_one zero_le_one h').2
      one_pos, by rintro ⟨m, rfl⟩; exact circ_add_int t m⟩

lemma circ_inj {s t : ℝ} (h : |s - t| < 1) (e : circ s = circ t) : s = t := by
  obtain ⟨m, rfl⟩ := circ_eq_iff.1 e
  obtain rfl := int_eq_zero_of_abs_lt (m := m) (c := 1) (by simpa using h)
  simp

lemma exists_circ (u : Circ) (a : ℝ) : ∃ t ∈ Ico a (a + 1), circ t = u := by
  obtain ⟨t, -, ht⟩ := exists_polar one_pos (u : ℂ)
  rw [norm_eq_of_mem_sphere u] at ht
  refine ⟨t - ⌊t - a⌋, ⟨by linarith [Int.floor_le (t - a)], by linarith [Int.lt_floor_add_one (t - a)]⟩,
    Subtype.ext ?_⟩
  rw [sub_eq_add_neg, ← Int.cast_neg, circ_add_int]; exact ht

lemma circ_surj : Surjective circ := fun u =>
  let ⟨t, _, h⟩ := exists_circ u 0; ⟨t, h⟩

lemma isQuotientMap_circ : IsQuotientMap circ := by
  have : IsQuotientMap fun t : Icc (0 : ℝ) 1 => circ t :=
    IsQuotientMap.of_surjective_continuous (fun u =>
      let ⟨t, ht, h⟩ := exists_circ u 0; ⟨⟨t, ht.1, by linarith [ht.2]⟩, h⟩) (by fun_prop)
  exact IsQuotientMap.of_comp continuous_subtype_val continuous_circ this

lemma isOpenMap_circ : IsOpenMap circ := fun U hU => by
  rw [← isQuotientMap_circ.isOpen_preimage]
  have : circ ⁻¹' (circ '' U) = ⋃ m : ℤ, (· - (m : ℝ)) ⁻¹' U := by
    ext t
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨s, hs, e⟩
      obtain ⟨m, rfl⟩ := circ_eq_iff.1 e.symm
      exact ⟨m, by simpa using hs⟩
    · rintro ⟨m, hm⟩
      exact ⟨_, hm, by simpa using (circ_add_int (t - m) m).symm⟩
  rw [this]
  exact isOpen_iUnion fun m => hU.preimage (by fun_prop)

lemma isOpenEmbedding_circ {a b : ℝ} (h : b - a ≤ 1) :
    IsOpenEmbedding fun t : Ioo a b => circ t :=
  .of_continuous_injective_isOpenMap (by fun_prop)
    (fun s t e => Subtype.ext (circ_inj (abs_lt.2 ⟨by linarith [s.2.1, t.2.2],
      by linarith [s.2.2, t.2.1]⟩) e))
    (isOpenMap_circ.comp isOpen_Ioo.isOpenMap_subtype_val)

/-- A `1`-periodic function read on the circle. -/
def onCirc {X : Type} (f : ℝ → X) (u : Circ) : X := f (exists_circ u 0).choose

lemma onCirc_circ {X : Type} {f : ℝ → X} (hf : Periodic f 1) (t : ℝ) : onCirc f (circ t) = f t := by
  obtain ⟨m, hm⟩ := circ_eq_iff.1 (exists_circ (circ t) 0).choose_spec.2
  unfold onCirc
  rw [hm]; simpa using hf.int_mul m t

lemma continuous_onCirc {X : Type} [TopologicalSpace X] {f : ℝ → X} (hc : Continuous f)
    (hf : Periodic f 1) : Continuous (onCirc f) :=
  isQuotientMap_circ.continuous_iff.2 (by convert hc using 1; ext t; exact onCirc_circ hf t)

lemma finrank_plane : Module.finrank ℝ Plane = Module.finrank ℝ ℂ := by simp

/-- Invariance of domain between the two models of the plane. -/
lemma isOpen_image_pc {f : Plane → ℂ} {U : Set Plane} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hi : InjOn f U) : IsOpen (f '' U) :=
  hU.image_of_continuousOn_of_injOn (E := Plane) (F := ℂ) hf hi finrank_plane

lemma isOpen_image_cc {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hi : InjOn f U) : IsOpen (f '' U) :=
  hU.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hf hi rfl

/-- A parametrization of the closed disc bounded by the curve `γ`, extending `γ`. -/
structure DiscFill {X : Type} [TopologicalSpace X] (γ : ℝ → X) (K : Set X) (g : ℂ → X) : Prop where
  cont : ContinuousOn g (closedBall 0 1)
  bdry : ∀ t, g (polar 1 (1, t)) = γ t
  bij : BijOn g (closedBall 0 1) K

lemma isJordanCurve_range {X : Type} [TopologicalSpace X] [T2Space X] {γ : ℝ → X}
    (hc : Continuous γ) (hp : Periodic γ 1) (hi : ∀ s t, γ s = γ t → circ s = circ t) :
    IsJordanCurve (range γ) := by
  have : range γ = γ '' Icc 0 1 := by
    ext x
    refine ⟨?_, by rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩⟩
    rintro ⟨t, rfl⟩
    exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      by rw [Int.fract]; simpa using hp.sub_int_mul_eq (x := t) ⌊t⌋⟩
  rw [this]
  exact TauCeti.isJordanCurve_image_Icc zero_lt_one hc.continuousOn (by simpa using (hp 0).symm)
    fun s hs t ht e => circ_inj (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)
      (hi s t e)

/-- **Schoenflies with prescribed boundary.** -/
lemma exists_discFill {γ : ℝ → ℂ} (hc : Continuous γ) (hp : Periodic γ 1)
    (hi : ∀ s t, γ s = γ t → circ s = circ t) :
    ∃ g, DiscFill γ (filledHull (range γ)) g := by
  obtain ⟨e, he, -, hK⟩ := (isJordanCurve_range hc hp hi).exists_homeomorph_image_sphere
  let f : Circ → Circ := fun u => ⟨e.symm (onCirc γ u), by
    have : onCirc γ u ∈ e '' sphere 0 1 := by rw [he]; exact ⟨_, rfl⟩
    obtain ⟨z, hz, h⟩ := this
    rwa [← h, e.symm_apply_apply]⟩
  have fc : Continuous f := (e.symm.continuous.comp (continuous_onCirc hc hp)).subtype_mk _
  have fi : Injective f := fun u v h => by
    obtain ⟨s, rfl⟩ := circ_surj u
    obtain ⟨t, rfl⟩ := circ_surj v
    have := e.symm.injective (congrArg Subtype.val h)
    rw [onCirc_circ hp, onCirc_circ hp] at this
    exact hi s t this
  have fs : Surjective f := fun w => by
    obtain ⟨t, ht⟩ : e w ∈ range γ := he ▸ mem_image_of_mem e w.2
    exact ⟨circ t, Subtype.ext (by simp [f, onCirc_circ hp, ht])⟩
  let σ : Circ ≃ₜ Circ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fi, fs⟩) fc
  refine ⟨e ∘ σ.sphereCone, (e.continuous.comp σ.sphereCone.continuous).continuousOn,
    fun t => ?_, ?_⟩
  · change e (σ.sphereCone (circ t)) = _
    rw [Homeomorph.sphereCone_apply_coe]
    change e (e.symm (onCirc γ (circ t))) = _
    rw [e.apply_symm_apply, onCirc_circ hp]
  · rw [← hK]; exact e.injective.bijOn_image.comp (σ.bijOn_sphereCone_closedBall 1)

lemma DiscFill.image_ball {γ : ℝ → ℂ} {g : ℂ → ℂ}
    (h : DiscFill γ (filledHull (range γ)) g) : g '' ball 0 1 = filledHull (range γ) \ range γ := by
  have hs : g '' sphere 0 1 = range γ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, ht⟩ := circ_surj ⟨w, hw⟩
      exact ⟨t, by rw [← h.bdry, ← coe_circ, ht]⟩
    · rintro ⟨t, rfl⟩; exact ⟨_, (circ t).2, h.bdry t⟩
  rw [← h.bij.image_eq, ← hs, ← h.bij.injOn.image_sdiff_subset sphere_subset_closedBall,
    closedBall_sdiff_sphere]

end
end Fried.Invariance
