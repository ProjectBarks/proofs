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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Solving equations near the origin by the inverse function theorem
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Filter Topology

section

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- A bilinear map between finite-dimensional spaces as a continuous bilinear map. -/
noncomputable def cbil (B : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] G) ≃ₗ[ℝ] (F →L[ℝ] G)).toLinearMap ∘ₗ B)

theorem cbil_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (x : E) (y : F) : cbil B x y = B x y := rfl

/-- `f` is strictly differentiable at `0` with derivative `f'`. -/
def D0 (f f' : E → F) : Prop := ∃ L : E →L[ℝ] F, HasStrictFDerivAt f L 0 ∧ ∀ v, L v = f' v

namespace D0

variable {f f' g g' : E → F}

theorem lin (L : E →ₗ[ℝ] F) : D0 L L :=
  ⟨L.toContinuousLinearMap, L.toContinuousLinearMap.hasStrictFDerivAt, fun _ => rfl⟩

theorem const (a : F) : D0 (fun _ : E => a) fun _ => 0 :=
  ⟨0, hasStrictFDerivAt_const a 0, fun _ => rfl⟩

theorem add (hf : D0 f f') (hg : D0 g g') : D0 (fun x => f x + g x) fun v => f' v + g' v := by
  obtain ⟨L, hL, eL⟩ := hf; obtain ⟨M, hM, eM⟩ := hg
  exact ⟨_, hL.add hM, fun v => by simp [eL, eM]⟩

theorem sub (hf : D0 f f') (hg : D0 g g') : D0 (fun x => f x - g x) fun v => f' v - g' v := by
  obtain ⟨L, hL, eL⟩ := hf; obtain ⟨M, hM, eM⟩ := hg
  exact ⟨_, hL.sub hM, fun v => by simp [eL, eM]⟩

theorem bil (B : F →ₗ[ℝ] G →ₗ[ℝ] H) {g g' : E → G} (hf : D0 f f') (hg : D0 g g') :
    D0 (fun x => B (f x) (g x)) fun v => B (f 0) (g' v) + B (f' v) (g 0) := by
  obtain ⟨L, hL, eL⟩ := hf; obtain ⟨M, hM, eM⟩ := hg
  exact ⟨_, (cbil B).hasStrictFDerivAt_of_bilinear hL hM, fun v => by simp [eL, eM, cbil_apply]⟩

theorem congr {g g' : E → F} (hf : D0 f f') (h : ∀ x, f x = g x) (h' : ∀ v, f' v = g' v) :
    D0 g g' := by
  rwa [← funext h, ← funext h']

end D0

/-- Local solvability of `f (z, y) = 0` when the derivative of `f` at `0` is `(z, y) ↦ y - z`. -/
theorem eventually_solve {f : E × E → E} (h0 : f 0 = 0) (hf : D0 f fun v => v.2 - v.1)
    {P : E → Prop} (hP : ∀ᶠ z in 𝓝 (0 : E), P z) :
    ∀ᶠ y in 𝓝 (0 : E), ∃ z, P z ∧ f (z, y) = 0 := by
  obtain ⟨L, hL, hL'⟩ := hf
  have := FiniteDimensional.completeSpace ℝ E
  have hF := hL.prodMk (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := 0))
  have hsurj : (L.prod (ContinuousLinearMap.snd ℝ E E)).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun p => ⟨(p.2 - p.1, p.2), ?_⟩
    change (L _, p.2) = p
    rw [hL']; simp
  have hmap := hF.map_nhds_eq_of_surj hsurj
  have hU : (fun p : E × E => (f p, p.2)) '' {p | P p.1} ∈ 𝓝 (f 0, (0 : E × E).2) := by
    rw [← hmap]
    exact image_mem_map ((continuous_fst.tendsto (0 : E × E)).eventually hP)
  rw [h0] at hU
  have ht : Tendsto (fun y : E => ((0 : E), y)) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hU] with y hy
  obtain ⟨⟨z, y'⟩, hz, he⟩ := hy
  simp only [Prod.mk.injEq] at he
  obtain ⟨he, rfl⟩ := he
  exact ⟨z, hz, he⟩

/-- A small solution of `w = B w w` vanishes. -/
theorem eventually_eq_zero_of_quad (B : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ∀ᶠ w in 𝓝 (0 : E), w = B w w → w = 0 := by
  set C := ‖cbil B‖
  have hC : 0 ≤ C := norm_nonneg (cbil B)
  have : ∀ᶠ w in 𝓝 (0 : E), C * ‖w‖ < 1 :=
    ((continuous_const.mul continuous_norm).tendsto' (0 : E) (0 : ℝ) (by simp)).eventually
      (gt_mem_nhds one_pos)
  filter_upwards [this] with w hw he
  by_contra hne
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hne
  have h1 : ‖w‖ ≤ C * ‖w‖ * ‖w‖ := by
    conv_lhs => rw [he]
    exact (cbil B).le_opNorm₂ w w
  nlinarith

end

/-- Every linear map between vector spaces has a generalized inverse. -/
theorem exists_ginv {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) : ∃ g : V →ₗ[ℝ] U, ∀ u, f (g (f u)) = f u := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, fun u => ?_⟩
  have h1 : g (f u) = s (f.rangeRestrict u) := LinearMap.congr_fun hg (f.rangeRestrict u)
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict u))

end GapTheory
