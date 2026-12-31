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

/-! A locally constant cocycle on a simply connected space has a global flat section. -/

@[expose] public section

namespace Fried.Growth

open Set Filter Topology

/-- A cocycle acting on `U` over the open cover `W`. -/
structure Cocycle {X ι : Type} [TopologicalSpace X] (U : Type) (W : ι → Set X)
    (τ : ι → ι → X → U → U) : Prop where
  isOpen : ∀ i, IsOpen (W i)
  self : ∀ i x, x ∈ W i → ∀ u, τ i i x u = u
  comp : ∀ i j k x, x ∈ W i → x ∈ W j → x ∈ W k → ∀ u, τ j k x (τ i j x u) = τ i k x u
  loc : ∀ i j x, x ∈ W i → x ∈ W j → ∀ᶠ y in 𝓝 x, τ i j y = τ i j x

/-- A flat section of a cocycle on a simply connected space. -/
theorem Cocycle.exists_section {X ι U : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {W : ι → Set X} {τ : ι → ι → X → U → U} (h : Cocycle U W τ)
    (idx : X → ι) (hidx : ∀ x, x ∈ W (idx x)) {x₀ : X} {i₀ : ι} (h₀ : x₀ ∈ W i₀) (u₀ : U) :
    ∃ s : ι → X → U, s i₀ x₀ = u₀ ∧
      (∀ i j x, x ∈ W i → x ∈ W j → τ i j x (s i x) = s j x) ∧
      ∀ i x, x ∈ W i → ∀ᶠ y in 𝓝 x, s i y = s i x := by
  let _ : TopologicalSpace U := ⊥
  have : DiscreteTopology U := ⟨rfl⟩
  let Z : FiberBundleCore ι X U :=
    { baseSet := W
      isOpen_baseSet := h.isOpen
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := τ
      coordChange_self := h.self
      continuousOn_coordChange := fun i j z hz => by
        have h1 : ∀ᶠ w : X × U in 𝓝 z, τ i j w.1 = τ i j z.1 :=
          continuous_fst.continuousAt.eventually (h.loc i j z.1 hz.1.1 hz.1.2)
        have h2 : ∀ᶠ w : X × U in 𝓝 z, w.2 = z.2 :=
          continuous_snd.continuousAt.eventually ((isOpen_discrete {z.2}).mem_nhds rfl)
        refine (continuousAt_const (y := τ i j z.1 z.2)).congr ?_ |>.continuousWithinAt
        filter_upwards [h1, h2] with w e1 e2
        rw [e1, e2]
      coordChange_comp := fun i j k x hx u => h.comp i j k x hx.1.1 hx.1.2 hx.2 u }
  have cov : IsCoveringMap (Z.proj) := IsFiberBundle.isCoveringMap fun x => ⟨Z.localTriv (idx x), hidx x⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    ⟨x₀, τ i₀ (idx x₀) x₀ u₀⟩ rfl
  have hL' : ∀ x, (L x).1 = x := congrFun hL
  have key : ∀ i x, x ∈ W i → ∀ᶠ y in 𝓝 x, (Z.localTriv i (L y)).2 = (Z.localTriv i (L x)).2 := by
    intro i x hx
    have hs : L x ∈ (Z.localTriv i).source := by
      change (L x).1 ∈ W i; rwa [hL']
    have hc : ContinuousAt (fun y => (Z.localTriv i (L y)).2) x :=
      ((Z.localTriv i).continuousAt hs).comp L.continuous.continuousAt |>.snd
    exact hc.eventually ((isOpen_discrete {(Z.localTriv i (L x)).2}).mem_nhds rfl)
  refine ⟨fun i x => (Z.localTriv i (L x)).2, ?_, fun i j x hi hj => ?_, key⟩
  · simp only [hL0]
    change τ (idx x₀) i₀ x₀ (τ i₀ (idx x₀) x₀ u₀) = u₀
    rw [h.comp _ _ _ _ h₀ (hidx x₀) h₀, h.self _ _ h₀]
  · have := hL' x
    dsimp only
    generalize L x = e at this
    obtain ⟨x', v⟩ := e
    simp only at this; subst this
    exact h.comp _ _ _ _ (hidx _) hi hj v

end Fried.Growth
