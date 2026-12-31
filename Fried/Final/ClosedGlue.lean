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

public import Fried.Invariance.Develop

/-! A cocycle on a locally finite cover of a simply connected space by closed preconnected sets
has a global section. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Final

open Set Filter Topology Fried.Invariance

noncomputable section

/-- Near `x` only the members through `x` occur. -/
lemma eventually_mem_of_mem {X ι : Type} [TopologicalSpace X] {K : ι → Set X}
    (hf : LocallyFinite K) (hc : ∀ i, IsClosed (K i)) (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ i, y ∈ K i → x ∈ K i := by
  have hcl : IsClosed (⋃ i : {i | x ∉ K i}, K i) :=
    (hf.comp_injective Subtype.val_injective).isClosed_iUnion fun i => hc i
  have hx : x ∈ (⋃ i : {i | x ∉ K i}, K i)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]; exact fun i => i.2
  filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy i hi
  by_contra h
  exact hy (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩)

/-- Transports between the members of a closed cover. -/
structure CCocycle {X ι U : Type} [TopologicalSpace X] (K : ι → Set X)
    (τ : ι → ι → X → U → U) : Prop where
  fin : LocallyFinite K
  closed : ∀ i, IsClosed (K i)
  conn : ∀ i, IsPreconnected (K i)
  nonempty : ∀ i, (K i).Nonempty
  cover : ∀ x, ∃ i, x ∈ K i
  self : ∀ i x, x ∈ K i → ∀ u, τ i i x u = u
  comp : ∀ i j k x, x ∈ K i → x ∈ K j → x ∈ K k → ∀ u, τ j k x (τ i j x u) = τ i k x u
  loc : ∀ i j x, x ∈ K i → x ∈ K j → ∀ᶠ y in 𝓝 x, y ∈ K i → y ∈ K j → τ i j y = τ i j x

variable {X ι U : Type} [TopologicalSpace X] {K : ι → Set X} {τ : ι → ι → X → U → U}

/-- A global labeling compatible with all transports. -/
theorem CCocycle.exists_labels [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : CCocycle K τ) (u₀ : U) :
    ∃ Λ : ι → U, ∀ i j x, x ∈ K i → x ∈ K j → τ i j x (Λ i) = Λ j := by
  have : Nonempty U := ⟨u₀⟩
  choose r hr using h.cover
  have good : ∀ x, ∀ᶠ y in 𝓝 x, (∀ i, y ∈ K i → x ∈ K i) ∧
      ∀ i j, y ∈ K i → y ∈ K j → τ i j y = τ i j x := fun x => by
    have hF : {i | x ∈ K i}.Finite := h.fin.point_finite x
    have : ∀ᶠ y in 𝓝 x, ∀ i ∈ {i | x ∈ K i}, ∀ j ∈ {i | x ∈ K i},
        y ∈ K i → y ∈ K j → τ i j y = τ i j x :=
      (eventually_all_finite hF).2 fun i hi => (eventually_all_finite hF).2 fun j hj =>
        h.loc i j x hi hj
    filter_upwards [eventually_mem_of_mem h.fin h.closed x, this] with y h1 h2
    exact ⟨h1, fun i j a b => h2 i (h1 i a) j (h1 j b) a b⟩
  choose W hW hWo hWx using fun x => mem_nhds_iff.1 (good x)
  let P : Patches X U U :=
    { U := W, isOpen := hWo, mem := hWx
      s := fun x u z => τ (r x) (r z) x u
      idx := fun x z v => τ (r z) (r x) x v
      s_idx := fun x z v hz => by
        rw [h.comp _ _ _ x ((hW x hz).1 _ (hr z)) (hr x) ((hW x hz).1 _ (hr z)),
          h.self _ x ((hW x hz).1 _ (hr z))]
      inj := fun x z u v hz e => by
        have := congrArg (τ (r z) (r x) x) e
        rwa [h.comp _ _ _ x (hr x) ((hW x hz).1 _ (hr z)) (hr x),
          h.comp _ _ _ x (hr x) ((hW x hz).1 _ (hr z)) (hr x), h.self _ x (hr x),
          h.self _ x (hr x)] at this
      compat := fun x u y v z hx hy e => by
        have hzx := (hW x hx).1 _ (hr z)
        have hzy := (hW y hy).1 _ (hr z)
        filter_upwards [(hWo x).mem_nhds hx, (hWo y).mem_nhds hy, good z] with w wx wy wz
        have hwz := wz.1 _ (hr w)
        have e2 : τ (r z) (r w) x = τ (r z) (r w) y := by
          rw [← (hW x hx).2 _ _ (hr z) hwz, (hW y hy).2 _ _ (hr z) hwz]
        have := congrArg (τ (r z) (r w) x) e
        rwa [h.comp _ _ _ x (hr x) hzx ((hW x wx).1 _ (hr w)), e2,
          h.comp _ _ _ y (hr y) hzy ((hW y wy).1 _ (hr w))] at this }
  obtain ⟨D, hD⟩ := P.exists_glue u₀
  -- the label of member `i` read at `z`
  let L : ι → X → U := fun i z => τ (r z) i z (D z)
  have hL : ∀ x, ∃ u, ∀ᶠ w in 𝓝 x, ∀ i, w ∈ K i → L i w = τ (r x) i x u := fun x => by
    obtain ⟨u, hu⟩ := hD x x (hWx x)
    refine ⟨u, ?_⟩
    filter_upwards [hu, good x] with w hw hg i hi
    simp only [L]
    rw [hw, hg.2 _ _ (hr w) hi]
    exact h.comp _ _ _ x (hr x) (hg.1 _ (hr w)) (hg.1 _ hi) u
  choose a ha using h.nonempty
  have hconst : ∀ i z, z ∈ K i → L i z = L i (a i) := fun i z hz =>
    Fields.const_of_locConst (h.conn i) (fun t ht => by
      obtain ⟨u, hu⟩ := hL t
      filter_upwards [nhdsWithin_le_nhds hu, self_mem_nhdsWithin] with w hw hwi
      rw [hw i hwi, hu.self_of_nhds i ht]) hz (ha i)
  refine ⟨fun i => L i (a i), fun i j x hi hj => ?_⟩
  simp only
  rw [← hconst i x hi, ← hconst j x hj]
  exact h.comp _ _ _ x (hr x) hi hj _

end
end Fried.Final
