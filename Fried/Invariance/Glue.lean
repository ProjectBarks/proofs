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

public import Fried.Invariance.Cover

/-! On a simply connected space, a system of local functions with locally constant transitions
has a global section. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology

noncomputable section

/-- A discrete copy. -/
structure Disc (V : Type) where
  val : V
instance (V : Type) : TopologicalSpace (Disc V) := ⊥
instance (V : Type) : DiscreteTopology (Disc V) := ⟨rfl⟩

/-- For each `x`, a family of functions on the neighborhood `U x`, indexed by `I`, such that
exactly one takes a given value at a given point and two functions agreeing at a point agree
nearby. -/
structure Patches (X V I : Type) [TopologicalSpace X] where
  U : X → Set X
  isOpen : ∀ x, IsOpen (U x)
  mem : ∀ x, x ∈ U x
  s : X → I → X → V
  idx : X → X → V → I
  s_idx : ∀ x z v, z ∈ U x → s x (idx x z v) z = v
  inj : ∀ x z i j, z ∈ U x → s x i z = s x j z → i = j
  compat : ∀ x i y j z, z ∈ U x → z ∈ U y → s x i z = s y j z →
    ∀ᶠ w in 𝓝 z, s x i w = s y j w

namespace Patches
variable {X V I : Type} [TopologicalSpace X] (P : Patches X V I)

/-- The total space of the covering of germs. -/
structure Tot (_ : Patches X V I) where
  x : X
  v : V

/-- The sheet over `U x` with index `i`. -/
def sheet (x : X) (i : I) : Set P.Tot := {e | e.x ∈ P.U x ∧ e.v = P.s x i e.x}

instance : TopologicalSpace P.Tot where
  IsOpen W := ∀ e ∈ W, ∀ᶠ y in 𝓝 e.x, (⟨y, P.s e.x (P.idx e.x e.x e.v) y⟩ : P.Tot) ∈ W
  isOpen_univ := fun _ _ => Eventually.of_forall fun _ => trivial
  isOpen_inter _ _ h h' e he := (h e he.1).and (h' e he.2)
  isOpen_sUnion _ h e he := by
    obtain ⟨W, hW, he⟩ := he
    exact (h W hW e he).mono fun _ hy => ⟨W, hW, hy⟩

lemma isOpen_sheet (x : X) (i : I) {W : Set X} (hW : IsOpen W) :
    IsOpen {e : P.Tot | e.x ∈ W ∧ e ∈ P.sheet x i} := by
  rintro e ⟨he, hx, hc⟩
  filter_upwards [P.compat e.x _ x i e.x (P.mem _) hx ((P.s_idx _ _ _ (P.mem _)).trans hc),
    hW.mem_nhds he, (P.isOpen x).mem_nhds hx] with y h1 h2 h3
  exact ⟨h2, h3, h1⟩

lemma isOpen_sheet' (x : X) (i : I) : IsOpen (P.sheet x i) := by
  simpa using P.isOpen_sheet x i isOpen_univ

lemma isCoveringMap [Nonempty X] [Nonempty V] [Nonempty I] :
    IsCoveringMap (fun e : P.Tot => e.x) := by
  have : Nonempty (X → P.Tot) := ⟨fun x => ⟨x, Classical.arbitrary V⟩⟩
  have : Nonempty (Disc I) := ⟨⟨Classical.arbitrary I⟩⟩
  refine IsCoveringMap.mk _ (fun _ => Disc I) (fun x => (P.isOpen x).trivializationDiscrete
    (fun c : Disc I => P.sheet x c.val) (P.U x) ?_ ?_ ?_ ?_ ?_) P.mem
  · intro c W hW
    refine ⟨fun h => P.isOpen_sheet x c.val h, fun h => isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    have := h ⟨y, P.s x c.val y⟩ ⟨hy, hW hy, rfl⟩
    exact this.mono fun _ h => h.1
  · rintro c ⟨e, v⟩ ⟨-, he⟩ ⟨e', v'⟩ ⟨-, he'⟩ h
    change e = e' at h
    subst h
    exact congrArg _ (he.trans he'.symm)
  · exact fun c y hy => ⟨⟨y, P.s x c.val y⟩, ⟨hy, rfl⟩, rfl⟩
  · rintro ⟨c⟩ ⟨c'⟩ hne
    exact disjoint_left.2 fun e h h' =>
      hne (congrArg _ (P.inj x e.x c c' h.1 (h.2.symm.trans h'.2)))
  · exact fun e he => mem_iUnion.2 ⟨⟨P.idx x e.x e.v⟩, he, (P.s_idx x e.x e.v he).symm⟩

/-- A global function that near each point agrees with one member of the family there. -/
theorem exists_glue [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty I]
    (v₀ : V) : ∃ D : X → V, ∀ x, ∀ z ∈ P.U x, ∃ i, ∀ᶠ w in 𝓝 z, D w = P.s x i w := by
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := P.isCoveringMap.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x₀ ⟨x₀, v₀⟩ rfl
  have hF' : ∀ y, (F y).x = y := congrFun hF
  refine ⟨fun y => (F y).v, fun x z hz => ⟨P.idx x z (F z).v, ?_⟩⟩
  have hz' : F z ∈ P.sheet x (P.idx x z (F z).v) :=
    ⟨by rwa [hF'], by rw [hF', P.s_idx _ _ _ hz]⟩
  filter_upwards [(F.continuous.tendsto z).eventually ((P.isOpen_sheet' _ _).mem_nhds hz')]
    with w hw
  have := hw.2
  rwa [hF'] at this

end Patches

end
end Fried.Invariance
