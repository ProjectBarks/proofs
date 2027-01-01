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

public import FunctionFieldKernel.Crit.Gap.Schreier

/-!
# From a group action on a graph to the core estimate

A group `G` acts on a type `X` carrying a `G`-invariant relation `A`. If the action is proper,
finitely many orbits meet the component of a base point `o`, and the whole orbit of `o` lies in
that component, then a finite set generates `G`, and a bound on the jumps of an `H`-equivariant
function across edges bounds the function on the whole component.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Gap

open Relation

variable {G X : Type*} [Group G] [MulAction G X]

/-- The elements of `G` moving some point of `F` onto a neighbour of a point of `F`. -/
def nearSet (A : X → X → Prop) (F : Set X) : Set G :=
  {g | ∃ a ∈ F, ∃ b ∈ F, A a (g • b) ∨ A (g • b) a ∨ a = g • b}

theorem nearSet_finite {A : X → X → Prop} {F : Set X} (hF : F.Finite)
    (hloc : ∀ x, {y | A x y ∨ A y x}.Finite)
    (hprop : ∀ x y : X, {g : G | g • x = y}.Finite) : (nearSet (G := G) A F).Finite := by
  have : nearSet (G := G) A F ⊆ ⋃ a ∈ F, ⋃ b ∈ F, ⋃ y ∈ insert a {y | A a y ∨ A y a},
      {g : G | g • b = y} := by
    rintro g ⟨a, ha, b, hb, h⟩
    simp only [Set.mem_iUnion]
    refine ⟨a, ha, b, hb, g • b, ?_, rfl⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h.symm
  refine Set.Finite.subset ?_ this
  exact hF.biUnion fun a _ => hF.biUnion fun b _ =>
    ((hloc a).insert a).biUnion fun y _ => hprop b y

/-- **Macbeath's criterion.** If `F` contains `o` and meets the orbit of every point of the
component of `o`, and that component contains the orbit of `o`, then `nearSet A F` generates. -/
theorem closure_nearSet {A : X → X → Prop} (hinv : ∀ (g : G) x y, A x y → A (g • x) (g • y))
    {F : Set X} {o : X} (ho : o ∈ F)
    (hF : ∀ x, EqvGen A o x → ∃ a ∈ F, ∃ g : G, g • a = x)
    (hconn : ∀ g : G, EqvGen A o (g • o)) : Subgroup.closure (nearSet (G := G) A F) = ⊤ := by
  set K := Subgroup.closure (nearSet (G := G) A F)
  -- `P x`: the labels of `x` all lie in `K`, and there is one.
  let P : X → Prop := fun x => (∃ a ∈ F, ∃ g : G, g • a = x) ∧
    ∀ a ∈ F, ∀ g : G, g • a = x → g ∈ K
  have step : ∀ x y, (A x y ∨ A y x ∨ x = y) → (∃ a ∈ F, ∃ g : G, g • a = y) → P x → P y := by
    rintro x y hxy hy ⟨⟨a, ha, g, rfl⟩, hx⟩
    refine ⟨hy, ?_⟩
    rintro b hb g' rfl
    have hmem : g⁻¹ * g' ∈ nearSet A F := by
      refine ⟨a, ha, b, hb, ?_⟩
      rw [mul_smul]
      rcases hxy with h | h | h
      · left; simpa using hinv g⁻¹ _ _ h
      · right; left; simpa using hinv g⁻¹ _ _ h
      · right; right; rw [← h, inv_smul_smul]
    simpa using K.mul_mem (hx a ha g rfl) (Subgroup.subset_closure hmem)
  -- Invariance of `P` along the equivalence closure inside the component of `o`.
  have key : ∀ x y, EqvGen A x y → EqvGen A o x → (P x ↔ P y) := by
    intro x y h
    induction h with
    | rel x y h =>
      intro hx
      exact ⟨step x y (Or.inl h) (hF y (EqvGen.trans _ _ _ hx (EqvGen.rel _ _ h))),
        step y x (Or.inr (Or.inl h)) (hF x hx)⟩
    | refl x => intro _; exact Iff.rfl
    | symm x y h ih => intro hy; exact (ih (EqvGen.trans _ _ _ hy (EqvGen.symm _ _ h))).symm
    | trans x y z h1 _ ih1 ih2 =>
      intro hx; exact (ih1 hx).trans (ih2 (EqvGen.trans _ _ _ hx h1))
  have hP : P o := by
    refine ⟨⟨o, ho, 1, one_smul _ _⟩, fun a ha g hg => ?_⟩
    exact Subgroup.subset_closure ⟨o, ho, a, ha, Or.inr (Or.inr hg.symm)⟩
  rw [eq_top_iff]
  intro g _
  exact ((key o _ (hconn g) (EqvGen.refl o)).1 hP).2 o ho g rfl

/-- `x` and `y` are joined by an undirected walk of at most `k` edges. -/
inductive Walk (A : X → X → Prop) : ℕ → X → X → Prop
  | refl (x : X) : Walk A 0 x x
  | fwd {k : ℕ} {x y z : X} : Walk A k x y → A y z → Walk A (k + 1) x z
  | bwd {k : ℕ} {x y z : X} : Walk A k x y → A z y → Walk A (k + 1) x z

theorem Walk.trans {A : X → X → Prop} {k l : ℕ} {x y z : X} (h1 : Walk A k x y)
    (h2 : Walk A l y z) : Walk A (k + l) x z := by
  induction h2 generalizing k x with
  | refl => exact h1
  | fwd _ h ih => exact (ih h1).fwd h
  | bwd _ h ih => exact (ih h1).bwd h

theorem Walk.symm {A : X → X → Prop} {k : ℕ} {x y : X} (h : Walk A k x y) : Walk A k y x := by
  induction h with
  | refl => exact Walk.refl _
  | fwd _ h ih => simpa [add_comm] using ((Walk.refl _).bwd h).trans ih
  | bwd _ h ih => simpa [add_comm] using ((Walk.refl _).fwd h).trans ih

theorem exists_walk {A : X → X → Prop} {x y : X} (h : EqvGen A x y) : ∃ k, Walk A k x y := by
  induction h with
  | rel x y h => exact ⟨1, (Walk.refl x).fwd h⟩
  | refl x => exact ⟨0, Walk.refl x⟩
  | symm x y _ ih => obtain ⟨k, h⟩ := ih; exact ⟨k, h.symm⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨k, h1⟩ := ih1; obtain ⟨l, h2⟩ := ih2; exact ⟨_, h1.trans h2⟩

theorem Walk.dist_le {E : Type*} [SeminormedAddCommGroup E] {A : X → X → Prop}
    (hinv : ∀ (g : G) x y, A x y → A (g • x) (g • y)) {f : X → E} {δ : ℝ}
    (hf : ∀ a b, A a b → ‖f a - f b‖ ≤ δ) {k : ℕ} {x y : X} (h : Walk A k x y) (g : G) :
    ‖f (g • x) - f (g • y)‖ ≤ k * δ := by
  induction h with
  | refl => simp
  | @fwd k x y z _ h ih =>
    have := tri (f (g • x)) (f (g • y)) (f (g • z))
    push_cast; linarith [hf _ _ (hinv g _ _ h)]
  | @bwd k x y z _ h ih =>
    have := tri (f (g • x)) (f (g • y)) (f (g • z))
    have h' := hf _ _ (hinv g _ _ h)
    rw [norm_sub_rev] at h'
    push_cast; linarith

/-- A uniform bound for a real function on a finite set. -/
theorem exists_bound_on_finite {α : Type*} {s : Set α} (hs : s.Finite) (P : α → ℝ → Prop)
    (hmono : ∀ a L L', L ≤ L' → P a L → P a L') (h : ∀ a ∈ s, ∃ L, P a L) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ s, P a L := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨L, hL, hP⟩ := ih fun b hb => h b (Or.inr hb)
    obtain ⟨M, hM⟩ := h a (Or.inl rfl)
    refine ⟨max L M, le_max_of_le_left hL, ?_⟩
    rintro b (rfl | hb)
    · exact hmono _ _ _ (le_max_right _ _) hM
    · exact hmono _ _ _ (le_max_left _ _) (hP b hb)

/-- The estimate on one component with the explicit constant `5 L`. Here `S` generates `G`,
`F` is a set of points, and every point of `F` and every `s • o` with `s ∈ S` is within `L`
steps of `o`. -/
theorem component_bound_explicit {E : Type*} [SeminormedAddCommGroup E] {A : X → X → Prop}
    (hinv : ∀ (g : G) x y, A x y → A (g • x) (g • y)) {o : X} {S : Set G} {F : Set X} {L : ℝ}
    (hL : 0 ≤ L) (hS : Subgroup.closure S = ⊤)
    (hLS : ∀ s ∈ S, ∃ k : ℕ, Walk A k o (s • o) ∧ (k : ℝ) ≤ L)
    (hLF : ∀ a ∈ F, ∃ k : ℕ, Walk A k o a ∧ (k : ℝ) ≤ L)
    (H : Subgroup G) [H.FiniteIndex] (f : X → E) {δ η : ℝ} (hδ0 : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hnorm : ∀ h ∈ H, ∀ x, ‖f (h • x)‖ = ‖f x‖)
    (hdist : ∀ h ∈ H, ∀ x y, ‖f (h • x) - f (h • y)‖ = ‖f x - f y‖)
    (hf : ∀ a b, A a b → ‖f a - f b‖ ≤ δ)
    (hdisp : ∀ T : Set H, Subgroup.closure T = ⊤ →
      ‖f o‖ = 0 ∨ ∃ h ∈ T, η * ‖f o‖ ≤ ‖f ((h : G) • o) - f o‖)
    {x : X} (hx : ∃ a ∈ F, ∃ g : G, g • a = x) : η * ‖f x‖ ≤ (4 * L + L) * H.index * δ := by
  have hd : ∀ y, (∃ k : ℕ, Walk A k o y ∧ (k : ℝ) ≤ L) → ∀ g : G,
      ‖f (g • o) - f (g • y)‖ ≤ L * δ := by
    rintro y ⟨k, hk, hkL⟩ g
    exact (hk.dist_le hinv hf g).trans (mul_le_mul_of_nonneg_right hkL hδ0)
  have hdS := fun s hs => hd _ (hLS s hs)
  have hdF := fun a ha => hd _ (hLF a ha)
  obtain ⟨a, ha, g, rfl⟩ := hx
  have hcore : η * ‖f (g • o)‖ ≤ 4 * H.index * (L * δ) := by
    refine core_bound (u := fun g => f (g • o)) hS ?_ ?_ (by positivity) hη0 hη1 ?_ ?_ g
    · intro h hh g; simpa [mul_smul] using hnorm h hh (g • o)
    · intro h hh g g'; simpa [mul_smul] using hdist h hh (g • o) (g' • o)
    · intro g s hs
      rw [mul_smul, norm_sub_rev]; exact hdS s hs g
    · simpa using hdisp
  have h1 := hdF a ha g
  have h2 : ‖f (g • a)‖ ≤ ‖f (g • o)‖ + L * δ := by
    have := norm_le_norm_add_norm_sub' (f (g • a)) (f (g • o))
    rw [norm_sub_rev] at h1; linarith
  have hn : (1 : ℝ) ≤ H.index := by exact_mod_cast Subgroup.index_pos (H := H)
  have hLδ : 0 ≤ L * δ := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hη0
  have h4 : η * (L * δ) ≤ H.index * (L * δ) := mul_le_mul_of_nonneg_right (hη1.trans hn) hLδ
  linarith

/-- **The estimate of Lemma 13 on one component.** There is `C ≥ 0`, depending only on the
action and the relation, with the following property. Let `H` have finite index `n`, let
`f : X → E` have `H`-invariant norms and distances and jump by at most `δ` across each edge, and
suppose that, unless `‖f o‖ = 0`, every generating set of `H` has some `h` with `η ‖f o‖ ≤ ‖f (h • o) - f o‖`. Then
`η ‖f x‖ ≤ C n δ` at every point `x` of the component of `o`. -/
theorem component_bound.{u} {A : X → X → Prop}
    (hinv : ∀ (g : G) x y, A x y → A (g • x) (g • y))
    (hloc : ∀ x, {y | A x y ∨ A y x}.Finite)
    (hprop : ∀ x y : X, {g : G | g • x = y}.Finite)
    (hfin : ∃ F : Set X, F.Finite ∧ ∀ x, ∃ a ∈ F, ∃ g : G, g • a = x)
    (o : X) (hconn : ∀ g : G, EqvGen A o (g • o)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [SeminormedAddCommGroup E] (H : Subgroup G) [H.FiniteIndex]
      (f : X → E) (δ η : ℝ), 0 ≤ δ → 0 ≤ η → η ≤ 1 →
      (∀ h ∈ H, ∀ x, ‖f (h • x)‖ = ‖f x‖) →
      (∀ h ∈ H, ∀ x y, ‖f (h • x) - f (h • y)‖ = ‖f x - f y‖) →
      (∀ a b, A a b → ‖f a - f b‖ ≤ δ) →
      (∀ T : Set H, Subgroup.closure T = ⊤ → ‖f o‖ = 0 ∨ ∃ h ∈ T, η * ‖f o‖ ≤ ‖f ((h : G) • o) - f o‖) →
      ∀ x, EqvGen A o x → η * ‖f x‖ ≤ C * H.index * δ := by
  obtain ⟨F₀, hF₀, hcov⟩ := hfin
  -- Representatives inside the component of `o`.
  have hrep : ∀ a : X, ∃ b, (∃ g : G, EqvGen A o (g • a)) → EqvGen A o b ∧ ∃ g : G, g • a = b := by
    intro a
    by_cases h : ∃ g : G, EqvGen A o (g • a)
    · obtain ⟨g, hg⟩ := h; exact ⟨g • a, fun _ => ⟨hg, g, rfl⟩⟩
    · exact ⟨o, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  set F : Set X := insert o {b ∈ rep '' F₀ | EqvGen A o b} with hFdef
  have hFfin : F.Finite := ((hF₀.image rep).subset (Set.sep_subset _ _)).insert o
  have hFc : ∀ b ∈ F, EqvGen A o b := by
    rintro b (rfl | hb)
    · exact EqvGen.refl _
    · exact hb.2
  have hFcov : ∀ x, EqvGen A o x → ∃ a ∈ F, ∃ g : G, g • a = x := by
    intro x hx
    obtain ⟨a, ha, g, rfl⟩ := hcov x
    obtain ⟨hb, g', hg'⟩ := hrep a ⟨g, hx⟩
    refine ⟨rep a, Or.inr ⟨⟨a, ha, rfl⟩, hb⟩, g * g'⁻¹, ?_⟩
    rw [← hg', mul_smul, inv_smul_smul]
  have hS := closure_nearSet hinv (Set.mem_insert o _) hFcov hconn
  have hSfin := nearSet_finite (G := G) hFfin hloc hprop
  -- A common bound on the lengths of the walks used.
  have hwalk : ∀ y, EqvGen A o y → ∃ L : ℝ, ∃ k : ℕ, Walk A k o y ∧ (k : ℝ) ≤ L := fun y hy => by
    obtain ⟨k, hk⟩ := exists_walk hy; exact ⟨k, k, hk, le_rfl⟩
  obtain ⟨L, hL, hLb⟩ := exists_bound_on_finite
    (hFfin.union (hSfin.image fun s : G => s • o))
    (fun y L => ∃ k : ℕ, Walk A k o y ∧ (k : ℝ) ≤ L)
    (fun _ _ _ hle ⟨k, hk, hkL⟩ => ⟨k, hk, hkL.trans hle⟩) (by
      rintro y (hy | ⟨s, -, rfl⟩)
      · exact hwalk y (hFc y hy)
      · exact hwalk _ (hconn s))
  refine ⟨4 * L + L, by positivity, ?_⟩
  intro E _ H _ f δ η hδ0 hη0 hη1 hnorm hdist hf hdisp x hx
  exact component_bound_explicit hinv hL hS (fun s hs => hLb _ (Or.inr ⟨s, hs, rfl⟩))
    (fun a ha => hLb a (Or.inl ha)) H f hδ0 hη0 hη1 hnorm hdist hf hdisp (hFcov x hx)

end Crit.Gap
