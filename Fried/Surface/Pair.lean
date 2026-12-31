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

public import Fried.Surface.Lanes

/-! The filling pair of core curves of a realized gluing. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Surface

open Set Filter Topology
open Fried.Growth (W IsLift)

noncomputable section

variable {A B Q I J : Type} {G : Fried.Gluing A B Q}

lemma W_rev {X : Type} [TopologicalSpace X] (φ : C(X, UnitAddCircle)) (c : Loop X) :
    W φ (Loop.rev c) = -W φ c := by
  have h := Growth.isLift_lift (φ.comp c)
  refine IsLift.wind_eq (ℓ := fun t => Growth.lift (φ.comp c) (-t)) ⟨h.cont.comp continuous_neg,
    fun t => ?_, fun t => ?_⟩
  · rw [h.coe]; simp [Loop.rev]
  · have := h.add (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at this
    unfold W; push_cast; linarith

lemma W_sameClass {X : Type} [TopologicalSpace X] (φ : C(X, UnitAddCircle)) {c d : Loop X}
    (h : SameClass c d) : W φ c = W φ d ∨ W φ c = -W φ d := by
  rcases h with h | h
  · exact Or.inl (Growth.W_congr φ h)
  · exact Or.inr (by rw [Growth.W_congr φ h, W_rev])

namespace Side

/-- Two transverse families of lanes. -/
structure Cross (D : Side G I) (E : Side G J) : Prop where
  sw : ∀ s t, E.L.sw (s, t) = D.L.sw (t, s)

variable {D : Side G I} {E : Side G J}

open Classical in
/-- Indicator of lane `j`. -/
def ind (E : Side G J) (j : J) (q : Q) : ℕ := if E.L.lab q = j then 1 else 0

lemma Cross.W_dual (C : Cross D E) (i : I) (j : J) :
    W (E.dual j) (D.core i) = Nat.card {q // D.L.lab q = i ∧ E.L.lab q = j} := by
  classical
  have := G.finite
  have := Fintype.ofFinite Q
  rw [D.W_core i _ (E.ind j) fun q _ s hs => ?_, D.sum_enum]
  · rw [Nat.card_eq_fintype_card]
    have : ∑ q : {q // D.L.lab q = i}, (E.ind j q : ℤ) =
        ∑ q : Q, if D.L.lab q = i ∧ E.L.lab q = j then (1 : ℤ) else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun q => D.L.lab q = i) (by simp)
        fun q => (E.ind j q : ℤ), Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold ind; split_ifs <;> simp_all
    rw [this, Finset.sum_boole, Fintype.card_subtype]
  · rw [E.dual_pt _ _ (D.mem_sw hs half_mem01)]
    have : E.L.sw (D.L.sw (s, 1 / 2)) = (1 / 2, s) := by rw [← C.sw, E.L.sw_sw]
    unfold tr ind; rw [this]; split_ifs <;> simp

lemma Cross.range_inter (C : Cross D E) (i : I) (j : J) :
    range (D.core i) ∩ range (E.core j) =
      (fun q => Space.pt G q (D.L.sw (1 / 2, 1 / 2))) '' {q | D.L.lab q = i ∧ E.L.lab q = j} := by
  ext x
  constructor
  · rintro ⟨hx, θ, rfl⟩
    obtain ⟨q, hq, s, hs, e⟩ := (D.mem_range_core i _).1 hx
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [core_apply] at e ⊢
    obtain ⟨e1, e2⟩ := E.lab_of_dev half_inner (D.mem_sw hs half_mem01) e.symm
    rw [← C.sw, E.L.sw_sw] at e2
    simp only at e2; subst e2
    exact ⟨q, ⟨hq, e1⟩, e⟩
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨(D.mem_range_core i _).2 ⟨q, h1, _, half_mem01, rfl⟩,
      (E.mem_range_core j _).2 ⟨q, h2, _, half_mem01, by rw [C.sw]⟩⟩

lemma Cross.crossings_eq (C : Cross D E) (i : I) (j : J) :
    crossings (D.core i) (E.core j) = Nat.card {q // D.L.lab q = i ∧ E.L.lab q = j} := by
  have := G.finite
  rw [crossings_eq_encard (D.core_inj i) (E.core_inj j), C.range_inter,
    InjOn.encard_image, ← (toFinite _).cast_ncard_eq, ← Nat.card_coe_set_eq]
  · rfl
  · intro q _ r _ e
    obtain ⟨-, h | ⟨h, -⟩ | ⟨h, -⟩⟩ := D.cases half_mem01 half_inner (D.mem_sw half_mem01 half_mem01) e
    · exact h.1
    all_goals norm_num at h

lemma Cross.inter_eq (C : Cross D E) (i : I) (j : J) :
    intersectionNumber (D.core i) (E.core j) = Nat.card {q // D.L.lab q = i ∧ E.L.lab q = j} :=
  le_antisymm ((intersectionNumber_le_crossings _ _).trans (C.crossings_eq i j).le)
    (Growth.le_intersectionNumber_of_wind (E.dual j) _ (E.mem_of_dual j) (C.W_dual i j).ge)

lemma Cross.essential (C : Cross D E) (i : I) : IsEssential (D.core i) := by
  refine ⟨D.core_inj i, fun h => ?_⟩
  have := G.finite
  have e := Growth.W_eq_zero_of_null (E.dual (E.L.lab (D.L.base i))) h
  rw [C.W_dual] at e
  have : Nonempty {q // D.L.lab q = i ∧ E.L.lab q = E.L.lab (D.L.base i)} :=
    ⟨⟨_, D.L.lab_base i, rfl⟩⟩
  have := Nat.card_pos (α := {q // D.L.lab q = i ∧ E.L.lab q = E.L.lab (D.L.base i)})
  omega

lemma Cross.not_sameClass (C : Cross D E) {i i' : I} (j : J)
    (h : Nat.card {q // D.L.lab q = i ∧ E.L.lab q = j} ≠ Nat.card {q // D.L.lab q = i' ∧ E.L.lab q = j}) :
    ¬ SameClass (D.core i) (D.core i') := fun hs => by
  have := W_sameClass (E.dual j) hs
  rw [C.W_dual, C.W_dual] at this
  omega

end Side

lemma cross_hv : (hside G).Cross (vside G) := ⟨fun _ _ => rfl⟩
lemma cross_vh : (vside G).Cross (hside G) := ⟨fun _ _ => rfl⟩

/-- The core curves. -/
def curve (G : Fried.Gluing A B Q) : A ⊕ B → Loop (Space G)
  | .inl a => (hside G).core a
  | .inr b => (vside G).core b

lemma range_curve (v : A ⊕ B) : range (curve G v) = ((realization G).coreSet v : Set (Space G)) := by
  ext x
  rcases v with a | b
  · rw [curve, Side.mem_range_core]
    change _ ↔ x ∈ ⋃ q ∈ {q | G.row q = a}, Space.pt G q '' (Icc 0 1 ×ˢ {1 / 2})
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨q, hq, s, hs, rfl⟩; exact ⟨q, hq, (s, 1 / 2), ⟨hs, rfl⟩, rfl⟩
    · rintro ⟨q, hq, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      obtain rfl : t = 1 / 2 := ht
      exact ⟨q, hq, s, hs, rfl⟩
  · rw [curve, Side.mem_range_core]
    change _ ↔ x ∈ ⋃ q ∈ {q | G.col q = b}, Space.pt G q '' ({1 / 2} ×ˢ Icc 0 1)
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨q, hq, s, hs, rfl⟩; exact ⟨q, hq, (1 / 2, s), ⟨rfl, hs⟩, rfl⟩
    · rintro ⟨q, hq, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      obtain rfl : s = 1 / 2 := hs
      exact ⟨q, hq, t, ht, rfl⟩

open Space

lemma rad_le {p : Plane} (hp : p ∈ unitSq) : rad p ≤ 1 :=
  max_le (sub_le_self _ (abs_nonneg _)) (sub_le_self _ (abs_nonneg _))

lemma notMem_curves (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    pt G q p ∉ ⋃ v, range (curve G v) ↔ rad p < 1 := by
  rw [rad_lt_iff]
  simp only [mem_iUnion, not_exists]
  obtain ⟨x, y⟩ := p
  constructor
  · intro h
    exact ⟨fun e => h (.inr (G.col q)) (((vside G).mem_range_core _ _).2 ⟨q, rfl, y, hp.2, by
      subst e; rfl⟩), fun e => h (.inl (G.row q)) (((hside G).mem_range_core _ _).2 ⟨q, rfl, x, hp.1, by
      subst e; rfl⟩)⟩
  · rintro ⟨h1, h2⟩ (a | b) ⟨θ, e⟩
    · obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [curve, Side.core_apply] at e
      exact h2 ((hside G).lab_of_dev half_inner hp e).2
    · obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [curve, Side.core_apply] at e
      exact h1 ((vside G).lab_of_dev half_inner hp e).2

lemma compl_curves : (⋃ v, range (curve G v))ᶜ = {x | radS x < 1} := by
  ext x
  induction x using ind with | h q p hp => ?_
  rw [mem_compl_iff, notMem_curves q hp, mem_setOf_eq, radS_pt q hp]

lemma star_eq (q : Q) : star G q = {x | radS x < 1 ∧ nearS x = pt G q (0, 0)} := rfl

lemma nearS_vertex (x : Space G) : ∃ q, nearS x = pt G q (0, 0) := by
  induction x using ind with | h q p hp => ?_
  rw [nearS_pt q hp, nearV, cpt_zero]; exact ⟨_, rfl⟩

lemma isPreconnected_star (q : Q) : IsPreconnected (star G q) := by
  rw [← fan_image]
  exact (convex_ball _ _).isPreconnected.image _
    ((fan G q).continuousOn_g.mono Metric.ball_subset_closedBall)

lemma component_eq {q : Q} {x : Space G} (hx : x ∈ star G q) :
    connectedComponentIn {x | radS x < 1} x = star G q := by
  refine Subset.antisymm ?_ ((isPreconnected_star q).subset_connectedComponentIn hx fun _ h => h.1)
  have hsub := connectedComponentIn_subset {x | radS x < 1} x
  let V : Set (Space G) := ⋃ r ∈ {r | pt G r (0, 0) ≠ pt G q (0, 0)}, star G r
  have hV : IsOpen V := isOpen_biUnion fun r _ => isOpen_star r
  refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union (isOpen_star q) hV
    (disjoint_left.2 fun y hy hy' => ?_) (fun y hy => ?_)
    ⟨x, mem_connectedComponentIn hx.1, hx⟩
  · simp only [V, mem_iUnion, mem_setOf_eq, exists_prop] at hy'
    obtain ⟨r, hr, hy'⟩ := hy'
    exact hr (hy'.2.symm.trans hy.2)
  · by_cases e : nearS y = pt G q (0, 0)
    · exact Or.inl ⟨hsub hy, e⟩
    · obtain ⟨r, hr⟩ := nearS_vertex y
      exact Or.inr (mem_iUnion₂.2 ⟨r, fun e' => e (hr.trans e'), hsub hy, hr⟩)

lemma fills : Fills (⋃ v, range (curve G v)) := by
  intro x hx
  rw [compl_curves]
  rw [← mem_compl_iff, compl_curves] at hx
  obtain ⟨q, hq⟩ := nearS_vertex x
  rw [component_eq (q := q) ⟨hx, hq⟩, ← fan_image]
  exact ⟨(fan G q).homeo⟩

/-- The filling pair of core curves. -/
def pair (G : Fried.Gluing A B Q) : FillingPair (surface G) A B where
  curve := curve G
  finite := by
    have := G.finite
    have := Finite.of_surjective _ G.row_surj
    have := Finite.of_surjective _ G.col_surj
    infer_instance
  essential
    | .inl a => cross_hv.essential a
    | .inr b => cross_vh.essential b
  disjoint
    | .inl a, .inl a', h, _ => (hside G).disjoint_core fun e => h (e ▸ rfl)
    | .inr b, .inr b', h, _ => (vside G).disjoint_core fun e => h (e ▸ rfl)
    | .inl _, .inr _, _, h => by simp at h
    | .inr _, .inl _, _, h => by simp at h
  minimal a b := by
    change crossings ((hside G).core a) ((vside G).core b) ≠ ⊤ ∧
      crossings ((hside G).core a) ((vside G).core b) =
        intersectionNumber ((hside G).core a) ((vside G).core b)
    rw [cross_hv.crossings_eq, cross_hv.inter_eq]
    exact ⟨ENat.natCast_ne_top _, rfl⟩
  fills := fills

lemma pair_inter : (pair G).inter = G.inter := by
  ext a b
  change (intersectionNumber ((hside G).core a) ((vside G).core b)).toNat = _
  rw [cross_hv.inter_eq]; rfl

lemma carries : (realization G).Carries (pair G) := range_curve

end
end Fried.Surface
