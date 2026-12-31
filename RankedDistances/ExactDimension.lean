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

public import RankedDistances.Defs
public import RankedDistances.Assembly
public import RankedDistances.Perturbation
public import RankedDistances.LowerBound

/-!
# Upper and lower bound together

`upper` is the upper bound with points in general position, `injective_of_generalPosition` shows
that such points are different, and `le_of_all` applies the lower bound.
-/

@[expose] public section

namespace RankedDistances.Proof.ExactDimension

/-- If there are at least `d + 1 ≥ 2` points, general position implies that they are different. -/
theorem injective_of_generalPosition {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) (hc : d + 1 ≤ Fintype.card ι)
    {x : ι → EuclideanSpace ℝ (Fin d)} (h : GeneralPosition x) : Function.Injective x := by
  classical
  intro i j hij
  by_contra ne
  obtain ⟨s, hs, hsc⟩ := Finset.exists_superset_card_eq (s := {i, j}) (n := d + 1) (by rw [Finset.card_pair ne]; omega) hc
  have hi : i ∈ s := hs (by simp)
  have hj : j ∈ s := hs (by simp)
  let t : Finset (EuclideanSpace ℝ (Fin d)) := ((s.erase i).erase j).image fun k => x k - x i
  have ht : t.card < d := by
    refine Finset.card_image_le.trans_lt ?_
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm ne, hj⟩), Finset.card_erase_of_mem hi]; omega
  have hsp : Submodule.span ℝ (t : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    intro e
    have h1 := finrank_span_finset_le_card (R := ℝ) t
    rw [Set.finrank, e, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.1 hsp)
  refine h s hsc ⟨a, inner ℝ a (x i), ha0, fun k hk => ?_⟩
  by_cases hki : k = i
  · rw [hki]
  by_cases hkj : k = j
  · rw [hkj, hij]
  have := (Submodule.mem_orthogonal' _ a).1 ha (x k - x i) (Submodule.subset_span
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, hk⟩⟩))))
  rwa [inner_sub_right, sub_eq_zero] at this

/-- The upper bound: every order on `(d + 1) × (d + 1)` pairs is realized in dimension `d` by points in general position. -/
theorem upper : ∀ d : ℕ, 1 ≤ d → ∀ r : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) × Fin (d + 1) → Prop,
    IsStrictTotalOrder _ r → ∃ p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      GeneralPosition (Sum.elim p q) ∧
        ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) := by
  intro d hd r hr
  obtain ⟨M, hM, hMr⟩ := exists_matrix r
  obtain ⟨p, q, h, hg⟩ := general_position hM (realizable_all d hd M hM)
  refine ⟨p, q, ?_, fun i j k l => (h i j k l).trans (hMr i j k l)⟩
  rintro s hs ⟨a, b, ha, hab⟩
  let f : Fin (d + 1) ↪ Fin (d + 1) ⊕ Fin (d + 1) :=
    (s.equivFinOfCardEq hs).symm.toEmbedding.trans (Function.Embedding.subtype _)
  exact ha (hg f a b fun i => hab _ ((s.equivFinOfCardEq hs).symm i).2)

/-- No dimension below `n - 1` is enough (from `LowerBound.lower_bound`). -/
lemma le_of_all {n m : ℕ} (hn : 2 ≤ n)
    (h : ∀ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r →
      ∃ p q : Fin n → EuclideanSpace ℝ (Fin m), ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l)) :
    n - 1 ≤ m := by
  obtain ⟨r, hr, hnot⟩ := LowerBound.lower_bound n hn
  by_contra hlt
  exact hnot m (by omega) (h r hr)

/-- An extra version, not among the selected theorems: the least dimension is also `n - 1` if the `2 n` points must be in general
position. -/
theorem isLeast_generalPosition (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {m : ℕ | ∀ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r →
      ∃ p q : Fin n → EuclideanSpace ℝ (Fin m), GeneralPosition (Sum.elim p q) ∧
        ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l)} (n - 1) := by
  refine ⟨?_, fun m h => le_of_all hn fun r hr => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact fun r hr => upper (d + 1) (by omega) r hr
  · obtain ⟨p, q, -, h'⟩ := h r hr
    exact ⟨p, q, h'⟩

end RankedDistances.Proof.ExactDimension
