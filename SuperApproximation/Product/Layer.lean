/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/constantterm/gln,
Functoriality/SmallRank/GroupTheory/LarsenPink/DimensionInequality.lean, licensed under the Apache License, Version 2.0.
Modifications: the inequality was adapted to an increasing family of layers,
with renamed declarations.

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

public import SuperApproximation.Dimension.Ultraproduct

/-!
# The Larsen-Pink inequality for approximate groups

The abstract inequality of `SuperApproximation.Dimension.Ultraproduct`, adapted to an increasing family of layers
`A k`, where the product of two subsets of one layer lands in a later layer.
Adapted from constantterm/gln,
Functoriality/SmallRank/GroupTheory/LarsenPink/DimensionInequality.lean (Apache License 2.0).
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Filter Shared.Dim Shared.Dim.LP

namespace ProductTheory

/-- `a n ≤ N n ^ (α + o(1))` along `U`. -/
abbrev Le (U : Ultrafilter ℕ) (N : ℕ → ℝ) (a : ℕ → ℕ) (α : ℝ) : Prop :=
  UltrafilterExponentLe U N a α

section
variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K] {σ : Type} [Fintype σ]
  {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K} {N : ℕ → ℝ}

/-- The bound on every layer. -/
def LBd (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (N : ℕ → ℝ) (A : ℕ → ∀ n, Set (σ → k n))
    (d : ℕ) (α : ℝ) : Prop := ∀ j, Bd U π N (A j) d α

/-- A binary map on `Y × Y` with values in `G`, injective in the second variable. -/
structure LAdm (π : (∀ n, k n) →+* K) (Y G : ∀ n, Set (σ → k n))
    (φ : σ → MvPolynomial (σ ⊕ σ) K) (f : ∀ n, (σ ⊕ σ → k n) → σ → k n) : Prop where
  lim : ∀ a, pmap φ (lv π a) = lv π fun n => f n (a n)
  maps : ∀ n, ∀ w ∈ productSet (Y n) (Y n), f n w ∈ G n
  inj : ∀ n, ∀ w ∈ productSet (Y n) (Y n), ∀ v ∈ productSet (Y n) (Y n), f n w = f n v →
    w ∘ Sum.inl = v ∘ Sum.inl → w = v

/-- Every subset of a layer of intermediate dimension escapes. -/
def LEsc (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (A : ℕ → ∀ n, Set (σ → k n)) (D : ℕ) : Prop :=
  ∀ (j b : ℕ) (S : ∀ n, Set (σ → k n)), (∀ n, S n ⊆ A j n) → Irr (st U π S) → ¬ DimLt (st U π S) b →
    DimLt (st U π S) (b + 1) → 0 < b → b < D → ∃ j' φ f, LAdm π S (A j') φ f ∧
      ¬ DimLt (pmap φ '' productSet (st U π S) (st U π S)) (b + 1)

variable {A : ℕ → ∀ n, Set (σ → k n)} {Y G : ∀ n, Set (σ → k n)}
  {φ : σ → MvPolynomial (σ ⊕ σ) K} {f : ∀ n, (σ ⊕ σ → k n) → σ → k n}

theorem lfibre (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop)
    (hf : ∀ n, (Y n).Finite)
    (ad : LAdm π Y G φ f) (W : ∀ n, Set (σ ⊕ σ → k n)) (hW : ∀ n, W n ⊆ productSet (Y n) (Y n))
    {i j : ℕ} {α β : ℝ} (h1 : DimLt (pmap φ '' st U π W) j) (h2 : Bd U π N G j α)
    (h3 : ∀ y, DimLt {w ∈ st U π W | pmap φ w = y} i) (h4 : Bd U π N Y i β) :
    Le U N (fun n => (W n).ncard) (α + β) := by
  choose y hy using fun n => big_fibre (W n) ((productSet_finite (hf n) (hf n)).subset (hW n)) (f n)
  have a1 : Le U N (fun n => (f n '' W n).ncard) α := by
    refine h2 _ (fun n => ?_) (hG.mono ?_ le_rfl h1)
    · rintro _ ⟨w, hw, rfl⟩
      exact ad.maps n w (hW n hw)
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := hx
      have : ∀ n, ∃ w : σ ⊕ σ → k n, b n ∈ f n '' W n → w ∈ W n ∧ f n w = b n := by
        intro n
        by_cases hc : b n ∈ f n '' W n
        · obtain ⟨w, hw⟩ := hc
          exact ⟨w, fun _ => hw⟩
        · exact ⟨0, fun x => (hc x).elim⟩
      choose w hw using this
      refine ⟨lv π w, (mem_st h _ _).2 (hb.mono fun n x => (hw n x).1), ?_⟩
      rw [ad.lim, ultralimitVec_eq_iff h]
      exact hb.mono fun n x => (hw n x).2
  have a2 : Le U N (fun n => ((· ∘ Sum.inl) '' {w ∈ W n | f n w = y n}).ncard) β := by
    refine h4 _ (fun n => ?_)
      (hG.mono ?_ le_rfl ((hG.image fun s => X (Sum.inl s)).1 _ (h3 (lv π y))))
    · rintro _ ⟨w, hw, rfl⟩
      exact (hW n hw.1).1
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := hx
      have : ∀ n, ∃ w : σ ⊕ σ → k n, b n ∈ (· ∘ Sum.inl) '' {w ∈ W n | f n w = y n} →
          (w ∈ W n ∧ f n w = y n) ∧ w ∘ Sum.inl = b n := by
        intro n
        by_cases hc : b n ∈ (· ∘ Sum.inl) '' {w ∈ W n | f n w = y n}
        · obtain ⟨w, hw⟩ := hc
          exact ⟨w, fun _ => hw⟩
        · exact ⟨0, fun x => (hc x).elim⟩
      choose w hw using this
      refine ⟨lv π w, ⟨(mem_st h _ _).2 (hb.mono fun n x => (hw n x).1.1), ?_⟩, ?_⟩
      · rw [ad.lim, ultralimitVec_eq_iff h]
        exact hb.mono fun n x => (hw n x).1.2
      · have : pmap (fun s => X (Sum.inl s)) (lv π w) = lv π fun n => w n ∘ Sum.inl := by
          funext s; simp [Shared.Dim.pmap, lv]
        rw [this, ultralimitVec_eq_iff h]
        exact hb.mono fun n x => (hw n x).2
  refine (a1.mul hN a2).of_le (Eventually.of_forall fun n => (hy n).trans (le_of_eq ?_))
  congr 1
  refine (Set.InjOn.ncard_image fun w hw v hv e => ?_).symm
  exact ad.inj n w (hW n hw.1) v (hW n hv.1) (hw.2.trans hv.2.symm) e

theorem lstep (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop)
    (hf : ∀ n, (Y n).Finite)
    (ad : LAdm π Y G φ f) (W : ∀ n, Set (σ ⊕ σ → k n)) (hW : ∀ n, W n ⊆ productSet (Y n) (Y n))
    {i j : ℕ} {α β γ δ : ℝ} (hi : Irr (st U π W)) (hd : DimLt (st U π W) (i + j + 1))
    (h0 : ¬ DimLt (pmap φ '' st U π W) j) (h1 : DimLt (pmap φ '' st U π W) (j + 1))
    (h2 : Bd U π N G (j + 1) α) (h4 : Bd U π N Y (i + 1) β)
    (h5 : Bd U π N (fun n => productSet (Y n) (Y n)) (i + j) γ) (l1 : α + β ≤ δ) (l2 : γ ≤ δ) :
    Le U N (fun n => (W n).ncard) δ := by
  obtain ⟨c, ⟨w0, hw0, hc0⟩, hc⟩ := hG.fib φ hi hd h0
  obtain ⟨z, hz⟩ := zero_int h (bind₁ φ c)
  have a1 : Le U N (fun n => (W n ∩ z n).ncard) γ := by
    refine h5 _ (fun n => Set.inter_subset_left.trans (hW n))
      (hG.mono ?_ le_rfl (hG.cut (bind₁ φ c) hi hd ⟨w0, hw0, by rwa [eval_comp]⟩))
    intro y hy
    refine ⟨fun R hR => hR y (st_mono (fun n => Set.inter_subset_left) hy), ?_⟩
    obtain ⟨a, ha, rfl⟩ := hy
    exact (hz a).2 (ha.mono fun n x => x.2)
  have s2 : st U π (fun n => W n \ z n) ⊆ st U π W := st_mono fun n => Set.sdiff_subset
  have a2 : Le U N (fun n => (W n \ z n).ncard) (α + β) := by
    refine lfibre hG h hN hf ad _ (fun n => Set.sdiff_subset.trans (hW n))
      (hG.mono (Set.image_mono s2) le_rfl h1) h2 (fun y => ?_) h4
    by_cases hy : eval y c = 0
    · refine hG.mono (T := ∅) ?_ (Nat.zero_le _) (hG.zero.2 rfl)
      rintro _ ⟨⟨a, ha, rfl⟩, rfl⟩
      rw [← eval_comp, hz] at hy
      obtain ⟨n, e1, e2⟩ := (ha.and hy).exists
      exact e1.2 e2
    · refine hG.mono ?_ le_rfl (hc y hy)
      exact fun w hw => ⟨s2 hw.1, hw.2⟩
  refine ((a1.mono hN l2).add hN (a2.mono hN l1)).of_le (Eventually.of_forall fun n => ?_)
  exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _
    ((productSet_finite (hf n) (hf n)).subset (hW n))).ge

theorem LBd.mono (hN : Tendsto N U atTop) {d : ℕ} {α β : ℝ} (h : LBd U π N A d α) (l : α ≤ β) :
    LBd U π N A d β := fun j => (h j).mono hN l

theorem ldown (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop)
    (hf : ∀ l n, (A l n).Finite)
    {D : ℕ} (hE : LEsc U π A D) {M t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) (l1 : 2 * η ≤ t)
    (l2 : η ≤ M) (H : ∀ d : ℕ, LBd U π N A (d + 1) (M + d * t)) {b : ℕ} (hb : b < D)
    (H' : ∀ d : ℕ, b < d → LBd U π N A (d + 1) (M - 2 * η + d * t)) :
    LBd U π N A (b + 1) (M - η + b * t) := by
  intro l S hS hd
  rcases b with _ | b
  · exact (le_of_finite h hN S (hG.one.1 hd)).mono hN (by simpa using l2)
  refine le_of_irr hG h hN S (fun n => (hf l n).subset (hS n)) fun Y hY hi => ?_
  have hd' := hG.mono (st_mono hY) le_rfl hd
  have hYG := fun n => (hY n).trans (hS n)
  by_cases hc : DimLt (st U π Y) (b + 1)
  · exact (H b l Y hYG hc).mono hN (by push_cast; linarith)
  obtain ⟨l', φ, f, ad, hφ⟩ := hE l (b + 1) Y hYG hi hc hd' (by omega) hb
  have hYf : ∀ n, (Y n).Finite := fun n => (hf l n).subset (hYG n)
  have HY : ∀ d : ℕ, Bd U π N Y (d + 1) (M + d * t) := fun d S hS => H d l S fun n =>
    (hS n).trans (hYG n)
  have p1 := hG.prod.1 _ _ hd' hd'
  have p2 := hG.prod.2 hi hi
  rw [← internalSet_productSet h] at p1 p2 hφ
  obtain ⟨j, hj, h0, h1⟩ := exact_dim hG (p2.1.image _) ((hG.image φ).1 _ p1)
  have hbj : b + 1 < j := by
    by_contra hlt
    exact hφ (hG.mono le_rfl (by omega) h1)
  obtain ⟨i, hij⟩ : ∃ i, b + 1 + (b + 1) = i + j := ⟨b + 1 + (b + 1) - j, by omega⟩
  have hr : (b : ℝ) + 1 + (b + 1) = i + j := by exact_mod_cast hij
  rw [hij] at p1
  apply UltrafilterExponentLe.sq hN
  simp only [← ncard_productSet]
  refine lstep hG h hN hYf ad (fun n => productSet (Y n) (Y n)) (fun n => subset_rfl) p2 p1 h0 h1
    (H' j hbj l') (HY i) (pair hG h hN hYf ht HY (i + j)) ?_ ?_
  · push_cast
    have : (i + j) * t = ((b : ℝ) + 1 + (b + 1)) * t := by rw [hr]
    linarith
  · push_cast
    rw [← hr]; linarith

theorem limprove (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop)
    (hf : ∀ l n, (A l n).Finite)
    (hc : ∀ l, Le U N (fun n => (A l n).ncard) 1) {D : ℕ} (hE : LEsc U π A D) {M t : ℝ} (ht : 0 < t)
    (hD : 1 ≤ D * t) (hM : 0 < M) (H : ∀ d : ℕ, LBd U π N A (d + 1) (M + d * t)) :
    ∃ η, 0 < η ∧ η ≤ M ∧ ∀ d : ℕ, LBd U π N A (d + 1) (M - η + d * t) := by
  have key : ∀ r b, b + r = D → ∃ η, 0 < η ∧ η ≤ M ∧ η ≤ t ∧
      ∀ d : ℕ, b ≤ d → LBd U π N A (d + 1) (M - η + d * t) := by
    intro r
    induction r with
    | zero =>
      intro b hb
      refine ⟨min M t, lt_min hM ht, min_le_left _ _, min_le_right _ _, fun d hd l S hS _ => ?_⟩
      refine ((hc l).of_le (Eventually.of_forall fun n =>
        Set.ncard_le_ncard (hS n) (hf l n))).mono hN ?_
      · have : (D : ℝ) ≤ d := by exact_mod_cast (by omega : D ≤ d)
        have := mul_le_mul_of_nonneg_right this ht.le
        linarith [min_le_left M t]
    | succ r ih =>
      intro b hb
      obtain ⟨η, e1, e2, e3, e4⟩ := ih (b + 1) (by omega)
      refine ⟨η / 2, by linarith, by linarith, by linarith, fun d hd => ?_⟩
      rcases hd.eq_or_lt with rfl | hd
      · exact ldown hG h hN hf hE ht.le (by linarith) (by linarith) (by linarith) H (by omega)
          fun d hd => (e4 d hd).mono hN (by linarith)
      · exact (e4 d hd).mono hN (by linarith)
  obtain ⟨η, e1, e2, -, e4⟩ := key D 0 (by omega)
  exact ⟨η, e1, e2, fun d => e4 d (Nat.zero_le d)⟩

/-- The Larsen-Pink inequality on layers of size `N^(1+o(1))`. -/
theorem lcore (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop)
    (hf : ∀ l n, (A l n).Finite)
    (hc : ∀ l, Le U N (fun n => (A l n).ncard) 1) {D : ℕ} (hE : LEsc U π A D) {t : ℝ} (ht : 0 < t)
    (hD : 1 ≤ D * t) (d : ℕ) : LBd U π N A (d + 1) (d * t) := by
  let B : Set ℝ := {M | 0 ≤ M ∧ ∀ d : ℕ, LBd U π N A (d + 1) (M + d * t)}
  have hb : BddBelow B := ⟨0, fun _ x => x.1⟩
  have h1 : B.Nonempty := by
    refine ⟨1, zero_le_one, fun d l S hS _ => ?_⟩
    refine ((hc l).of_le (Eventually.of_forall fun n =>
      Set.ncard_le_ncard (hS n) (hf l n))).mono hN ?_
    have : 0 ≤ (d : ℝ) * t := by positivity
    linarith
  have h2 : ∀ d : ℕ, LBd U π N A (d + 1) (sInf B + d * t) := by
    intro d l S hS hd
    refine UltrafilterExponentLe.closed fun β hβ => ?_
    obtain ⟨M, hM, l⟩ := exists_lt_of_csInf_lt h1 (show sInf B < β - d * t by linarith)
    exact (hM.2 d _ S hS hd).mono hN (by linarith)
  by_cases h0 : 0 < sInf B
  · obtain ⟨η, e1, e2, e3⟩ := limprove hG h hN hf hc hE ht hD h0 h2
    have : sInf B ≤ sInf B - η := csInf_le hb ⟨by linarith, e3⟩
    linarith
  · exact (h2 d).mono hN (by linarith)

end

end ProductTheory
